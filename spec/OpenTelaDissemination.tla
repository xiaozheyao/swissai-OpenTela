---------------------- MODULE OpenTelaDissemination ----------------------
\* Abstract Merkle-DAG dissemination model for OpenTela.
\*
\* PubSub carries head CIDs; a separate DAG fetch obtains the announced block
\* and its immutable ancestry. Messages may be dropped during one finite
\* partition, and replicas may crash once while retaining storage. Independent
\* pending-head actions model multi-head processing without global
\* head-of-line blocking.

EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Replicas, MaxWrites, MaxFailures, EnableAutoBan

ASSUME /\ IsFiniteSet(Replicas)
       /\ Cardinality(Replicas) >= 2
       /\ MaxWrites \in Nat
       /\ MaxWrites > 0
       /\ MaxFailures \in Nat
       /\ MaxFailures > 0
       /\ EnableAutoBan \in BOOLEAN

MaxPriority == Cardinality(Replicas) * MaxWrites
CID == [author : Replicas, seq : 1..MaxWrites]

Block ==
    [ cid       : CID,
      parents   : SUBSET CID,
      ancestors : SUBSET CID,
      priority  : 1..MaxPriority ]

Link == [from : Replicas, to : Replicas]
AllLinks == {l \in Link : l.from # l.to}
Message == [from : Replicas, to : Replicas, cid : CID]
Phases == {"healthy", "partitioned", "healed"}

VARIABLES clock, catalog, held, processed, heads, messages, pending,
          failures, banned, online, links, phase, crashedOnce, committed

vars == <<clock, catalog, held, processed, heads, messages, pending,
          failures, banned, online, links, phase, crashedOnce, committed>>

KnownCIDs == {b.cid : b \in catalog}

BlockFor(c) == CHOOSE b \in catalog : b.cid = c
Parents(c) == IF c \in KnownCIDs THEN BlockFor(c).parents ELSE {}
Ancestors(c) == IF c \in KnownCIDs THEN BlockFor(c).ancestors ELSE {}
Closure(c) == Ancestors(c) \cup {c}
Priority(c) == IF c \in KnownCIDs THEN BlockFor(c).priority ELSE 0

MaxNat(S) ==
    IF S = {}
    THEN 0
    ELSE CHOOSE m \in S : \A n \in S : n <= m

ReachableHolder(dst, c) ==
    \E src \in online :
        /\ c \in held[src]
        /\ (src = dst \/ [from |-> src, to |-> dst] \in links)

AnnouncementSet(src, c) ==
    {[from |-> src, to |-> dst, cid |-> c] :
        dst \in {d \in Replicas \ {src} :
                    [from |-> src, to |-> d] \in links}}

TypeOK ==
    /\ clock       \in [Replicas -> 0..MaxWrites]
    /\ catalog     \subseteq Block
    /\ held        \in [Replicas -> SUBSET CID]
    /\ processed   \in [Replicas -> SUBSET CID]
    /\ heads       \in [Replicas -> SUBSET CID]
    /\ messages    \subseteq Message
    /\ pending     \in [Replicas -> SUBSET CID]
    /\ failures    \in [Replicas -> [CID -> 0..MaxFailures]]
    /\ banned      \in [Replicas -> SUBSET CID]
    /\ online      \subseteq Replicas
    /\ links       \subseteq AllLinks
    /\ phase       \in Phases
    /\ crashedOnce \subseteq Replicas
    /\ committed   \subseteq CID

Init ==
    /\ clock       = [r \in Replicas |-> 0]
    /\ catalog     = {}
    /\ held        = [r \in Replicas |-> {}]
    /\ processed   = [r \in Replicas |-> {}]
    /\ heads       = [r \in Replicas |-> {}]
    /\ messages    = {}
    /\ pending     = [r \in Replicas |-> {}]
    /\ failures    = [r \in Replicas |-> [c \in CID |-> 0]]
    /\ banned      = [r \in Replicas |-> {}]
    /\ online      = Replicas
    /\ links       = AllLinks
    /\ phase       = "healthy"
    /\ crashedOnce = {}
    /\ committed   = {}

CreateBlock(r) ==
    /\ r \in online
    /\ clock[r] < MaxWrites
    /\ LET c == [author |-> r, seq |-> clock[r] + 1]
           ps == heads[r]
           ancestry == UNION {Closure(p) : p \in ps}
           prio == MaxNat({Priority(p) : p \in ps}) + 1
           block == [cid       |-> c,
                     parents   |-> ps,
                     ancestors |-> ancestry,
                     priority  |-> prio]
       IN /\ c \notin KnownCIDs
          /\ prio <= MaxPriority
          /\ clock' = [clock EXCEPT ![r] = @ + 1]
          /\ catalog' = catalog \cup {block}
          /\ held' = [held EXCEPT ![r] = @ \cup {c}]
          /\ processed' = [processed EXCEPT ![r] = @ \cup {c}]
          /\ heads' = [heads EXCEPT ![r] = {c}]
          /\ messages' = messages \cup AnnouncementSet(r, c)
          /\ committed' = committed \cup {c}
          /\ UNCHANGED <<pending, failures, banned, online,
                         links, phase, crashedOnce>>

Deliver(m) ==
    /\ m \in messages
    /\ m.from \in online
    /\ m.to \in online
    /\ [from |-> m.from, to |-> m.to] \in links
    /\ messages' = messages \ {m}
    /\ pending' =
         [pending EXCEPT
             ![m.to] = IF m.cid \in processed[m.to] \/ m.cid \in banned[m.to]
                       THEN @
                       ELSE @ \cup {m.cid}]
    /\ UNCHANGED <<clock, catalog, held, processed, heads, failures,
                   banned, online, links, phase, crashedOnce, committed>>

\* Packet loss is finite because it is allowed only during the single
\* partitioned phase. Fair Heal eventually disables this action permanently.
Drop(m) ==
    /\ phase = "partitioned"
    /\ m \in messages
    /\ messages' = messages \ {m}
    /\ UNCHANGED <<clock, catalog, held, processed, heads, pending,
                   failures, banned, online, links, phase,
                   crashedOnce, committed>>

RebroadcastHead(r, c) ==
    LET newMessages == AnnouncementSet(r, c) \ messages
    IN /\ r \in online
       /\ c \in heads[r]
       /\ newMessages # {}
       /\ messages' = messages \cup newMessages
       /\ UNCHANGED <<clock, catalog, held, processed, heads, pending,
                      failures, banned, online, links, phase,
                      crashedOnce, committed>>

\* A successful DAG synchronization atomically abstracts fetching and applying
\* the announced block and all immutable ancestors reachable from it.
FetchSuccess(r, c) ==
    /\ r \in online
    /\ c \in pending[r]
    /\ c \notin banned[r]
    /\ ReachableHolder(r, c)
    /\ LET closure == Closure(c)
       IN /\ held' = [held EXCEPT ![r] = @ \cup closure]
          /\ processed' = [processed EXCEPT ![r] = @ \cup closure]
          /\ heads' = [heads EXCEPT ![r] = (@ \ closure) \cup {c}]
          /\ pending' = [pending EXCEPT ![r] = @ \ closure]
          /\ failures' = [failures EXCEPT ![r][c] = 0]
          /\ UNCHANGED <<clock, catalog, messages, banned, online,
                         links, phase, crashedOnce, committed>>

FetchFailure(r, c) ==
    /\ r \in online
    /\ c \in pending[r]
    /\ c \notin held[r]
    /\ c \notin banned[r]
    /\ ~ReachableHolder(r, c)
    /\ failures[r][c] < MaxFailures
    /\ LET nextCount == failures[r][c] + 1
           shouldBan == EnableAutoBan /\ nextCount = MaxFailures
       IN /\ failures' = [failures EXCEPT ![r][c] = nextCount]
          /\ banned' =
               IF shouldBan
               THEN [banned EXCEPT ![r] = @ \cup {c}]
               ELSE banned
          /\ pending' =
               IF shouldBan
               THEN [pending EXCEPT ![r] = @ \ {c}]
               ELSE pending
          /\ UNCHANGED <<clock, catalog, held, processed, heads,
                         messages, online, links, phase,
                         crashedOnce, committed>>

Partition ==
    \E side \in SUBSET Replicas :
        /\ phase = "healthy"
        /\ side # {}
        /\ side # Replicas
        /\ links' =
             {l \in AllLinks :
                 \/ (l.from \in side /\ l.to \in side)
                 \/ (l.from \notin side /\ l.to \notin side)}
        /\ phase' = "partitioned"
        /\ UNCHANGED <<clock, catalog, held, processed, heads, messages,
                        pending, failures, banned, online,
                        crashedOnce, committed>>

Heal ==
    /\ phase = "partitioned"
    /\ phase' = "healed"
    /\ links' = AllLinks
    /\ UNCHANGED <<clock, catalog, held, processed, heads, messages,
                   pending, failures, banned, online,
                   crashedOnce, committed>>

Crash(r) ==
    /\ r \in online
    /\ r \notin crashedOnce
    /\ online' = online \ {r}
    /\ crashedOnce' = crashedOnce \cup {r}
    /\ UNCHANGED <<clock, catalog, held, processed, heads, messages,
                   pending, failures, banned, links, phase, committed>>

Restart(r) ==
    /\ r \notin online
    /\ r \in crashedOnce
    /\ online' = online \cup {r}
    /\ UNCHANGED <<clock, catalog, held, processed, heads, messages,
                   pending, failures, banned, links, phase,
                   crashedOnce, committed>>

Next ==
    \/ \E r \in Replicas : CreateBlock(r)
    \/ \E m \in Message : Deliver(m)
    \/ \E m \in Message : Drop(m)
    \/ \E r \in Replicas : \E c \in CID : RebroadcastHead(r, c)
    \/ \E r \in Replicas : \E c \in CID : FetchSuccess(r, c)
    \/ \E r \in Replicas : \E c \in CID : FetchFailure(r, c)
    \/ Partition
    \/ Heal
    \/ \E r \in Replicas : Crash(r)
    \/ \E r \in Replicas : Restart(r)

FairRecovery ==
    /\ WF_vars(Heal)
    /\ \A r \in Replicas : WF_vars(Restart(r))

FairAnnouncements ==
    /\ \A m \in Message : WF_vars(Deliver(m))
    /\ \A r \in Replicas :
           \A c \in CID : WF_vars(RebroadcastHead(r, c))

FairFetch ==
    \A r \in Replicas :
        \A c \in CID : WF_vars(FetchSuccess(r, c))

Spec ==
    Init /\ [][Next]_vars /\ FairRecovery /\ FairAnnouncements /\ FairFetch

CatalogCIDUnique ==
    \A a \in catalog :
        \A b \in catalog : a.cid = b.cid => a = b

ParentsAndAncestorsKnown ==
    \A b \in catalog :
        /\ b.parents \subseteq KnownCIDs
        /\ b.ancestors \subseteq KnownCIDs
        /\ b.parents \subseteq b.ancestors

CausalPriority ==
    \A b \in catalog :
        \A p \in b.ancestors : Priority(p) < b.priority

AncestryClosed ==
    \A b \in catalog :
        \A a \in b.ancestors : Ancestors(a) \subseteq b.ancestors

HeldKnown ==
    \A r \in Replicas : held[r] \subseteq KnownCIDs

ProcessedHeld ==
    \A r \in Replicas : processed[r] \subseteq held[r]

ClosureHeld ==
    \A r \in Replicas :
        \A c \in held[r] : Closure(c) \subseteq held[r]

HeadsProcessed ==
    \A r \in Replicas : heads[r] \subseteq processed[r]

PendingKnown ==
    \A r \in Replicas : pending[r] \subseteq KnownCIDs

MessagesKnown ==
    \A m \in messages : m.cid \in KnownCIDs

BannedKnown ==
    \A r \in Replicas : banned[r] \subseteq KnownCIDs

NoBannedPending ==
    \A r \in Replicas : banned[r] \cap pending[r] = {}

BannedAtThreshold ==
    \A r \in Replicas :
        \A c \in banned[r] : failures[r][c] = MaxFailures

CommittedKnown == committed \subseteq KnownCIDs

AuthorRetainsCommittedBlocks ==
    \A c \in committed :
        /] c \in held[c.author]
        /\ c \in processed[c.author]

AllProcessed ==
    \A c \in committed :
        \A r \in Replicas : c \in processed[r]

\* A banned head represents discarding the entire branch rooted at that head.
\* This is intentionally weaker than applying every valid update.
ResolvedAt(r, c) ==
    \/ c \in processed[r]
    \/ \E b \in banned[r] : c \in Closure(b)

AllResolved ==
    \A c \in committed :
        \A r \in Replicas : ResolvedAt(r, c)

\* Without auto-ban, fair recovery and DAG fetch imply every committed block is
\* eventually and permanently processed everywhere.
EventualProcessing == (~EnableAutoBan) => <>[]AllProcessed

\* With auto-ban enabled, the model verifies only the explicit weaker contract:
\* every committed block is eventually processed or covered by a discarded
\* branch. It does not claim that all valid updates are eventually applied.
EventualResolution == <>[]AllResolved

=============================================================================
