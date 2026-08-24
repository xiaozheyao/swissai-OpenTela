------------------------- MODULE OpenTelaRegistry -------------------------
\* Intended application-level semantics for OpenTela's replicated registry.
\*
\* Replicated descriptors are deliberately separated from replica-local
\* liveness and trust observations. Peer incarnations prevent delayed leave or
\* eviction records from retiring a later rejoin. This is a refinement target:
\* the current Go Peer record does not yet carry incarnation and sequence.

EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Replicas, Peers, HeadReplicas, Services,
          MaxIncarnation, MaxSeq

ASSUME /\ IsFiniteSet(Replicas)
       /\ IsFiniteSet(Peers)
       /\ IsFiniteSet(Services)
       /\ Replicas \subseteq Nat \ {0}
       /\ Peers \subseteq Replicas
       /\ HeadReplicas \subseteq Replicas
       /\ Cardinality(Peers) >= 1
       /\ Cardinality(HeadReplicas) >= 1
       /\ MaxIncarnation \in Nat
       /\ MaxIncarnation > 0
       /\ MaxSeq \in Nat
       /\ MaxSeq >= 2

Statuses == {"active", "left"}
EvidenceKinds == {"self", "authoritative"}
LivenessStates == {"unknown", "alive", "authoritativeDead"}

RegistryRecord ==
    [ peer        : Peers,
      incarnation : 1..MaxIncarnation,
      seq         : 1..MaxSeq,
      status      : Statuses,
      writer      : Replicas,
      services    : SUBSET Services,
      evidence    : EvidenceKinds ]

EvictionProof ==
    [ peer        : Peers,
      incarnation : 1..MaxIncarnation,
      seq         : 1..MaxSeq,
      writer      : HeadReplicas,
      verdict     : {"authoritativeDead"} ]

VARIABLES records, liveness, trust, proofs
vars == <<records, liveness, trust, proofs>>

TypeOK ==
    /\ records  \in [Replicas -> SUBSET RegistryRecord]
    /\ liveness \in [Replicas -> [Peers -> LivenessStates]]
    /\ trust    \in [Replicas -> [Peers -> BOOLEAN]]
    /\ proofs   \subseteq EvictionProof

AllRecords == UNION {records[r] : r \in Replicas}
PeerRecords(r, p) == {x \in records[r] : x.peer = p}

MaxNat(S) ==
    IF S = {}
    THEN 0
    ELSE CHOOSE m \in S : \A n \in S : n <= m

MaxIncAt(r, p) == MaxNat({x.incarnation : x \in PeerRecords(r, p)})
MaxSeqAt(r, p, inc) ==
    MaxNat({x.seq :
                x \in {y \in PeerRecords(r, p) : y.incarnation = inc}})

StatusRank(s) == IF s = "left" THEN 2 ELSE 1

Better(a, b) ==
    \/ a.incarnation > b.incarnation
    \/ /\ a.incarnation = b.incarnation
       /\ a.seq > b.seq
    \/ /\ a.incarnation = b.incarnation
       /\ a.seq = b.seq
       /\ StatusRank(a.status) > StatusRank(b.status)
    \/ /\ a.incarnation = b.incarnation
       /\ a.seq = b.seq
       /\ a.status = b.status
       /\ a.writer > b.writer

TopRecords(r, p) ==
    {x \in PeerRecords(r, p) :
        ~(\E y \in PeerRecords(r, p) : Better(y, x))}

Winner(r, p) ==
    IF PeerRecords(r, p) = {}
    THEN "NoRecord"
    ELSE CHOOSE x \in TopRecords(r, p) : TRUE

WinnerInc(r, p) ==
    IF PeerRecords(r, p) = {} THEN 0 ELSE Winner(r, p).incarnation

WinnerSeq(r, p) ==
    IF PeerRecords(r, p) = {} THEN 0 ELSE Winner(r, p).seq

WinnerStatus(r, p) ==
    IF PeerRecords(r, p) = {} THEN "absent" ELSE Winner(r, p).status

\* A set-valued descriptor avoids mixing a string sentinel with records.  The
\* WinnerUnique invariant establishes that this set has at most one element.
DescriptorView(r, p) == TopRecords(r, p)

Routable(r, p) ==
    /\ WinnerStatus(r, p) = "active"
    /\ liveness[r][p] # "authoritativeDead"
    /\ trust[r][p]

ProjectedServices(r, p) ==
    IF Routable(r, p) THEN Winner(r, p).services ELSE {}

Init ==
    /\ records  = [r \in Replicas |-> {}]
    /\ liveness = [r \in Replicas |-> [p \in Peers |-> "unknown"]]
    /\ trust    = [r \in Replicas |-> [p \in Peers |-> FALSE]]
    /\ proofs   = {}

Join(p) ==
    LET oldInc == MaxIncAt(p, p)
        newInc == oldInc + 1
        rec == [peer        |-> p,
                incarnation |-> newInc,
                seq         |-> 1,
                status      |-> "active",
                writer      |-> p,
                services    |-> Services,
                evidence    |-> "self"]
    IN /\ WinnerStatus(p, p) \in {"absent", "left"}
       /\ oldInc < MaxIncarnation
       /\ records' = [records EXCEPT ![p] = @ \cup {rec}]
       /\ UNCHANGED <<liveness, trust, proofs>>

Refresh(p) ==
    LET inc == WinnerInc(p, p)
        seq == WinnerSeq(p, p)
        rec == [peer        |-> p,
                incarnation |-> inc,
                seq         |-> seq + 1,
                status      |-> "active",
                writer      |-> p,
                services    |-> Services,
                evidence    |-> "self"]
    IN /\ WinnerStatus(p, p) = "active"
       /\ seq < MaxSeq
       /\ records' = [records EXCEPT ![p] = @ \cup {rec}]
       /\ UNCHANGED <<liveness, trust, proofs>>

SelfLeave(p) ==
    LET inc == WinnerInc(p, p)
        seq == WinnerSeq(p, p)
        rec == [peer        |-> p,
                incarnation |-> inc,
                seq         |-> seq + 1,
                status      |-> "left",
                writer      |-> p,
                services    |-> {},
                evidence    |-> "self"]
    IN /\ WinnerStatus(p, p) = "active"
       /\ seq < MaxSeq
       /\ records' = [records EXCEPT ![p] = @ \cup {rec}]
       /\ UNCHANGED <<liveness, trust, proofs>>

HeadEvict(h, p) ==
    LET inc == WinnerInc(h, p)
        seq == WinnerSeq(h, p)
        rec == [peer        |-> p,
                incarnation |-> inc,
                seq         |-> seq + 1,
                status      |-> "left",
                writer      |-> h,
                services    |-> {},
                evidence    |-> "authoritative"]
        proof == [peer        |-> p,
                  incarnation |-> inc,
                  seq         |-> seq + 1,
                  writer      |-> h,
                  verdict     |-> "authoritativeDead"]
    IN /\ h # p
       /\ WinnerStatus(h, p) = "active"
       /\ liveness[h][p] = "authoritativeDead"
       /\ seq < MaxSeq
       /\ records' = [records EXCEPT ![h] = @ \cup {rec}]
       /\ proofs' = proofs \cup {proof}
       /\ UNCHANGED <<liveness, trust>>

Probe(r, p, result) ==
    /\ result # liveness[r][p]
    /\ liveness' = [liveness EXCEPT ![r][p] = result]
    /\ UNCHANGED <<records, trust, proofs>>

SetTrust(r, p, trusted) ==
    /\ trusted # trust[r][p]
    /\ trust' = [trust EXCEPT ![r][p] = trusted]
    /\ UNCHANGED <<records, liveness, proofs>>

Sync(dst, src) ==
    /\ dst # src
    /\ ~(records[src] \subseteq records[dst])
    /\ records' = [records EXCEPT ![dst] = @ \cup records[src]]
    /\ UNCHANGED <<liveness, trust, proofs>>

Next ==
    \/ \E p \in Peers : Join(p)
    \/ \E p \in Peers : Refresh(p)
    \/ \E p \in Peers : SelfLeave(p)
    \/ \E h \in HeadReplicas : \E p \in Peers : HeadEvict(h, p)
    \/ \E r \in Replicas : \E p \in Peers :
           \E result \in LivenessStates : Probe(r, p, result)
    \/ \E r \in Replicas : \E p \in Peers :
           \E trusted \in BOOLEAN : SetTrust(r, p, trusted)
    \/ \E dst \in Replicas : \E src \in Replicas : Sync(dst, src)

FairSync ==
    \A dst \in Replicas :
        \A src \in Replicas \ {dst} : WF_vars(Sync(dst, src))

Spec == Init /\ [][Next]_vars /\ FairSync

RecordIdentityUnique ==
    \A a \in AllRecords :
        \A b \in AllRecords :
            (/\ a.peer = b.peer
             /\ a.incarnation = b.incarnation
             /\ a.seq = b.seq
             /\ a.writer = b.writer)
            => a = b

WinnerUnique ==
    \A r \in Replicas :
        \A p \in Peers : Cardinality(TopRecords(r, p)) <= 1

SelfAuthorization ==
    \A x \in AllRecords : x.evidence = "self" => x.writer = x.peer

ActiveAuthorization ==
    \A x \in AllRecords :
        x.status = "active" => (x.evidence = "self" /\ x.writer = x.peer)

EvictionAuthorization ==
    \A x \in AllRecords :
        x.evidence = "authoritative"
        => (x.status = "left" /\ x.writer \in HeadReplicas)

LeftHasEvidence ==
    \A x \in AllRecords : x.status = "left" => x.evidence \in EvidenceKinds

EvictionHasAuthoritativeProof ==
    \A x \in AllRecords :
        x.evidence = "authoritative"
        => \E proof \in proofs :
               /\ proof.peer = x.peer
               /\ proof.incarnation = x.incarnation
               /\ proof.seq = x.seq
               /\ proof.writer = x.writer
               /\ proof.verdict = "authoritativeDead"

NoOldIncarnationWins ==
    \A r \in Replicas :
        \A p \in Peers :
            PeerRecords(r, p) # {} => WinnerInc(r, p) = MaxIncAt(r, p)

OnlyActiveRoutes ==
    \A r \in Replicas :
        \A p \in Peers : Routable(r, p) => WinnerStatus(r, p) = "active"

OnlyTrustedPeersRoute ==
    \A r \in Replicas :
        \A p \in Peers : Routable(r, p) => trust[r][p]

AuthoritativeDeadNotRoutable ==
    \A r \in Replicas :
        \A p \in Peers :
            liveness[r][p] = "authoritativeDead" => ~Routable(r, p)

\* Descriptor convergence does not require local liveness or trust to agree.
ReplicatedSEC ==
    \A r1 \in Replicas :
        \A r2 \in Replicas :
            records[r1] = records[r2]
            => \A p \in Peers : DescriptorView(r1, p) = DescriptorView(r2, p)

RegistryConverged ==
    \A r1 \in Replicas :
        \A r2 \in Replicas :
            \A p \in Peers : DescriptorView(r1, p) = DescriptorView(r2, p)

EventualRegistryConvergence == <>[]RegistryConverged

=============================================================================
