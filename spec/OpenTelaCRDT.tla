--------------------------- MODULE OpenTelaCRDT ---------------------------
\* Abstract state-based model of OpenTela's add-wins observed-remove map.
\*
\* A Put creates an immutable dot. A Delete tombstones exactly the live dots
\* observed by the deleting replica. Replicas synchronize by set union.
\* The materialized value is selected by highest causal priority and then by a
\* deterministic finite value rank. Values are represented by positive
\* natural numbers solely to model the implementation's lexicographic tie-break.

EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Replicas, Keys, Values, MaxWrites

ASSUME /\ IsFiniteSet(Replicas)
       /\ IsFiniteSet(Keys)
       /\ IsFiniteSet(Values)
       /\ Cardinality(Replicas) >= 2
       /\ Cardinality(Keys) >= 1
       /\ Cardinality(Values) >= 1
       /\ Values \subseteq Nat \ {0}
       /\ MaxWrites \in Nat
       /\ MaxWrites > 0

MaxPriority == Cardinality(Replicas) * MaxWrites
Dot == [replica : Replicas, seq : 1..MaxWrites]

AddRecord ==
    [ key      : Keys,
      value    : Values,
      dot      : Dot,
      priority : 1..MaxPriority,
      parents  : SUBSET Dot ]

VARIABLES clock, adds, tombs
vars == <<clock, adds, tombs>>

TypeOK ==
    /\ clock \in [Replicas -> 0..MaxWrites]
    /\ adds  \in [Replicas -> SUBSET AddRecord]
    /\ tombs \in [Replicas -> SUBSET Dot]

AllAdds == UNION {adds[r] : r \in Replicas}
KnownDots(r) == {a.dot : a \in adds[r]}
LiveAdds(r, k) == {a \in adds[r] : a.key = k /\ a.dot \notin tombs[r]}

MaxNat(S) ==
    IF S = {}
    THEN 0
    ELSE CHOOSE m \in S : \A n \in S : n <= m

MaxKnownPriority(r) == MaxNat({a.priority : a \in adds[r]})
MaxLivePriority(r, k) == MaxNat({a.priority : a \in LiveAdds(r, k)})

TopRank(r, k) ==
    LET top == {a \in LiveAdds(r, k) : a.priority = MaxLivePriority(r, k)}
    IN MaxNat({a.value : a \in top})

NoValue == 0

View(r, k) ==
    IF LiveAdds(r, k) = {}
    THEN NoValue
    ELSE CHOOSE v \in Values :
             /\ v = TopRank(r, k)
             /\ \E a \in LiveAdds(r, k) :
                    /\ a.priority = MaxLivePriority(r, k)
                    /\ a.value = v

Init ==
    /\ clock = [r \in Replicas |-> 0]
    /\ adds  = [r \in Replicas |-> {}]
    /\ tombs = [r \in Replicas |-> {}]

LocalPut(r, k, v) ==
    /\ clock[r] < MaxWrites
    /\ LET d == [replica |-> r, seq |-> clock[r] + 1]
           p == MaxKnownPriority(r) + 1
           a == [key      |-> k,
                 value    |-> v,
                 dot      |-> d,
                 priority |-> p,
                 parents  |-> KnownDots(r)]
       IN /\ p <= MaxPriority
          /\ clock' = [clock EXCEPT ![r] = @ + 1]
          /\ adds'  = [adds  EXCEPT ![r] = @ \cup {a}]
          /\ UNCHANGED tombs

LocalDelete(r, k) ==
    LET observed == {a.dot : a \in LiveAdds(r, k)}
        newTombs == observed \ tombs[r]
    IN /\ newTombs # {}
       /\ tombs' = [tombs EXCEPT ![r] = @ \cup newTombs]
       /\ UNCHANGED <<clock, adds>>

Sync(dst, src) ==
    /\ dst # src
    /\ ~(adds[src] \subseteq adds[dst] /\ tombs[src] \subseteq tombs[dst])
    /\ adds'  = [adds  EXCEPT ![dst] = @ \cup adds[src]]
    /\ tombs' = [tombs EXCEPT ![dst] = @ \cup tombs[src]]
    /\ UNCHANGED clock

Next ==
    \/ \E r \in Replicas : \E k \in Keys : \E v \in Values : LocalPut(r, k, v)
    \/ \E r \in Replicas : \E k \in Keys : LocalDelete(r, k)
    \/ \E dst \in Replicas : \E src \in Replicas : Sync(dst, src)

FairSync ==
    \A dst \in Replicas :
        \A src \in Replicas \ {dst} : WF_vars(Sync(dst, src))

Spec == Init /\ [][Next]_vars /\ FairSync

\* Every dot names exactly one immutable add operation.
DotUniqueness ==
    \A a \in AllAdds :
        \A b \in AllAdds : a.dot = b.dot => a = b

\* A replica cannot hold a tombstone for an add it has never learned.
TombstonesObserved ==
    \A r \in Replicas :
        \A d \in tombs[r] : \E a \in adds[r] : a.dot = d

\* A write causally succeeds every add known when the write was issued.
CausalPriority ==
    \A a \in AllAdds :
        \A b \in AllAdds : b.dot \in a.parents => b.priority < a.priority

\* The abstract live set never contains a tombstoned dot.
ObservedRemoveSafety ==
    \A r \in Replicas :
        \A k \in Keys :
            \A a \in LiveAdds(r, k) : a.dot \notin tombs[r]

ViewTypeOK ==
    \A r \in Replicas :
        \A k \in Keys : View(r, k) \in Values \cup {NoValue}

\* Equal logical payloads always produce equal materialized views.
StrongEventualConsistency ==
    \A r1 \in Replicas :
        \A r2 \in Replicas :
            (adds[r1] = adds[r2] /\ tombs[r1] = tombs[r2])
            => \A k \in Keys : View(r1, k) = View(r2, k)

Converged ==
    \A r1 \in Replicas :
        \A r2 \in Replicas :
            \A k \in Keys : View(r1, k) = View(r2, k)

\* Writes and tombstones are bounded. With fair pairwise synchronization,
\* every behavior eventually reaches a permanently converged view.
EventualConvergence == <>[]Converged

=============================================================================
