# OpenTela CRDT formal specification

This directory contains bounded TLA+ models for the safety and liveness
contracts behind OpenTela's replicated node and service registry. The models
are deliberately smaller than the Go implementation: they preserve the
protocol decisions that affect correctness while abstracting libp2p, Bitswap,
Badger, goroutine scheduling, and serialization details.

The specifications answer three separate questions:

1. Does the logical add/remove data type converge under concurrent operations?
2. Do OpenTela lifecycle rules prevent stale leave or eviction records from
   corrupting a later peer incarnation?
3. Does Merkle-DAG head dissemination recover after message loss, partitions,
   and crash/restart events under explicitly stated fairness assumptions?

Keeping these layers separate is important. A correct CRDT merge function does
not by itself prove that DAG blocks remain retrievable, and convergence of
replicated descriptors does not require every node to have the same local
reachability or trust observation.

## Files

| File | Scope |
| --- | --- |
| `OpenTelaCRDT.tla` | Add-wins observed-remove map, causal priority, deterministic conflict resolution, strong eventual consistency, and eventual convergence. |
| `OpenTelaRegistry.tla` | Peer join, refresh, self-leave, head eviction, rejoin, local liveness/trust projection, and write authorization assumptions. |
| `OpenTelaDissemination.tla` | Head announcements, DAG retrieval, rebroadcast, one finite partition, persistent crash/restart, independent pending-head processing, and auto-ban. |
| `models/Core_2Replicas.cfg` | Two-replica concurrent writes, deterministic conflict resolution, observed delete, and eventual convergence. |
| `models/Core_3Replicas.cfg` | Three-replica safety model for nontrivial synchronization order. |
| `models/LeaveRejoin.cfg` | Worker/head lifecycle model with two peer incarnations. |
| `models/PartitionAndHeal.cfg` | Dissemination with recovery and auto-ban disabled. |
| `models/AutoBan.cfg` | Dissemination with the weaker processed-or-discarded contract. |

## What the models specify

### Logical CRDT state

A write creates an immutable dot `(replica, sequence)`. A delete records the
set of live dots observed at the deleting replica. Therefore an add concurrent
with the delete survives, while an observed add does not. Synchronization is
set union, making duplicate and reordered delivery harmless.

The visible value for a key is chosen by:

1. greatest causal priority; then
2. greatest deterministic `ValueRank`.

`ValueRank` is a finite-model stand-in for the implementation's deterministic
tie-break. The model makes this rule explicit rather than relying on a map or
serialization order.

The checked properties include:

- immutable dot identity;
- tombstones refer only to observed dots;
- causal parents have lower priority than their descendants;
- an observed tombstoned version is never live;
- equal logical payloads yield equal views; and
- bounded writes plus fair synchronization eventually produce a permanently
  converged view.

### Registry lifecycle

The registry model separates two kinds of state:

- **Replicated descriptor state:** incarnation, per-incarnation sequence,
  services, lifecycle status, writer, and evidence.
- **Replica-local observations:** reachability and trust.

The projected routing table is computed from both. Descriptor convergence is
required; local reachability and trust may legitimately differ.

The model gives each peer an incarnation and sequence number. A higher
incarnation always wins over every record from an older incarnation. This
prevents a delayed `LEFT` or eviction record from retiring a peer that has
subsequently rejoined. Within one incarnation, a greater sequence wins; at an
equal sequence, `left` wins over `active`, followed by a deterministic writer
rank.

These fields are an **intended refinement target**, not a claim about the
current Go `Peer` structure. The present implementation should be tested or
changed until its observable lifecycle behavior refines this model.

The checked properties include:

- active and self-leave records are written by the peer itself;
- eviction records are written only by known head replicas;
- every eviction has an authoritative-dead proof in the abstract audit state;
- an old incarnation never becomes the winning descriptor;
- only active descriptors can route requests;
- an authoritative-dead local observation cannot remain routable; and
- equal replicated record sets yield equal descriptor views.

### Merkle-DAG dissemination

The dissemination model treats PubSub and DAG retrieval as separate channels.
An announcement contains only a head CID. A successful fetch obtains and
applies the immutable ancestry rooted at that head. This atomically abstracts
the internal DAG walk without assuming that the PubSub message contains the
block data.

The fault model includes:

- message reordering and duplication through set-valued queues;
- message loss during one finite partition;
- partition healing;
- one persistent-storage crash and restart per replica;
- temporarily unreachable block holders; and
- independent processing of multiple pending heads.

Fairness is applied only to recovery, announcement delivery/rebroadcast, and a
fetch that remains possible. It is not applied to user writes or fault
injection.

With auto-ban disabled, the model checks that every committed block is
eventually processed by every replica. With auto-ban enabled, that statement
is intentionally weakened: every committed block is eventually processed or
covered by a branch that the replica has explicitly discarded. A local
permanent ban cannot simultaneously support an unconditional eventual-delivery
claim.

## Assumptions and exclusions

The initial model covers crash, omission, delay, reordering, duplication, and
partition faults. It does not model Byzantine peers. In particular, a source
field such as `EvictedBy` is not cryptographic authorization. A future signed
write protocol should add a property of the form:

```text
accepted(record, key) => signer(record) is authorized for key
```

The dissemination liveness properties assume:

- partitions eventually heal;
- crashed replicas eventually restart with their stored DAG blocks;
- continuously enabled announcements and fetches are weakly fair; and
- the bounded execution eventually stops creating new writes.

Removing any of these assumptions changes the strongest property that can be
proved.

## Running the models

Requirements:

- Java 11 or newer;
- `curl`; and
- `sha1sum`.

Run:

```bash
./spec/run-models.sh
```

The script downloads the pinned TLA+ tools release into `spec/.tools`, verifies
its checksum, parses all modules with SANY, and runs TLC with one worker. To use
an existing tools JAR, provide its SHA-1 as well unless it is the pinned
1.7.4 artifact:

```bash
TLA2TOOLS_JAR=/path/to/tla2tools.jar \
TLA2TOOLS_SHA1=$(sha1sum /path/to/tla2tools.jar | cut -d' ' -f1) \
./spec/run-models.sh
```

The two-replica core configuration checks both safety and liveness. The
three-replica core configuration checks safety with a single value, which
exercises synchronization order without making pull-request CI depend on a
much larger liveness graph. The remaining configurations check registry
lifecycle and dissemination recovery. All are intentionally small enough for
pull-request CI. For deeper exploration, increase replica counts and write bounds locally, then
use symmetry sets or targeted scenario modules to control the state space.

## Mapping counterexamples back to Go

A TLC trace should be translated into an implementation schedule rather than
fixed only in the model. The useful implementation-level operations are:

- local `Put` and `Delete`;
- delayed, duplicated, or reordered head broadcasts;
- per-CID DAG fetch success, timeout, and recovery;
- partition and heal;
- crash and restart with or without retained storage;
- peer self-leave, head eviction, and rejoin; and
- tombstone compaction or CID auto-ban.

The existing in-memory broadcaster and controllable DAG-service tests under
`src/internal/protocol/go-ds-crdt` are natural places to replay minimized model
counterexamples. The implementation test oracle should compare both the CRDT
store and the projected in-memory node table; equality of only one is
insufficient.

## Next refinement steps

1. Add a pure Go reference model matching `OpenTelaCRDT.tla` and fuzz generated
   schedules against the real datastore.
2. Expose a canonical test-only snapshot of dots, tombstones, processed CIDs,
   heads, bans, visible values, and the projected node table.
3. Add incarnation and sequence semantics to lifecycle records, or document and
   model a different explicit conflict rule.
4. Model tombstone compaction only after defining the causal-stability or
   durability condition that makes deletion metadata safe to remove.
5. Add signed write authorization before claiming Byzantine safety.
