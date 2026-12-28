import FormalRV.Core.Gate

/-!
# Babbush QROM read gadget as `Gate` data

This module defines Babbush's QROM read (Babbush et al. arXiv:1805.03662, Gidney arXiv:1812.00954)
as concrete `Gate` data, generic in the table `T : Nat → Nat`, the address width `nAddr` and the
word width `nWord`; it contains definitions only. The read `babbushQROMRead` is one shared
unary-iteration selection tree `qromTree` of depth `nAddr`: each internal node splits its select
wire with one `CCX` and two `CX`, so the tree has `nodeCount nAddr = 2^nAddr - 1` Toffoli nodes, and
each leaf XORs `T v` into the word register with the Toffoli-free `leafCopy`. The select ancillas
are numbered by a contiguous preorder index, with `ancCount d = 2^(d+1) - 2` wires per depth-`d`
subtree, and are left set along the selected root-to-leaf path. The Toffoli count and well-typedness
are in `BabbushQROMResource.lean`, the semantic correctness in `BabbushQROMCorrect.lean`.

The gadget is Babbush et al. §3A. Because the `2^nAddr - 1` internal AND nodes are shared across all
addresses, the Toffoli count is independent of `T` and `nWord`, against `nAddr · 2^nAddr` for a
per-entry cascade. A node with select wire `p`, splitting on address bit `i`, sets
`c1 := p ∧ addr[i]` (one `CCX`, the node's only Toffoli) and `c0 := p XOR c1 = p ∧ ¬addr[i]` (two
`CX`).

## Wire layout

All wires are supplied by the caller (`addr`, `word`, `anc` as maps `Nat → Nat`):
* `addr i` (`i < nAddr`): address bit `i`, LSB-first; read and preserved;
* `word j` (`j < nWord`): output register bit `j`; receives `T[address]` by XOR;
* `anc s` (`s < ancCount nAddr`): the select ancillas, one per non-root node, in preorder;
* `root`: the root selection control, held `true` for a plain read; preserved.

The ancillas are left set along the root-to-leaf path picked by the address; releasing them costs
either the reverse gate (another `2^nAddr - 1` Toffoli) or a measurement-based uncompute.
-/

namespace FormalRV.Arithmetic.BabbushQROM

open FormalRV.Framework
open FormalRV.Framework.Gate

/-! ## Contiguous ancilla indexing

The select ancillas are numbered by a contiguous preorder walk.  A node at
address bit `i`, owning the ancilla block starting at offset `base`, gives its
two children the slots `anc base` (`bit = 1` child) and `anc (base+1)`
(`bit = 0` child); the two children's subtree blocks then occupy
`[base+2, base+2+ancCount e)` and `[base+2+ancCount e, base+2+2·ancCount e)`.
All four are pairwise disjoint, which the correctness / well-typed inductions
need.

Two size functions are needed and must not be conflated:

  • `nodeCount d = 2^d − 1` : internal (Toffoli / `CCX`) nodes of a depth-`d`
    subtree — drives the Toffoli count.
  • `ancCount d = 2^(d+1) − 2` : ancilla wires a depth-`d` subtree consumes when
    its own select wire is supplied from outside (each of its two children needs
    a fresh select wire + its own subtree's ancillas):
    `ancCount (e+1) = 2 + 2·ancCount e`, `ancCount 0 = 0`.

  (Conflating the two causes a real collision at depth-1 nodes, where the two
  leaf children would otherwise share an ancilla slot.) -/

/-- Number of internal (Toffoli) nodes in a complete binary tree of depth `d`
(`2^d` leaves): `2^d − 1`.  Drives the Toffoli count. -/
def nodeCount : Nat → Nat
  | 0     => 0
  | d + 1 => 1 + 2 * nodeCount d

/-- Number of ancilla wires a depth-`d` subtree consumes when its root select
wire is supplied externally: `2^(d+1) − 2`.  Drives the wire layout.  Each
child needs a fresh select wire (`+2`) plus its own subtree's ancillas
(`2·ancCount e`). -/
def ancCount : Nat → Nat
  | 0     => 0
  | d + 1 => 2 + 2 * ancCount d

/-! ## Leaf: word copy

At a leaf the matched address is the full prefix `v`; copy `T v` into the word
register by `CX root_of_leaf (word j)` for each set bit `j` of `T v`.  A `Bool`
guard `T v testBit j` selects which word wires are targeted; all are `CX`
(Toffoli-free). -/

/-- Copy the classical word `w` (here `w = T v`) into word wires
`word 0 … word (nWord−1)`, controlled by the leaf's select wire `sel`.
Bit `j` of `w` set ⇒ `CX sel (word j)`.  Built by descending recursion on the
remaining bit count `k` (targets bits `nWord−k … nWord−1`). -/
def leafCopyFrom (sel : Nat) (word : Nat → Nat) (w : Nat) : Nat → Gate
  | 0     => Gate.I
  | k + 1 =>
      let j := k               -- emit bits high-to-low; order is irrelevant (disjoint targets)
      if w.testBit j then
        seq (leafCopyFrom sel word w k) (Gate.CX sel (word j))
      else
        leafCopyFrom sel word w k

/-- Full leaf word copy over all `nWord` bits of `w`. -/
def leafCopy (sel : Nat) (word : Nat → Nat) (nWord : Nat) (w : Nat) : Gate :=
  leafCopyFrom sel word w nWord

/-! ## The selection tree

`qromTree d i base sel v` reads the depth-`d` subtree rooted at select wire
`sel` (which is set iff the top `nAddr − d` address bits equal the prefix `v`),
splitting on address bit `i` next, using the ancilla block starting at `base`.

  • `d = 0`  : leaf — copy `T v` into the word register (controlled by `sel`).
  • `d = e+1`: internal node.
        c1 := anc base            (child for addr[i] = 1, matched prefix v + 2^i)
        c0 := anc (base + 1)      (child for addr[i] = 0, prefix v)
     Gates:
        CCX sel (addr i) c1       -- c1 := sel ∧ addr[i]      (the one Toffoli)
        CX  sel c0                -- c0 := sel
        CX  c1  c0                -- c0 := sel XOR c1 = sel ∧ ¬addr[i]
        <recurse into c1 subtree>  <recurse into c0 subtree>

Ancilla allocation (contiguous from `base`): `c1 = base`, `c0 = base + 1`; the
`c1` subtree uses `[base+2, base+2+ancCount e)`; the `c0` subtree
`[base+2+ancCount e, base+2+2·ancCount e)`.  Total slots used =
`2 + 2·ancCount e = ancCount (e+1)`.  The two child slots and the two child
subtree blocks are pairwise disjoint — the property the correctness/well-typed
inductions rely on. -/
def qromTree (addr word anc : Nat → Nat) (nWord : Nat) (T : Nat → Nat)
    : Nat → Nat → Nat → Nat → Nat → Gate
  | 0,     _i, _base, sel, v => leafCopy sel word nWord (T v)
  | e + 1, i,  base,  sel, v =>
      let c1 := anc base                            -- child for addr[i] = 1
      let c0 := anc (base + 1)                       -- child for addr[i] = 0
      seq (Gate.CCX sel (addr i) c1)
      (seq (Gate.CX sel c0)
      (seq (Gate.CX c1 c0)
      (seq (qromTree addr word anc nWord T e (i - 1) (base + 2) c1 (v + 2 ^ i))
           (qromTree addr word anc nWord T e (i - 1) (base + 2 + ancCount e) c0 v))))

/-! ## The Babbush QROM read

Reads the classical table `T` at the address held on wires `addr 0 … addr
(nAddr−1)` (LSB-first), XORing `T[address]` into the word register `word 0 …
word (nWord−1)`, via the shared depth-`nAddr` selection tree.  The tree
ancillas live at wires `anc 0 … anc (ancCount nAddr − 1)`
(`ancCount nAddr = 2^(nAddr+1) − 2`; the caller places them via `anc` and
supplies the disjointness facts in `Layout`).

`root` is the root selection control (held `true`).  The top split is on the
most-significant address bit `nAddr − 1`. -/
def babbushQROMRead (nAddr nWord : Nat) (addr word anc : Nat → Nat) (root : Nat)
    (T : Nat → Nat) : Gate :=
  qromTree addr word anc nWord T nAddr (nAddr - 1) 0 root 0

end FormalRV.Arithmetic.BabbushQROM
