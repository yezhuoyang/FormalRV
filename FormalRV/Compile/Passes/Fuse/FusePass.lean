import FormalRV.Compile.Passes.Select.SelectSound
import FormalRV.Compile.Passes.Layout.LayoutRules

/-!
# The optional passes `fuse-cx`, `fuse-cz` and `fuse-hcxh` on VQEC

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.11.  OCaml:
`compiler/lib/qppm_to_qec/lowering/lower_fuse.ml`, which reproduces R1's `fusable_cx`
(`Fused_two_qubit.spine_take`, `Fused_two_qubit.match_fused`).

At every node, the first seventeen items of the node's statement spine are ppmc's `CX` pattern
(three `|Y+⟩` quarter rotations on `Z_c X_t`, `Z_c`, `X_t`) or its `CZ` pattern (on `Z_c`,
`Z_t`, `Z_c Z_t`), with one control factor, one target factor, three ports and six distinct
records, each read by its own frame.  The pattern becomes one leaf, `VLeaf.fused`, and the rest
of the spine is visited again; otherwise the node's children are visited.  A window never
reaches from a left-nested subtree into the sibling after it, as in R1's walk.

`fuse-hcxh` (R1's `match_hcxh`, tried first when selected) takes forty-seven items: ppmc's `H`
on the target (three same-sign quarters on `Z_t`, `X_t`, `Z_t`), the `CX` pattern, and the `H`
again, with the eighteen records pairwise distinct; they become one leaf, `VLeaf.fusedH`.

A fused leaf means its leaves (`vLeaf`, `fusedLeaves`, `fusedHLeaves`); what differs is the
layout, the lattice-surgery gate (`Lays.fused`, `Lays.fusedH`).  Both functions recurse on fuel,
the program's size, so the kernel can evaluate them.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fuse

open FormalRV.Compile.Passes.Select
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax (LFactor)
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.PPM.Prog (PKind)

/-- The nodes of a program: fuel enough for any walk over it. -/
def size : VProg → Nat
  | .seq a b => size a + size b + 1
  | .forRange _ _ _ b | .forDown _ _ b | .guard _ b => size b + 1
  | .ite _ a b => size a + size b + 1
  | _ => 1

/-- `Fused_two_qubit.spine_take`: the first `k` items of the statement spine and the rest; a
left-nested sequence is reassociated as it is taken.  With `nop` (R1 with `fuse-cx-pair`), a `skip`
at the head of a sequence is no item.  `fuel` bounds the steps. -/
def spineTake (nop : Bool) : Nat → Nat → VProg → Option (List VProg × VProg)
  | _, 0, p => some ([], p)
  | 0, _ + 1, _ => none
  | fuel + 1, k + 1, .seq (.seq a b) rest => spineTake nop fuel (k + 1) (.seq a (.seq b rest))
  | fuel + 1, k + 1, .seq .skip rest =>
      if nop then spineTake nop fuel (k + 1) rest
      else (spineTake nop fuel k rest).map fun r ↦ (.skip :: r.1, r.2)
  | _, _ + 1, .skip => none
  | fuel + 1, k + 1, .seq x rest => (spineTake nop fuel k rest).map fun r ↦ (x :: r.1, r.2)
  | _, 1, x => some ([x], .skip)
  | _, _, _ => none

/-- Equal expressions up to normalisation (R1's `key`). -/
def sameE (a b : IdxExpr) : Bool := decide (Core.Symbolic.norm a = FormalRV.Core.Symbolic.norm b)

/-- R1's `same` on selected factors: family, kind, block and logical index. -/
def sameF (f g : LFactor) : Bool :=
  f.lfam == g.lfam && f.lkind == g.lkind && sameE f.patch g.patch && sameE f.logical g.logical

/-- A data operand, the same factor as `f`. -/
def sameD (f : LFactor) : Operand → Bool
  | .data g => sameF f g
  | _ => false

/-- A port operand `kind[slot]`. -/
def portB (kind : PKind) (slot : IdxExpr) : Operand → Bool
  | .port e k => k == kind && sameE e slot
  | _ => false

/-- The same record cell (R1's `record`). -/
def sameR (r s : CSite) : Bool := r.reg == s.reg && sameE r.idx s.idx

/-- Pairwise, decided. -/
def pairwiseB {α : Type} (R : α → α → Bool) : List α → Bool
  | [] => true
  | a :: rest => rest.all (R a) && pairwiseB R rest

/-- Six records, each read by its frame, pairwise distinct (R1's `reads`). -/
def readsB (rs ss : List CSite) : Bool :=
  rs.length == ss.length && (rs.zip ss).all (fun p ↦ sameR p.1 p.2) &&
    pairwiseB Layout.sdistinct rs

/-- **R1's `match_fused`** on seventeen VQEC items. -/
def matchFused (items : List VProg) : Option VLeaf :=
  match items with
  | [.leaf (.prepare .yState a₀), .leaf (.measure [.data c, .data t, za₀] r₀),
      .leaf (.measure [xa₀] r₁), .leaf (.condFrame s₀ [c₂, t₂]), .leaf (.condFrame s₁ [c₃, t₃]),
      .leaf (.prepare .yState a₁), .leaf (.measure [c₄, za₁] r₂), .leaf (.measure [xa₁] r₃),
      .leaf (.condFrame s₂ [c₅]), .leaf (.condFrame s₃ [c₆]), .leaf (.frame [c₇]),
      .leaf (.prepare .yState a₂), .leaf (.measure [t₄, za₂] r₄), .leaf (.measure [xa₂] r₅),
      .leaf (.condFrame s₄ [t₅]), .leaf (.condFrame s₅ [t₆]), .leaf (.frame [t₇])] =>
      if c.lkind == .z && t.lkind == .x && [c₂, c₃, c₄, c₅, c₆, c₇].all (sameD c) &&
          [t₂, t₃, t₄, t₅, t₆, t₇].all (sameD t) && portB .z a₀ za₀ && portB .x a₀ xa₀ &&
          portB .z a₁ za₁ && portB .x a₁ xa₁ && portB .z a₂ za₂ && portB .x a₂ xa₂ &&
          readsB [r₀, r₁, r₂, r₃, r₄, r₅] [s₀, s₁, s₂, s₃, s₄, s₅] then
        some (.fused .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)
      else none
  | [.leaf (.prepare .yState a₀), .leaf (.measure [.data z, za₀] r₀), .leaf (.measure [xa₀] r₁),
      .leaf (.condFrame s₀ [z₂]), .leaf (.condFrame s₁ [z₃]), .leaf (.frame [z₄]),
      .leaf (.prepare .yState a₁), .leaf (.measure [.data w, za₁] r₂), .leaf (.measure [xa₁] r₃),
      .leaf (.condFrame s₂ [w₂]), .leaf (.condFrame s₃ [w₃]), .leaf (.frame [w₄]),
      .leaf (.prepare .yState a₂), .leaf (.measure [z₅, w₅, za₂] r₄), .leaf (.measure [xa₂] r₅),
      .leaf (.condFrame s₄ [z₆, w₆]), .leaf (.condFrame s₅ [z₇, w₇])] =>
      if z.lkind == .z && w.lkind == .z && [z₂, z₃, z₄, z₅, z₆, z₇].all (sameD z) &&
          [w₂, w₃, w₄, w₅, w₆, w₇].all (sameD w) && portB .z a₀ za₀ && portB .x a₀ xa₀ &&
          portB .z a₁ za₁ && portB .x a₁ xa₁ && portB .z a₂ za₂ && portB .x a₂ xa₂ &&
          readsB [r₀, r₁, r₂, r₃, r₄, r₅] [s₀, s₁, s₂, s₃, s₄, s₅] then
        some (.fused .cz z w a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅)
      else none
  | _ => none

/-! The pattern's items are the fused leaf's seventeen leaves (`fusedLeaves`) up to normal form:
checked directly, so that soundness never inspects the pattern (`FusePassSound`). -/

/-- The same operand up to normal form. -/
def operandEquivB : Operand → Operand → Bool
  | .data f, .data g => sameF f g
  | .port e k, .port e' k' => k == k' && sameE e e'
  | _, _ => false

def opsEquivB : List Operand → List Operand → Bool
  | [], [] => true
  | o :: os, o' :: os' => operandEquivB o o' && opsEquivB os os'
  | _, _ => false

/-- The same leaf up to normal form, for the leaves a pattern has. -/
def leafEquivB : VLeaf → VLeaf → Bool
  | .prepare sp a, .prepare sp' a' => sp == sp' && sameE a a'
  | .measure ops r, .measure ops' r' => opsEquivB ops ops' && sameR r r'
  | .condFrame s ops, .condFrame s' ops' => sameR s s' && opsEquivB ops ops'
  | .frame ops, .frame ops' => opsEquivB ops ops'
  | _, _ => false

/-- The items are these leaves, up to normal form. -/
def itemsEquivB : List VProg → List VLeaf → Bool
  | [], [] => true
  | .leaf l :: items, l' :: ls => leafEquivB l l' && itemsEquivB items ls
  | _, _ => false

/-- R1's `h_block` on fifteen items, proposed: the first quarter's factor, a `Z` factor, and the
three quarters' ports and records.  `fusableH` checks the items against `hLeaves`. -/
def hBlock : List VProg → Option (LFactor × Trio)
  | [.leaf (.prepare _ a₀), .leaf (.measure (.data z :: _) r₀), .leaf (.measure _ r₁), _, _,
      .leaf (.prepare _ a₁), .leaf (.measure _ r₂), .leaf (.measure _ r₃), _, _,
      .leaf (.prepare _ a₂), .leaf (.measure _ r₄), .leaf (.measure _ r₅), _, _] =>
      if z.lkind == .z then some (z, ⟨a₀, a₁, a₂, r₀, r₁, r₂, r₃, r₄, r₅⟩) else none
  | _ => none

/-- **R1's `match_hcxh`** on forty-seven VQEC items: `H_t`, the `CX` pattern on `(c, t)`, `H_t`,
the eighteen records pairwise distinct. -/
def matchHCXH (items : List VProg) : Option VLeaf :=
  match hBlock (items.take 15), matchFused ((items.drop 15).take 17), hBlock (items.drop 32) with
  | some (t, h₁), some (.fused .cx c _ a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅), some (_, h₂) =>
      let p : Trio := ⟨a₀, a₁, a₂, r₀, r₁, r₂, r₃, r₄, r₅⟩
      if pairwiseB Layout.sdistinct (h₁.records ++ p.records ++ h₂.records) then
        some (.fusedH c t h₁ p h₂)
      else none
  | _, _, _ => none

/-- `fuse-hcxh` at this node: the fused leaf and the rest of the spine. -/
def fusableH (nop : Bool) (p : VProg) : Option (VLeaf × VProg) :=
  match spineTake nop (size p) 47 p with
  | none => none
  | some (items, rest) =>
      match matchHCXH items with
      | some (.fusedH c t h₁ q h₂) =>
          if itemsEquivB items (fusedHLeaves c t h₁ q h₂) then some (.fusedH c t h₁ q h₂, rest)
          else none
      | _ => none

/-- R1's `fusable_h` on fifteen items, proposed: the first quarter's factor, on `Z` or `X`, gives
the qubit's `Z` factor and the order; `fusableHad` checks the items against `hadLeaves`. -/
def hadOf : List VProg → Option VLeaf
  | [.leaf (.prepare _ a₀), .leaf (.measure (.data f :: _) r₀), .leaf (.measure _ r₁), _, _,
      .leaf (.prepare _ a₁), .leaf (.measure _ r₂), .leaf (.measure _ r₃), _, _,
      .leaf (.prepare _ a₂), .leaf (.measure _ r₄), .leaf (.measure _ r₅), _, _] =>
      if f.lkind == .z || f.lkind == .x then
        some (.hadamard { f with lkind := .z } (f.lkind == .x) ⟨a₀, a₁, a₂, r₀, r₁, r₂, r₃, r₄, r₅⟩)
      else none
  | _ => none

/-- `fuse-h` at this node: the fused leaf and the rest of the spine. -/
def fusableHad (nop : Bool) (p : VProg) : Option (VLeaf × VProg) :=
  match spineTake nop (size p) 15 p with
  | none => none
  | some (items, rest) =>
      match hadOf items with
      | some (.hadamard q xFirst h) =>
          if itemsEquivB items (hadLeaves q xFirst h) then some (.hadamard q xFirst h, rest)
          else none
      | _ => none

/-- `fuse-cx` / `fuse-cz` at this node: the fused leaf and the rest of the spine. -/
def fusableCZ (fz : FuseKind → Bool) (p : VProg) : Option (VLeaf × VProg) :=
  match spineTake (fz .pair) (size p) 17 p with
  | none => none
  | some (items, rest) =>
      match matchFused items with
      | some (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) =>
          if fz g.kind && (g != .cz || !sameF c t) &&
              itemsEquivB items (fusedLeaves g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) then
            some (.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅, rest)
          else none
      | _ => none

/-- R1's `match_fused_pair` on twenty-three items, proposed; `fusablePair` checks the items against
`pairLeaves`. -/
def pairOf : List VProg → Option VLeaf
  | [.leaf (.prepare _ a₀), .leaf (.measure (.data c :: .data t :: _) r₀), .leaf (.measure _ r₁),
      _, _, _, .leaf (.prepare _ a₁), .leaf (.measure _ r₂), .leaf (.measure _ r₃), _, _, _,
      .leaf (.prepare _ a₂), .leaf (.measure (_ :: .data u :: _) r₄), .leaf (.measure _ r₅), _, _,
      .leaf (.prepare _ a₃), .leaf (.measure _ r₆), .leaf (.measure _ r₇), _, _, _] =>
      if c.lkind == .z && t.lkind == .x && u.lkind == .x &&
          pairwiseB Layout.sdistinct [r₀, r₁, r₂, r₃, r₄, r₅, r₆, r₇] then
        some (.fusedPair c t u ⟨a₀, a₁, a₂, r₀, r₁, r₂, r₃, r₄, r₅⟩ a₃ r₆ r₇)
      else none
  | _ => none

/-- `fuse-cx-pair` at this node: the fused leaf and the rest of the spine. -/
def fusablePair (p : VProg) : Option (VLeaf × VProg) :=
  match spineTake true (size p) 23 p with
  | none => none
  | some (items, rest) =>
      match pairOf items with
      | some (.fusedPair c t u q a₃ r₆ r₇) =>
          if itemsEquivB items (pairLeaves c t u q a₃ r₆ r₇) then
            some (.fusedPair c t u q a₃ r₆ r₇, rest)
          else none
      | _ => none

/-! ### `fuse-ccz` -/

/-- A guard's body: its leaves, in sequence. -/
def bodyEquivB : VProg → List VLeaf → Bool
  | .skip, [] => true
  | .leaf l, [l'] => leafEquivB l l'
  | .seq (.leaf l) rest, l' :: ls => leafEquivB l l' && bodyEquivB rest ls
  | _, _ => false

/-- The items are these items with guards, up to normal form. -/
def itemsEquivG : List VProg → List GItem → Bool
  | [], [] => true
  | .leaf l :: items, .leaf l' :: gs => leafEquivB l l' && itemsEquivG items gs
  | .guard s body :: items, .guard s' ls :: gs =>
      sameR s s' && bodyEquivB body ls && itemsEquivG items gs
  | _, _ => false

/-- The leaves of a guard's body. -/
def bodyLeaves : VProg → Option (List VLeaf)
  | .skip => some []
  | .leaf l => some [l]
  | .seq (.leaf l) rest => (bodyLeaves rest).map (l :: ·)
  | _ => none

/-- One `|T⟩` injection's five items, proposed: its port and records, and its guarded quarter's. -/
def parseUnit : List VProg → Option (TUnit × List VProg)
  | .leaf (.prepare _ a) :: .leaf (.measure _ r₀) :: .leaf (.measure _ r₁) :: _ ::
      .guard _ body :: rest =>
      match bodyLeaves body with
      | some [.prepare _ q, .measure _ q₀, .measure _ q₁, _, _] =>
        some (⟨a, r₀, r₁, q, q₀, q₁⟩, rest)
      | _ => none
  | _ => none

/-- A trailing quarter's six items, proposed. -/
def parseQuart : List VProg → Option (Quart × List VProg)
  | .leaf (.prepare _ a) :: .leaf (.measure _ r₀) :: .leaf (.measure _ r₁) :: _ :: _ :: _ :: rest =>
      some (⟨a, r₀, r₁⟩, rest)
  | _ => none

/-- The first factor an injection's axis measurement names. -/
def axisOf : List VProg → Option LFactor
  | _ :: .leaf (.measure (.data f :: _) _) :: _ => some f
  | _ => none

/-- R1's `match_ccz` on fifty-three items, proposed: seven injections, the fourth to sixth with
their trailing quarters; `fusableCcz` checks the items against `cczGItems`. -/
def cczOf (items : List VProg) : Option VLeaf := do
  let (u₁, i₁) ← parseUnit items
  let (u₂, i₂) ← parseUnit i₁
  let (u₃, i₃) ← parseUnit i₂
  let (u₄, i₄) ← parseUnit i₃
  let (n₄, i₅) ← parseQuart i₄
  let (u₅, i₆) ← parseUnit i₅
  let (n₅, i₇) ← parseQuart i₆
  let (u₆, i₈) ← parseUnit i₇
  let (n₆, i₉) ← parseQuart i₈
  let (u₇, _) ← parseUnit i₉
  let a ← axisOf items
  let b ← axisOf i₁
  let c ← axisOf i₂
  return .ccz a b c [u₁, u₂, u₃, u₄, u₅, u₆, u₇] [n₄, n₅, n₆]

/-- `fuse-ccz` at this node: the fused leaf and the rest of the spine.  The three qubits are `Z`
factors of different qubits, and the pattern's records are pairwise apart. -/
def fusableCcz (nop : Bool) (p : VProg) : Option (VLeaf × VProg) :=
  match spineTake nop (size p) 53 p with
  | none => none
  | some (items, rest) =>
      match cczOf items with
      | some (.ccz a b c us ns) =>
          if a.lkind == .z && b.lkind == .z && c.lkind == .z && !sameF a b && !sameF a c &&
              !sameF b c && Layout.sdistinctAll (cczRecords us ns) &&
              itemsEquivG items (cczGItems a b c us ns) then
            some (.ccz a b c us ns, rest)
          else none
      | _ => none

/-! ### `fuse-toffoli` -/

/-- A positive quarter’s five items, proposed: its port and records. -/
def parseQuart5 : List VProg → Option (Quart × List VProg)
  | .leaf (.prepare _ a) :: .leaf (.measure _ r₀) :: .leaf (.measure _ r₁) :: _ :: _ :: rest =>
      some (⟨a, r₀, r₁⟩, rest)
  | _ => none

/-- R1’s `match_toffoli` on items, proposed: `[Q(Z_t)] Q(X_t)`, the frame, the fifty-three items
of `CCZ(a, b, t)`, `Q(X_t) [Q(Z_t)]`, the brackets there when `preP` and `postP`;
`fusableToffoli` checks the items against `toffGItems`. -/
def toffOf (t : LFactor) (preP postP : Bool) (items : List VProg) : Option VLeaf := do
  let (pre, i₁) ← if preP then (parseQuart5 items).map fun r ↦ (some r.1, r.2)
    else some (none, items)
  let (x₁, i₂) ← parseQuart5 i₁
  let i₃ := i₂.drop 1
  match cczOf i₃ with
  | some (.ccz a b _ us ns) =>
      let (x₂, i₅) ← parseQuart5 (i₃.drop 53)
      let post ← if postP then (parseQuart5 i₅).map fun r ↦ some r.1 else some none
      return .toffoli a b t pre x₁ us ns x₂ post
  | _ => none

/-- One attempt at `fuse-toffoli`: the pattern with or without its brackets, on `n` items. -/
def toffAttempt (nop : Bool) (p : VProg) (n : Nat) (t : LFactor) (preP postP : Bool) :
    Option (VLeaf × VProg) :=
  match spineTake nop (size p) n p with
  | none => none
  | some (items, rest) =>
      match toffOf t preP postP items with
      | some (.toffoli a b t' pre x₁ us ns x₂ post) =>
          if a.lkind == .z && b.lkind == .z && t'.lkind == .z && !sameF a b && !sameF a t' &&
              !sameF b t' && Layout.sdistinctAll (toffRecords pre x₁ us ns x₂ post) &&
              itemsEquivG items (toffGItems a b t' pre x₁ us ns x₂ post) then
            some (.toffoli a b t' pre x₁ us ns x₂ post, rest)
          else none
      | _ => none

/-- The items of the pattern without its trailing bracket: sixty-four, and five more for a
leading one. -/
def toffLen (preP : Bool) : Nat := if preP then 69 else 64

/-- `fuse-toffoli` at this node (R1’s `match_toffoli`): a head quarter on `Z_t` is the present
`Q(Z_t)` bracket, one on `X_t` the first `Q(X_t)`; the trailing bracket is tried first. -/
def fusableToffoli (nop : Bool) (p : VProg) : Option (VLeaf × VProg) :=
  match spineTake nop (size p) 5 p with
  | some (.leaf (.prepare .yState _) :: .leaf (.measure [.data f, _] _) :: _, _) =>
      let t : LFactor := { f with lkind := .z }
      let n₁ := toffLen (f.lkind == .z)
      if f.lkind == .z || f.lkind == .x then
        match toffAttempt nop p (n₁ + 5) t (f.lkind == .z) true with
        | some r => some r
        | none => toffAttempt nop p n₁ t (f.lkind == .z) false
      else none
  | _ => none

/-- **R1's fusion order**: the fused leaf starting at this node, and the rest of its spine;
`fuse-toffoli` first, then `fuse-ccz`, `fuse-hcxh`, `fuse-cx-pair`, `fuse-cx` / `fuse-cz`,
`fuse-h`.  `fz` says which fusions are selected. -/
def fusable (fz : FuseKind → Bool) (p : VProg) : Option (VLeaf × VProg) :=
  match (if fz .toffoli then fusableToffoli (fz .pair) p else none) with
  | some r => some r
  | none =>
  match (if fz .ccz then fusableCcz (fz .pair) p else none) with
  | some r => some r
  | none =>
  match (if fz .hcxh then fusableH (fz .pair) p else none) with
  | some r => some r
  | none =>
      match (if fz .pair then fusablePair p else none) with
      | some r => some r
      | none =>
          match fusableCZ fz p with
          | some r => some r
          | none => if fz .h then fusableHad (fz .pair) p else none

/-- The pass on a body, with `fuel` steps. -/
def applyF (fz : FuseKind → Bool) : Nat → VProg → VProg
  | 0, p => p
  | fuel + 1, p =>
      match fusable fz p with
      | some (l, rest) => .seq (.leaf l) (applyF fz fuel rest)
      | none =>
          match p with
          | .seq a b => .seq (applyF fz fuel a) (applyF fz fuel b)
          | .forRange v lo hi b => .forRange v lo hi (applyF fz fuel b)
          | .forDown v hi b => .forDown v hi (applyF fz fuel b)
          | .ite g a b => .ite g (applyF fz fuel a) (applyF fz fuel b)
          | .guard s b => .guard s (applyF fz fuel b)
          | p => p

/-- **The pass** on a body; the identity when no fusion is selected. -/
def fusePass (fz : FuseKind → Bool) (p : VProg) : VProg :=
  if fz .cx || fz .cz || fz .hcxh || fz .h || fz .pair || fz .ccz || fz .toffoli then
    applyF fz (size p) p
  else p

end FormalRV.Compile.Passes.Fuse
