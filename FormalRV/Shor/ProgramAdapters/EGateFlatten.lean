/-
  FormalRV.Shor.ProgramAdapters.EGateFlatten
  ──────────────────────────────────────────
  SHARED INFRASTRUCTURE: the total ATOM FLATTENER for `Gate` / `EGate`, and its soundness.

  ## Which obligation this discharges

  NONE.  This is a third IR bridge beside `CircGateBridge` and `CircEGateBridge`: a way to turn a
  LIST equality (decidable in linear time) into an equality of ACTIONS at every state, quotienting
  away the two action-neutral differences that block a `rfl`/`decide` transport —

  * `.seq` ASSOCIATION      (`eflat (.seq a b) = eflat a ++ eflat b`), and
  * `Gate.I` PADDING        (`gflat .I = []`).

  It carries no GE2021 content, no configuration, and no obligation vocabulary, which is why it
  lives beside the other bridges rather than inside a certificate.

  ## What this module DELIBERATELY does not import

  * `FormalRV.Contract.*` — the flattener is an IR fact, not an obligation.
  * `FormalRV.Shor.Program.GateLang` / `CircEGateBridge` / `CircEGateRail` — nothing here mentions
    `Circ`; a `Circ` consumer composes this with `toEGate` itself.
  * `MeasUncomputeAt` — no QROM, no `pos` map, no depth induction.

  Its entire mathematical import is `FormalRV.Shor.MeasUncompute` (for `EGate`).

  Every declaration below moved VERBATIM out of `GE2021QROMForall` §4.
-/
import FormalRV.Shor.MeasUncompute
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.EGateFlatten

open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo

set_option autoImplicit false

/-- Flatten a `Gate` to its list of non-identity atoms. -/
def gflat : Gate → List Gate
  | .I => []
  | .seq a b => gflat a ++ gflat b
  | .X q => [.X q]
  | .CX a b => [.CX a b]
  | .CCX a b c => [.CCX a b c]

/-- Flatten an `EGate` to its list of atoms: reversible gates on the left, measured wires on the
right. -/
def eflat : EGate → List (Gate ⊕ Nat)
  | .base g => (gflat g).map Sum.inl
  | .mz q => [Sum.inr q]
  | .seq a b => eflat a ++ eflat b

/-! ## Cost is an invariant of the flattening

`LowersToReader` is an `eflat` equality, and `eflat` erases `seq` association.  Every additive cost
model is blind to association too, so a cost proved for one side of an `eflat` equality holds for
the other.  Stated once, generically, rather than re-derived per gadget. -/

/-- Per-atom T-count: a measured wire is free. -/
def atomTcount : (Gate ⊕ Nat) → Nat
  | Sum.inl g => Gate.tcount g
  | Sum.inr _ => 0

/-- `gflat` preserves the T-count — it only re-associates and drops identities. -/
theorem gflat_tcount (g : Gate) : ((gflat g).map Gate.tcount).sum = Gate.tcount g := by
  induction g with
  | I => rfl
  | seq a b ih1 ih2 =>
      show ((gflat a ++ gflat b).map Gate.tcount).sum = Gate.tcount a + Gate.tcount b
      rw [List.map_append, List.sum_append, ih1, ih2]
  | X q => rfl
  | CX a b => rfl
  | CCX a b c => rfl

/-- **The T-count IS a function of the atom list.** -/
theorem eflat_tcount (e : EGate) : ((eflat e).map atomTcount).sum = EGate.tcount e := by
  induction e with
  | base g =>
      show ((((gflat g).map Sum.inl)).map atomTcount).sum = Gate.tcount g
      rw [List.map_map]
      exact gflat_tcount g
  | mz q => rfl
  | seq a b ih1 ih2 =>
      show ((eflat a ++ eflat b).map atomTcount).sum = EGate.tcount a + EGate.tcount b
      rw [List.map_append, List.sum_append, ih1, ih2]

/-- **★ Same atoms ⇒ same T-count.**  The cost half of `LowersToReader`: any `eflat` equality —
which is exactly what `LowersToReader` asserts — transports a T-count across it with no re-proof.

The TOFFOLI analogue already exists as `CircEGateRail.toffoli_eq_of_eflat_eq`, proved through
`numCCX`.  This is the `tcount` companion, which had no equivalent — `tcount` counts rotations too,
so it does not factor through `numCCX`. -/
theorem tcount_eq_of_eflat_eq {a b : EGate} (h : eflat a = eflat b) :
    EGate.tcount a = EGate.tcount b := by
  rw [← eflat_tcount a, ← eflat_tcount b, h]

-- ⚠ NO Toffoli bridge here: `CircEGateRail.toffoli_eq_of_eflat_eq` (`CircEGateRail.lean:432`)
-- already proves it, via `numCCX` rather than via `tcount`.  Use that one.

/-- The action of a single atom. -/
def applyAtom : (Gate ⊕ Nat) → (Nat → Bool) → (Nat → Bool)
  | Sum.inl g, f => Gate.applyNat g f
  | Sum.inr q, f => Function.update f q false

/-- The action of an atom list, left to right. -/
def eapply (l : List (Gate ⊕ Nat)) (f : Nat → Bool) : Nat → Bool :=
  l.foldl (fun acc a => applyAtom a acc) f

theorem eapply_append (l₁ l₂ : List (Gate ⊕ Nat)) (f : Nat → Bool) :
    eapply (l₁ ++ l₂) f = eapply l₂ (eapply l₁ f) := by
  simp [eapply, List.foldl_append]

theorem applyNat_eq_eapply_gflat (g : Gate) (f : Nat → Bool) :
    Gate.applyNat g f = eapply ((gflat g).map Sum.inl) f := by
  induction g generalizing f with
  | I => rfl
  | X q => rfl
  | CX a b => rfl
  | CCX a b c => rfl
  | seq a b iha ihb =>
      show Gate.applyNat b (Gate.applyNat a f) = _
      rw [show gflat (Gate.seq a b) = gflat a ++ gflat b from rfl, List.map_append,
          eapply_append, ← iha, ← ihb]

/-- **Flattener soundness.**  The atom list has the same action as the term it came from — so a
LIST equality is an ACTION equality, at every state. -/
theorem applyNat_eq_eapply_eflat (g : EGate) (f : Nat → Bool) :
    EGate.applyNat g f = eapply (eflat g) f := by
  induction g generalizing f with
  | base g => exact applyNat_eq_eapply_gflat g f
  | mz q => rfl
  | seq a b iha ihb =>
      show EGate.applyNat b (EGate.applyNat a f) = _
      rw [show eflat (EGate.seq a b) = eflat a ++ eflat b from rfl, eapply_append, ← iha, ← ihb]

/-- **★ The transport principle.**  Equal atom lists ⟹ equal actions at EVERY state.  This is the
lemma that makes the shipped program's identification a kernel `decide` on 43 list elements instead
of an impossible `decide` on an exponential closure chain. -/
theorem applyNat_eq_of_eflat_eq {g h : EGate} (hf : eflat g = eflat h) (f : Nat → Bool) :
    EGate.applyNat g f = EGate.applyNat h f := by
  rw [applyNat_eq_eapply_eflat g f, applyNat_eq_eapply_eflat h f, hf]

/-- **`eflat` is NOT injective, and that is the point.**  Two DIFFERENT `EGate` terms — the two
`.seq` associations, and an `I`-padded leaf — flatten to the same list.  Without this the shipped
program could not be identified with `unaryQROMAt` at all (the terms genuinely differ). -/
theorem eflat_quotients_association_and_padding :
    eflat (EGate.seq (EGate.seq (EGate.base (Gate.CX 0 1)) (EGate.base Gate.I))
             (EGate.base (Gate.CX 2 3)))
      = eflat (EGate.seq (EGate.base (Gate.CX 0 1))
                 (EGate.base (Gate.seq Gate.I (Gate.CX 2 3)))) := by decide

/-! ## ★ Loop infrastructure for FORALL-PARAMETER flattening arguments

Two general facts, added because every `∀`-parameter lowering proof over a `forRange` needs them
and both were absent.  `Circ.toGate` / `toEGate` / `toBaseCom` all emit a loop as a LEFT FOLD of
their sequencing constructor, so a flattening argument about a loop is a flattening argument about
a fold — and the descending-index reindex (`W-1-j`, which the frozen program uses wherever the
repo's own recursion is tail-first) is exactly `List.reverse`. -/

/-- **`eflat` distributes over an accumulate fold.**  The flattened form of a loop is the
concatenation of its bodies' flattened forms, in order — which is the statement that makes
association irrelevant, and hence the reason `eflat` is the right equality to weld through. -/
theorem eflat_foldl_seq (g : Nat → EGate) :
    ∀ (ks : List Nat) (g0 : EGate),
      eflat (ks.foldl (fun acc k => EGate.seq acc (g k)) g0)
        = eflat g0 ++ ks.flatMap (fun k => eflat (g k)) := by
  intro ks
  induction ks with
  | nil => intro g0; simp
  | cons k ks ih =>
      intro g0
      rw [List.foldl_cons, ih (EGate.seq g0 (g k))]
      show (eflat g0 ++ eflat (g k)) ++ _ = _
      rw [List.flatMap_cons, List.append_assoc]

/-- **The descending reindex IS `List.reverse`.**  `(range W).map (W-1-·) = (range W).reverse`.

The frozen program hand-encodes descent as `W-1-j` over an ascending `forRange` in several places
(`unaryQROMSeg`'s leaf, `relocUmaChainRev`), while the repo's own chains recurse tail-first.  This
is the bridge, and it is what lets a `filterMap`-generated ascending list be matched against the
program's descending emission order. -/
theorem range_map_desc (W : Nat) :
    (List.range W).map (fun j => W - 1 - j) = (List.range W).reverse := by
  induction W with
  | zero => rfl
  | succ m ih =>
      conv_lhs => rw [List.range_succ_eq_map]
      conv_rhs => rw [List.range_succ]
      rw [List.reverse_append]
      simp only [List.map_cons, List.map_map, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append]
      refine List.cons_eq_cons.mpr ⟨by omega, ?_⟩
      rw [← ih]
      apply List.map_congr_left
      intro x hx
      have hxm : x < m := List.mem_range.mp hx
      simp only [Function.comp_apply]
      omega


end FormalRV.Shor.ProgramAdapters.EGateFlatten

#verify_clean FormalRV.Shor.ProgramAdapters.EGateFlatten.eapply_append
#verify_clean FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_eapply_gflat
#verify_clean FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_eapply_eflat
#verify_clean FormalRV.Shor.ProgramAdapters.EGateFlatten.applyNat_eq_of_eflat_eq
#verify_clean FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat_quotients_association_and_padding
#verify_clean FormalRV.Shor.ProgramAdapters.EGateFlatten.eflat_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.EGateFlatten.range_map_desc
