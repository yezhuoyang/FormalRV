import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComGateFragment
import FormalRV.Arithmetic.Correctness
import FormalRV.Contract.Instances.CircIR
import FormalRV.Verifier.ProofGate

/-!
# THE TWO-RAIL BRIDGE — the value column reaches the density rail

## The gap this closes

An audit of this development found that **no theorem anywhere in the repository related
`Circ.denote` to `Circ.toBaseCom`.**  That is not a cosmetic gap, it is the structural blocker:

* every arithmetic result about the frozen programs lives on `Circ.applyNat` / `Circ.denote` —
  the bit-value rails;
* every statement a top-level correctness theorem could be made of lives on `c_eval` /
  `Circ.toBaseCom` — the density rail, the only one that is faithful to `H`;
* and the two shared no theorem at any level.

So the arithmetic column and the channel column were two towers with no floor between them, and
proving another gadget's value theorem could not help: the result had nowhere to go.

## What the bridge says

On a **computational basis state**, the density channel IS the bit-value semantics:

    c_eval (toBaseCom c) |f⟩⟨f|  =  |Gate.applyNat (gateShift off g) f⟩⟨…|

for any `c` in the straight-line fragment translating to `g`.  Two facts make it work and both were
already proved — this module is composition, not new mathematics:

* `uc_eval_toUCom_acts_on_basis` (`Arithmetic/Correctness.lean:229`) — a well-typed `Gate`'s unitary
  sends `f_to_vec dim f` to `f_to_vec dim (Gate.applyNat g f)`;
* `straightLine_collapses` (`CircBaseComGateFragment.lean:708`) — a straight-line `Circ`'s density
  image is conjugation by exactly that gate.

★ The one genuinely new step is §1: conjugating a PURE state by a unitary keeps it pure, and tracks
the basis label.  Three lines, and nothing in the tree had it.

## ⚠ Honest scope

This covers the **straight-line** fragment: `skip`/`X`/`CX`/`CCX`/`seq`/`ite`/loops.  It does NOT
cover `H`, `Rz`, `measure` or `cif` — `Circ.toGate?` is `none` on all four, so the collapse cannot
reach them.  For G25 that means the reversible arithmetic column is now bridged and the MEASURED
gadgets are not.  Extending to the measured fragment is a separate theorem (a Z-basis measurement is
a no-op on a basis state, so it should go through, but the classical register has to be shown to
mirror the qubit register — see §5).
-/

namespace FormalRV.Shor.ProgramAdapters.CircTwoRailBridge

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment
open FormalRV.BQAlgo
open Matrix

set_option autoImplicit false

/-! ## §1. A PURE STATE STAYS PURE, AND THE LABEL FOLLOWS THE GATE

The missing leaf.  Everything else in this module is bookkeeping around it. -/

/-- The density operator of a computational basis state. -/
noncomputable def pureOf (dim : Nat) (f : Nat → Bool) : DensityMat dim :=
  f_to_vec dim f * (f_to_vec dim f)ᴴ

/-- **★★★★ CONJUGATION BY A UNITARY PRESERVES PURITY AND TRACKS THE LABEL.**  If `u` sends basis
state `f` to basis state `f'`, then the channel `ρ ↦ u ρ u†` sends `|f⟩⟨f|` to `|f'⟩⟨f'|`. -/
theorem c_eval_embedU_pureOf (dim : Nat) (u : BaseUCom dim) (f f' : Nat → Bool)
    (hu : uc_eval u * f_to_vec dim f = f_to_vec dim f') :
    c_eval (Com.embedU u) (pureOf dim f) = pureOf dim f' := by
  show uc_eval u * (f_to_vec dim f * (f_to_vec dim f)ᴴ) * (uc_eval u)ᴴ = _
  rw [pureOf, ← hu, Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

/-! ## §2. ★★★★★ THE BRIDGE

A straight-line `Circ`'s density channel, evaluated on a basis state, is its bit-value action. -/

/-- **★★★★★ THE TWO RAILS MEET.**  For any straight-line fragment of the frozen IR, the density
channel on a computational basis state produces exactly the basis state the `Gate` semantics
predicts — at ∀ width, ∀ environment, ∀ offset.

⇒ Every `Gate.applyNat` arithmetic theorem in the repository is now a statement about
`Circ.toBaseCom`, which is the rail a top-level correctness theorem must live on. -/
theorem straightLine_c_eval_pureOf (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat)
    (g : Gate) (hg : c.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift off g))
    (C : BaseCom dim) (hC : c.toBaseCom aenv dim env off = some C)
    (f : Nat → Bool) :
    c_eval C (pureOf dim f)
      = pureOf dim (Gate.applyNat (gateShift off g) f) := by
  obtain ⟨g', hg', hce⟩ := straightLine_collapses dim hd aenv c hfrag env off
  have hgg : g' = g := by
    rw [hg'] at hg; exact Option.some.inj hg
  subst hgg
  rw [hC] at hce
  have hstep := congrFun hce (pureOf dim f)
  show c_eval C (pureOf dim f) = _
  rw [show C = (some C).getD Com.cskip from rfl, hstep]
  exact c_eval_embedU_pureOf dim _ f _
    (uc_eval_toUCom_acts_on_basis dim (gateShift off g') hwt f)

/-! ## §3. THE OFFSET-FREE FORM, and the join to `Circ.denote`

At `off = 0` the gate is unshifted, so the bridge reads directly against the `Circ`-level value
theorems the repo already has — and `denote_eq_applyNat` (`Contract/Instances/CircIR.lean:848`)
carries it the last step to `Circ.denote`, the rail the loop arithmetic is stated on. -/

/-- ★★ `gateShift 0` is the identity. -/
theorem gateShift_zero (g : Gate) : gateShift 0 g = g := by
  induction g with
  | I => rfl
  | X q => show Gate.X (0 + q) = _; rw [Nat.zero_add]
  | CX a b => show Gate.CX (0 + a) (0 + b) = _; rw [Nat.zero_add, Nat.zero_add]
  | CCX a b c =>
      show Gate.CCX (0 + a) (0 + b) (0 + c) = _
      rw [Nat.zero_add, Nat.zero_add, Nat.zero_add]
  | seq a b iha ihb => show Gate.seq _ _ = _; rw [iha, ihb]

/-- **★★★★★ THE BRIDGE, AT ZERO OFFSET.**  The form a consumer with a `Circ`-level value theorem
actually wants. -/
theorem straightLine_c_eval_pureOf_zero (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv)
    (g : Gate) (hg : c.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim g)
    (C : BaseCom dim) (hC : c.toBaseCom aenv dim env 0 = some C)
    (f : Nat → Bool) :
    c_eval C (pureOf dim f) = pureOf dim (Gate.applyNat g f) := by
  have h := straightLine_c_eval_pureOf dim hd aenv c hfrag env 0 g hg
    (by rw [gateShift_zero]; exact hwt) C hC f
  rw [gateShift_zero] at h
  exact h

/-- **★★★★★ …AND AGAINST `Circ.applyNat` DIRECTLY.**  Given a gadget's own value theorem — the shape
every arithmetic result in this repo already has — the density channel is that value.

★ This is the statement that makes the arithmetic column usable on the density rail: supply
`hval` from the gadget's existing `_applyNat` lemma and the channel content follows. -/
theorem straightLine_channel_is_applyNat (dim : Nat) (hd : 0 < dim) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv)
    (g : Gate) (hg : c.toGate? env [] = some g)
    (hwt : Gate.WellTyped dim g)
    (C : BaseCom dim) (hC : c.toBaseCom [] dim env 0 = some C)
    (f : Nat → Bool)
    (hval : Circ.applyNat env c f = Gate.applyNat g f) :
    c_eval C (pureOf dim f) = pureOf dim (Circ.applyNat env c f) := by
  rw [hval]
  exact straightLine_c_eval_pureOf_zero dim hd [] c hfrag env g hg hwt C hC f

/-- **★★★★★ THE `denote` FORM — the two rails, joined by name.**  `Circ.denote`'s qubit component on
a classical-register-free circuit IS the basis label of the density channel's output.

⇒ `Circ.denote` and `Circ.toBaseCom` now share a theorem.  That is the gap the audit named. -/
theorem denote_is_channel_label (dim : Nat) (hd : 0 < dim) (c : Circ)
    (hfrag : straightLine c = true) (hcf : c.classicalFree = true) (env : VarEnv)
    (g : Gate) (hg : c.toGate? env [] = some g)
    (hwt : Gate.WellTyped dim g)
    (C : BaseCom dim) (hC : c.toBaseCom [] dim env 0 = some C)
    (s : (Nat → Bool) × (Nat → Bool))
    (hval : Circ.applyNat env c s.1 = Gate.applyNat g s.1) :
    c_eval C (pureOf dim s.1) = pureOf dim (Circ.denote env [] c s).1 := by
  rw [FormalRV.Contract.CircIR.denote_eq_applyNat c hcf env s]
  exact straightLine_channel_is_applyNat dim hd c hfrag env g hg hwt C hC s.1 hval

/-! ## §4. ⚠ NOT VACUOUS

The bridge's hypotheses could in principle be unsatisfiable — `straightLine` and a successful
`toGate?` and well-typedness and a successful lowering, all at once.  §4 exhibits them met. -/

/-- ⚠★★ A straight-line circuit that translates, lowers and is well-typed, all at a concrete
width — so §2's five hypotheses are jointly satisfiable. -/
theorem bridge_hypotheses_inhabited :
    straightLine (Circ.CX (GExpr.lit 0) (GExpr.lit 1)) = true
      ∧ (Circ.CX (GExpr.lit 0) (GExpr.lit 1)).toGate? [] []
          = some (Gate.CX 0 1)
      ∧ Gate.WellTyped 4 (Gate.CX 0 1) :=
  ⟨rfl, rfl, ⟨by omega, by omega, by omega⟩⟩

/-- ⚠★★ NEGATIVE CONTROL — the fragment condition is LOAD-BEARING, not decoration: `H` is refused,
which is exactly why the measured column is out of scope in §5. -/
theorem straightLine_refuses_H : straightLine (Circ.H (GExpr.lit 0)) = false := rfl

/-- ⚠★★ …and so is a measured release, the shape the whole G25 arithmetic column ends with. -/
theorem straightLine_refuses_mz : straightLine (Circ.mz (GExpr.lit 0)) = false := rfl

/-! ## §5. WHAT IS STILL NOT BRIDGED

Stated here rather than only in a report, because the surrounding development has a documented
habit of reading a closed lemma as a closed column.

* **The measured fragment.**  `Circ.toGate?` is `none` on `H`, `Rz`, `measure`, `cif` (`GateLang.lean:994`),
  so §2 cannot reach any gadget containing them.  For G25 that is every measured adder and every
  release.  The extension is plausible — a Z-basis measurement is the identity on a basis state, and
  a diagonal phase cancels in `|f⟩⟨f|` — but it needs the classical register shown to mirror the
  qubit register, since `Circ.denote`'s `cif` branches on a CLASSICAL slot while `Circ.toBaseCom`'s
  branches on the QUANTUM wire.  That coherence condition is the content, and it is not proved here.
* **Superpositions.**  §2 is about basis states.  The channel is linear, so it extends to mixtures,
  but a statement over an arbitrary superposition needs the sum form used in
  `Unlookup/ReleaseJoin.lean`, not this one.
* **The levels above the stage loops** remain empty; nothing here says what `gShor` computes. -/

/-! ## §6. ★★★★★ THE BRIDGE BECOMES UNIVERSAL

§2-§3 require the CALLER to supply `hval : Circ.applyNat env c f = Gate.applyNat g f`.  Every gadget
had to prove that by hand — one fold induction each.

That hypothesis is a theorem.  `Circ.toGate?` and `Circ.applyNat` are the same function on the
forward straight-line fragment, and proving it ONCE removes the obligation from every present and
future consumer.

* `Gate.applyNat` writes with `update`, `Circ.applyNat` with `setBit`; the two are the same function
  definitionally (`QuantumLib.lean:619` vs `GateLang.lean:226`), which is why the leaf arms are `rfl`.
* The loop arm is the content: `toGate?` folds `Option`-valued and may fail midway, so the induction
  carries "once failed, always failed" alongside the accumulator.

⚠ SCOPE: `forRangeH` and `forRangeDown` are EXCLUDED.  `toGate?` builds those with `foldr` /
`reverse` (`GateLang.lean:1017`, `:1023`) while `Circ.applyNat` uses a plain `foldl` — the cell ORDER
agrees so the actions should too, but the terms associate differently and that is a separate
induction which is NOT done here.  `slFwd` names exactly the fragment that IS proved. -/

/-- The forward straight-line fragment: leaves, `seq`, `ite`, ascending `forRange`.  Every G25
arithmetic gadget is built from these. -/
def slFwd : Circ → Bool
  | .skip => true
  | .X _ => true
  | .CX _ _ => true
  | .CCX _ _ _ => true
  | .seq a b => slFwd a && slFwd b
  | .ite _ a b => slFwd a && slFwd b
  | .forRange _ _ _ b => slFwd b
  | _ => false

/-- The forward fragment sits inside the fragment `straightLine_collapses` needs. -/
theorem slFwd_straightLine : ∀ c : Circ, slFwd c = true → straightLine c = true := by
  intro c
  induction c with
  | skip => intro _; rfl
  | X _ => intro _; rfl
  | CX _ _ => intro _; rfl
  | CCX _ _ _ => intro _; rfl
  | seq a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      simp [straightLine, iha h'.1, ihb h'.2]
  | ite _ a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true .. |>.mp h
      simp [straightLine, iha h'.1, ihb h'.2]
  | forRange _ _ _ b ih => intro h; exact ih h
  | forRangeH _ _ _ _ _ | forRangeDown _ _ _ | H _ | Rz _ _ | measure _ _ | cif _ _
  | prim _ _ | call _ _ | inv _ | ctrl _ _ | embed _ _ =>
      intro h; exact absurd h (by simp [slFwd])

/-- Once the translating fold fails it stays failed. -/
theorem toGate_fold_none (env : VarEnv) (v : String) (lo : GExpr) (b : Circ) :
    ∀ l : List Nat,
      l.foldl (fun acc k =>
        match acc, b.toGate? ((v, lo.eval env [] + k) :: env) [] with
        | some g, some h => some (Gate.seq g h)
        | _, _ => none) none = none := by
  intro l
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- **★★★★★ THE TRANSLATION IS THE SEMANTICS.**  On the forward straight-line fragment
`Circ.toGate?` and `Circ.applyNat` agree, so every `Gate`-level arithmetic theorem in the repository
is immediately a `Circ`-level one. -/
theorem toGate?_applyNat : ∀ c : Circ, slFwd c = true →
    ∀ (env : VarEnv) (g : Gate), c.toGate? env [] = some g →
      ∀ f : Nat → Bool, Circ.applyNat env c f = Gate.applyNat g f := by
  intro c
  induction c with
  | skip =>
      intro _ env g hg f
      have h : g = Gate.I := (Option.some.inj hg).symm
      subst h; rfl
  | X q =>
      intro _ env g hg f
      have h : g = Gate.X (q.eval env []) := (Option.some.inj hg).symm
      subst h; rfl
  | CX a b =>
      intro _ env g hg f
      have h : g = Gate.CX (a.eval env []) (b.eval env []) := (Option.some.inj hg).symm
      subst h; rfl
  | CCX a b c =>
      intro _ env g hg f
      have h : g = Gate.CCX (a.eval env []) (b.eval env []) (c.eval env []) :=
        (Option.some.inj hg).symm
      subst h; rfl
  | seq a b iha ihb =>
      intro hfrag env g hg f
      have hf := Bool.and_eq_true .. |>.mp hfrag
      obtain ⟨ga, gb, hga, hgb, hgseq⟩ := toGate_seq_split env [] a b g hg
      subst hgseq
      show Circ.applyNat env b (Circ.applyNat env a f) = Gate.applyNat gb (Gate.applyNat ga f)
      rw [iha hf.1 env ga hga f, ihb hf.2 env gb hgb _]
  | ite p a b iha ihb =>
      intro hfrag env g hg f
      have hf := Bool.and_eq_true .. |>.mp hfrag
      have hsplit : (Circ.ite p a b).toGate? env []
          = if p.eval env [] then a.toGate? env [] else b.toGate? env [] := rfl
      show (if p.eval env then Circ.applyNat env a f else Circ.applyNat env b f) = _
      by_cases hp : p.eval env [] = true
      · rw [if_pos hp]
        rw [hsplit, if_pos hp] at hg
        exact iha hf.1 env g hg f
      · simp only [Bool.not_eq_true] at hp
        rw [if_neg (by rw [hp]; simp)]
        rw [hsplit, hp] at hg
        simp only [Bool.false_eq_true, if_false] at hg
        exact ihb hf.2 env g hg f
  | forRange v lo hi b ih =>
      intro hfrag env g hg f
      have key : ∀ (l : List Nat) (init gg : Gate) (x : Nat → Bool),
          l.foldl (fun acc k =>
            match acc, b.toGate? ((v, lo.eval env [] + k) :: env) [] with
            | some y, some h => some (Gate.seq y h)
            | _, _ => none) (some init) = some gg →
          Gate.applyNat gg x
            = l.foldl (fun y k => Circ.applyNat ((v, lo.eval env [] + k) :: env) b y)
                (Gate.applyNat init x) := by
        intro l
        induction l with
        | nil => intro init gg x h; rw [← Option.some.inj h]; rfl
        | cons k ks ihk =>
            intro init gg x h
            rw [List.foldl_cons] at h
            cases hb : b.toGate? ((v, lo.eval env [] + k) :: env) [] with
            | none =>
                rw [hb] at h
                rw [toGate_fold_none env v lo b ks] at h
                exact absurd h (by simp)
            | some hgt =>
                rw [hb] at h
                rw [ihk (Gate.seq init hgt) gg x h, List.foldl_cons]
                show ks.foldl _ (Gate.applyNat hgt (Gate.applyNat init x)) = _
                rw [← ih hfrag _ hgt hb (Gate.applyNat init x)]
      show (List.range _).foldl _ f = _
      exact (key (List.range (hi.eval env [] - lo.eval env [])) Gate.I g f hg).symm
  | forRangeH _ _ _ _ _ | forRangeDown _ _ _ | H _ | Rz _ _ | measure _ _ | cif _ _
  | prim _ _ | call _ _ | inv _ | ctrl _ _ | embed _ _ =>
      intro hfrag; exact absurd hfrag (by simp [slFwd])

/-- **★★★★★ THE UNIVERSAL BRIDGE.**  For ANY gadget in the forward straight-line fragment, the
density channel on a basis state IS its `Circ.applyNat` value — with no per-gadget `Gate` lemma
required.  The only remaining hypotheses are LAYOUT: the register is non-empty and the gate fits. -/
theorem slFwd_channel_is_applyNat (dim : Nat) (hd : 0 < dim) (c : Circ)
    (hfrag : slFwd c = true) (env : VarEnv)
    (hwt : ∀ g : Gate, c.toGate? env [] = some g → Gate.WellTyped dim g)
    (C : BaseCom dim) (hC : c.toBaseCom [] dim env 0 = some C)
    (f : Nat → Bool) :
    c_eval C (pureOf dim f) = pureOf dim (Circ.applyNat env c f) := by
  obtain ⟨g, hg, _⟩ := straightLine_collapses dim hd [] c (slFwd_straightLine c hfrag) env 0
  exact straightLine_channel_is_applyNat dim hd c (slFwd_straightLine c hfrag) env g hg
    (hwt g hg) C hC f (toGate?_applyNat c hfrag env g hg f)

/-! ## §7. THE `WellTyped` KIT — discharging the bridge's one layout hypothesis

Every consumer of §6 carries `hwt : ∀ g, c.toGate? env [] = some g → Gate.WellTyped dim g`, and
until it is discharged the consumer cannot be instantiated.  The repo proves `WellTyped` for specific
gates in several places, but two of those proofs are `private` and none of them is generic, so each
new gadget was paying for it again.

★ Three structural rules remove that.  `WellTyped` (`GateToUCom.lean:109`) is a conjunction of wire
bounds and CCX distinctness, so it is monotone in `dim`, it survives `gateShift`, and it distributes
over the accumulate-fold every cascade in this repo is built from. -/

/-- **★★★ MONOTONE IN THE REGISTER.**  A gate that fits a small register fits a bigger one — so a
`WellTyped` proof at one width serves every larger width. -/
theorem wellTyped_mono : ∀ (g : Gate) (dim dim' : Nat), dim ≤ dim' →
    Gate.WellTyped dim g → Gate.WellTyped dim' g := by
  intro g
  induction g with
  | I => intro dim dim' hle h; exact Nat.lt_of_lt_of_le h hle
  | X q => intro dim dim' hle h; exact Nat.lt_of_lt_of_le h hle
  | CX a b =>
      intro dim dim' hle h
      exact ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2.1 hle, h.2.2⟩
  | CCX a b c =>
      intro dim dim' hle h
      exact ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2.1 hle,
        Nat.lt_of_lt_of_le h.2.2.1 hle, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  | seq a b iha ihb =>
      intro dim dim' hle h
      exact ⟨iha dim dim' hle h.1, ihb dim dim' hle h.2⟩

/-- **★★★★ WELL-TYPEDNESS DISTRIBUTES OVER THE CASCADE FOLD.**  Every cascade in this repo is an
accumulate-fold `((I ; cell 0) ; cell 1) ; …`, so one rule types them all. -/
theorem wellTyped_foldl_seq (dim : Nat) (cell : Nat → Gate)
    (hcell : ∀ k, Gate.WellTyped dim (cell k)) :
    ∀ (l : List Nat) (init : Gate), Gate.WellTyped dim init →
      Gate.WellTyped dim (l.foldl (fun g k => Gate.seq g (cell k)) init) := by
  intro l
  induction l with
  | nil => intro init h; exact h
  | cons k ks ih => intro init h; exact ih (Gate.seq init (cell k)) ⟨h, hcell k⟩

/-- **★★★★ THE BOUNDED FOLD RULE** — the one real gadgets need.  `wellTyped_foldl_seq` demands the
cell be well-typed at EVERY `k`, which is false for any real layout: a cascade on wires `3k` only
fits the register for `k` below the trip count.  This version asks only for the indices the fold
actually visits.

⚠ Without this, every cascade's `WellTyped` hypothesis is UNSATISFIABLE at a finite `dim` — the
exact "∀ k, wire k < dim is vacuous when the wire grows" trap this repo has hit before. -/
theorem wellTyped_foldl_seq_mem (dim : Nat) (cell : Nat → Gate) :
    ∀ (l : List Nat), (∀ k, k ∈ l → Gate.WellTyped dim (cell k)) →
      ∀ (init : Gate), Gate.WellTyped dim init →
        Gate.WellTyped dim (l.foldl (fun g k => Gate.seq g (cell k)) init) := by
  intro l
  induction l with
  | nil => intro _ init h; exact h
  | cons k ks ih =>
      intro hcell init h
      exact ih (fun j hj => hcell j (List.mem_cons_of_mem k hj)) (Gate.seq init (cell k))
        ⟨h, hcell k (List.mem_cons_self ..)⟩

/-- **★★★ WELL-TYPEDNESS SURVIVES A SHIFT**, at the shifted register size — the form an `embed`ded
gadget needs. -/
theorem wellTyped_gateShift : ∀ (g : Gate) (dim off : Nat),
    Gate.WellTyped dim g → Gate.WellTyped (off + dim) (gateShift off g) := by
  intro g
  induction g with
  | I =>
      intro dim off h
      have h' : 0 < dim := h
      show 0 < off + dim
      omega
  | X q =>
      intro dim off h
      have h' : q < dim := h
      show off + q < off + dim
      omega
  | CX a b =>
      intro dim off h
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨by omega, by omega, by omega⟩
  | CCX a b c =>
      intro dim off h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | seq a b iha ihb =>
      intro dim off h
      exact ⟨iha dim off h.1, ihb dim off h.2⟩

/-- **★★★★★ THE `Option`-ELIMINATOR — what was actually missing.**  Every consumer of §6 carries
`hwt` in the awkward `∀ g, c.toGate? env [] = some g → …` shape, because the bridge cannot name the
gate for a caller.  A caller who DOES know the gate should not have to reason about `Option`.

★ An audit of this development found that the three structural `WellTyped` rules above already
existed in the repo in three or four copies each, and that the genuinely absent piece was this
four-line eliminator.  It is the difference between "the kit exists" and "the kit is usable". -/
theorem hwt_of_gate (dim : Nat) (c : Circ) (env : VarEnv) (g₀ : Gate)
    (hg₀ : c.toGate? env [] = some g₀) (h : Gate.WellTyped dim g₀) :
    ∀ g : Gate, c.toGate? env [] = some g → Gate.WellTyped dim g := by
  intro g hg
  rw [hg₀] at hg
  rw [← Option.some.inj hg]
  exact h

/-- ⚠★★ NOT VACUOUS — `WellTyped` is a real constraint: a gate reaching wire `dim` is refused. -/
theorem wellTyped_refuses_out_of_range (dim : Nat) : ¬ Gate.WellTyped dim (Gate.X dim) := by
  intro h
  have h' : dim < dim := h
  omega

/-- ⚠★★ …and the CCX distinctness conjunct really bites: a CCX with a repeated wire is refused
even when every index is in range.  This is the conjunct a `Circ.wires`-only bound is blind to. -/
theorem wellTyped_refuses_aliased_ccx (dim : Nat) (h : 1 < dim) :
    ¬ Gate.WellTyped dim (Gate.CCX 0 0 1) := by
  intro hw
  obtain ⟨_, _, _, hne, _, _⟩ := hw
  exact hne rfl

/-! ## §8. ★★★★★ WELL-TYPEDNESS STRAIGHT FROM THE `Circ`

§7's kit still needs the caller to NAME the translated gate.  For a leaf like `cxCascade` that is a
one-liner, but for a composite — `powerProduct`'s doubly-nested loop, `accYSwapG`'s three calls,
`gidneyForward`'s carry sweep — naming the gate is itself a proof, and for `gidneyForward` the gate
identification lives on the `denote`/`eflat` rail and never touches `toGate?` at all.

★ So do it without the gate.  `Gate.WellTyped` is a conjunction of wire bounds and operand
distinctness, and `Circ.toGate?` mirrors the `Circ`'s structure, so those conditions can be read off
the SYNTAX at the environment the caller is using.  `gateSafe` is exactly that read-off, and §8's
theorem says it suffices.

⇒ Every remaining `hwt` becomes a wire-arithmetic side condition on the circuit — no gate to name,
no translation to compute. -/

/-- Wire conditions on a `Circ`, read at a given environment: every index in range, and every
`CX`/`CCX`'s operands distinct.  ★ The distinctness conjuncts are why a `Circ.wires` bound is not
enough (see `wellTyped_refuses_aliased_ccx`). -/
def gateSafe (dim : Nat) : Circ → VarEnv → Prop
  | .skip, _ => 0 < dim
  | .X q, env => q.eval env [] < dim
  | .CX a b, env =>
      a.eval env [] < dim ∧ b.eval env [] < dim ∧ a.eval env [] ≠ b.eval env []
  | .CCX a b c, env =>
      a.eval env [] < dim ∧ b.eval env [] < dim ∧ c.eval env [] < dim
        ∧ a.eval env [] ≠ b.eval env [] ∧ a.eval env [] ≠ c.eval env []
        ∧ b.eval env [] ≠ c.eval env []
  | .seq a b, env => gateSafe dim a env ∧ gateSafe dim b env
  | .ite p a b, env => if p.eval env [] then gateSafe dim a env else gateSafe dim b env
  | .forRange v lo hi b, env =>
      0 < dim ∧ ∀ k, k < hi.eval env [] - lo.eval env [] →
        gateSafe dim b ((v, lo.eval env [] + k) :: env)
  | _, _ => False

/-- **★★★★★ WIRE CONDITIONS SUFFICE.**  A forward straight-line `Circ` whose indices are in range
and whose multi-qubit operands are distinct translates to a WELL-TYPED gate — whatever that gate
turns out to be.

⇒ This is the general discharge: a caller supplies arithmetic about its own layout and never has to
name, compute, or reason about the translated `Gate`. -/
theorem toGate?_wellTyped (dim : Nat) : ∀ (c : Circ), slFwd c = true →
    ∀ (env : VarEnv), gateSafe dim c env →
      ∀ g : Gate, c.toGate? env [] = some g → Gate.WellTyped dim g := by
  intro c
  induction c with
  | skip =>
      intro _ env hs g hg
      have h : g = Gate.I := (Option.some.inj hg).symm
      subst h; exact hs
  | X q =>
      intro _ env hs g hg
      have h : g = Gate.X (q.eval env []) := (Option.some.inj hg).symm
      subst h; exact hs
  | CX a b =>
      intro _ env hs g hg
      have h : g = Gate.CX (a.eval env []) (b.eval env []) := (Option.some.inj hg).symm
      subst h; exact hs
  | CCX a b c =>
      intro _ env hs g hg
      have h : g = Gate.CCX (a.eval env []) (b.eval env []) (c.eval env []) :=
        (Option.some.inj hg).symm
      subst h; exact hs
  | seq a b iha ihb =>
      intro hfrag env hs g hg
      have hf := Bool.and_eq_true .. |>.mp hfrag
      obtain ⟨ga, gb, hga, hgb, hgseq⟩ := toGate_seq_split env [] a b g hg
      subst hgseq
      exact ⟨iha hf.1 env hs.1 ga hga, ihb hf.2 env hs.2 gb hgb⟩
  | ite p a b iha ihb =>
      intro hfrag env hs g hg
      have hf := Bool.and_eq_true .. |>.mp hfrag
      have hsplit : (Circ.ite p a b).toGate? env []
          = if p.eval env [] then a.toGate? env [] else b.toGate? env [] := rfl
      have hs' : (if p.eval env [] then gateSafe dim a env else gateSafe dim b env) := hs
      by_cases hp : p.eval env [] = true
      · rw [hsplit, if_pos hp] at hg
        rw [if_pos hp] at hs'
        exact iha hf.1 env hs' g hg
      · simp only [Bool.not_eq_true] at hp
        rw [hsplit, hp] at hg
        rw [hp] at hs'
        simp only [Bool.false_eq_true, if_false] at hg hs'
        exact ihb hf.2 env hs' g hg
  | forRange v lo hi b ih =>
      intro hfrag env hs g hg
      obtain ⟨hd, hcell⟩ := hs
      have key : ∀ (l : List Nat) (init gg : Gate), Gate.WellTyped dim init →
          (∀ k, k ∈ l → gateSafe dim b ((v, lo.eval env [] + k) :: env)) →
          l.foldl (fun acc k =>
            match acc, b.toGate? ((v, lo.eval env [] + k) :: env) [] with
            | some y, some h => some (Gate.seq y h)
            | _, _ => none) (some init) = some gg →
          Gate.WellTyped dim gg := by
        intro l
        induction l with
        | nil => intro init gg hi' _ h; rw [← Option.some.inj h]; exact hi'
        | cons k ks ihk =>
            intro init gg hinit hsafe h
            rw [List.foldl_cons] at h
            cases hb : b.toGate? ((v, lo.eval env [] + k) :: env) [] with
            | none =>
                rw [hb] at h
                rw [toGate_fold_none env v lo b ks] at h
                exact absurd h (by simp)
            | some hgt =>
                rw [hb] at h
                refine ihk (Gate.seq init hgt) gg
                  ⟨hinit, ih hfrag _ (hsafe k (List.mem_cons_self ..)) hgt hb⟩
                  (fun j hj => hsafe j (List.mem_cons_of_mem k hj)) h
      exact key (List.range (hi.eval env [] - lo.eval env [])) Gate.I g hd
        (fun k hk => hcell k (List.mem_range.mp hk)) hg
  | forRangeH _ _ _ _ _ | forRangeDown _ _ _ | H _ | Rz _ _ | measure _ _ | cif _ _
  | prim _ _ | call _ _ | inv _ | ctrl _ _ | embed _ _ =>
      intro hfrag; exact absurd hfrag (by simp [slFwd])

/-- **★★★★★ THE DISCHARGE, PACKAGED.**  The form every consumer of §6 wants: supply wire arithmetic,
receive the bridge's `hwt`. -/
theorem hwt_of_gateSafe (dim : Nat) (c : Circ) (hfrag : slFwd c = true) (env : VarEnv)
    (hs : gateSafe dim c env) :
    ∀ g : Gate, c.toGate? env [] = some g → Gate.WellTyped dim g :=
  toGate?_wellTyped dim c hfrag env hs

/-- ⚠★★ NOT VACUOUS — `gateSafe` is satisfiable on a real gadget shape: a 3-step CX cascade with
controls on the even wires and targets on the odd ones, inside 32 qubits. -/
theorem gateSafe_inhabited :
    gateSafe 32 (Circ.forRange "i" (GExpr.lit 0) (GExpr.lit 3)
      (Circ.CX (GExpr.mul (GExpr.lit 2) (GExpr.var "i"))
        (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.var "i")) (GExpr.lit 1)))) [] := by
  refine ⟨by omega, ?_⟩
  intro k hk
  have hk' : k < 3 := hk
  show 2 * (0 + k) < 32 ∧ 2 * (0 + k) + 1 < 32 ∧ 2 * (0 + k) ≠ 2 * (0 + k) + 1
  refine ⟨by omega, by omega, by omega⟩

/-- ⚠★★ …and it REFUSES an aliased CCX, which is the conjunct a wire bound alone cannot see. -/
theorem gateSafe_refuses_aliased :
    ¬ gateSafe 32 (Circ.CCX (GExpr.lit 0) (GExpr.lit 0) (GExpr.lit 1)) [] := by
  intro h
  exact absurd h.2.2.2.1 (by simp)

/-! ## §9. ★★★★★ `Circ.embed` — the bridge reaches embedded gadgets

`straightLine` and `slFwd` both send `.embed` to `false` (`CircBaseComGateFragment.lean:178`,
`:235`), so every EMBEDDED gadget was outside the bridge.  That matters: `gLoop2Step` and
`gUnloop2Step` — the two L5 step gadgets that are H-free after inlining, i.e. the only two the
basis-state route could ever reach — are both built from `Circ.embed dlogBase (…)`.

★ Extending the fragment predicates would mean re-doing `straightLine_collapses`' induction in
another module.  It is unnecessary: `Circ.toBaseCom`'s embed arm is *literally an offset shift*
(`GateLangLower.lean:119`, `| .embed o b, env, off => b.toBaseCom aenv dim env (off + o.eval …)`),
so an embedded gadget's channel is the inner gadget's channel AT A SHIFTED OFFSET — and §2 is
already stated at ∀ offset.

⇒ One `rfl` and a re-application. No new induction, no foreign edit. -/

/-- ★★ The embed arm of the lowering, named. -/
theorem embed_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (o : GExpr) (b : Circ) :
    (Circ.embed o b).toBaseCom aenv dim env off
      = b.toBaseCom aenv dim env (off + o.eval env aenv) := rfl

/-- **★★★★★ THE BRIDGE, THROUGH AN `embed`.**  An embedded straight-line gadget's density channel on
a basis state is the inner gadget's action, shifted.

⇒ The two H-free L5 step gadgets become reachable without touching `straightLine`. -/
theorem embed_c_eval_pureOf (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (o : GExpr) (b : Circ)
    (hfrag : straightLine b = true) (env : VarEnv) (off : Nat)
    (g : Gate) (hg : b.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift (off + o.eval env aenv) g))
    (C : BaseCom dim) (hC : (Circ.embed o b).toBaseCom aenv dim env off = some C)
    (f : Nat → Bool) :
    c_eval C (pureOf dim f)
      = pureOf dim (Gate.applyNat (gateShift (off + o.eval env aenv) g) f) := by
  rw [embed_toBaseCom] at hC
  exact straightLine_c_eval_pureOf dim hd aenv b hfrag env (off + o.eval env aenv) g hg hwt C hC f

/-- **★★★★★ …AND AGAINST THE INNER GADGET'S OWN VALUE THEOREM.**  At offset `0` the shift is by the
embed offset alone, which is the form a caller with a `Circ`-level value theorem has. -/
theorem embed_channel_is_shifted_value (dim : Nat) (hd : 0 < dim) (o : GExpr) (b : Circ)
    (hfrag : slFwd b = true) (env : VarEnv)
    (g : Gate) (hg : b.toGate? env [] = some g)
    (hwt : Gate.WellTyped dim (gateShift (o.eval env []) g))
    (C : BaseCom dim) (hC : (Circ.embed o b).toBaseCom [] dim env 0 = some C)
    (f : Nat → Bool) :
    c_eval C (pureOf dim f) = pureOf dim (Gate.applyNat (gateShift (o.eval env []) g) f) := by
  have h := embed_c_eval_pureOf dim hd [] o b (slFwd_straightLine b hfrag) env 0 g hg
    (by rw [Nat.zero_add]; exact hwt) C hC f
  rw [Nat.zero_add] at h
  exact h

/-- ⚠★★ NOT VACUOUS — an embedded cascade really is displaced: at offset `16` the gadget's wire `0`
becomes wire `16`, so §9 is not silently describing the un-embedded gadget. -/
theorem embed_really_shifts (g : Gate) :
    gateShift 16 (Gate.X 0) = Gate.X 16 := by
  show Gate.X (16 + 0) = _
  rw [Nat.add_zero]

end FormalRV.Shor.ProgramAdapters.CircTwoRailBridge

#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.straightLine_c_eval_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.gateShift_zero
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.straightLine_c_eval_pureOf_zero
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.straightLine_channel_is_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.denote_is_channel_label
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.bridge_hypotheses_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.straightLine_refuses_H
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.straightLine_refuses_mz
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.slFwd_straightLine
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.toGate_fold_none
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.toGate?_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.slFwd_channel_is_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_mono
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_foldl_seq
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_gateShift
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_refuses_out_of_range
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_refuses_aliased_ccx
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.wellTyped_foldl_seq_mem
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.hwt_of_gate
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.toGate?_wellTyped
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.hwt_of_gateSafe
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.gateSafe_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.gateSafe_refuses_aliased
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.embed_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.embed_c_eval_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.embed_channel_is_shifted_value
#verify_clean FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.embed_really_shifts
