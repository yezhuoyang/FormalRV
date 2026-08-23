import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.Core.GateDecompositions
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Verifier.ProofGate

/-!
# THE MEASURED-FRAGMENT BRIDGE — measurement on a basis state

`CircTwoRailBridge` bridged the reversible column: on a computational basis state a straight-line
gadget's density channel is its bit-value action.  It stops at `Circ.toGate?`, which is `none` on
`measure` and `cif` — so every MEASURED gadget (the adder's reverse sweep, every release) stayed on
the far side.

This module crosses that line, using the one fact that makes measurement tractable here:

> **A Z-basis measurement does nothing to a computational basis state.**

`|f⟩⟨f|` is already an eigenstate of the measured observable, so one projector acts as the identity
and the other annihilates.  The two-branch channel therefore collapses to a DETERMINISTIC branch
selected by `f n` — no probabilities, no mixing, no loss of purity.

That is why the measured column can be bridged at all, and why the bridge is about basis states
rather than superpositions: on a superposition the same measurement genuinely mixes.

## What is proved

* §1 `proj_pureOf` — a projector either fixes `|f⟩⟨f|` or kills it, according to `f n`.
* §2 `c_eval_meas_pureOf` — hence `Com.meas` is an `if`, not a sum.
* §3 `measure_pureOf` — a bare measurement is the IDENTITY channel on a basis state.
* §3b `writeCell_pureOf` / `resetCell_pureOf` — the ONE cell the whole measured column is made of.
* §4 `mz_channel_pureOf` — ★ the frozen program's release primitive `Circ.mz q` RESETS wire `q`
  to `false`, on the density rail, whatever `f q` was.

⚠ §4 is the object every G25 release is built from (`mxDescending`, `gidneyModAddBack`'s flag
release, the measured adder's carry release), so this is the primitive the measured column needs.
Composing it into whole gadgets is a further step, not done here.

## ⚠⚠ RESTATED 2026-08-17 — THE LOWERING OF `measure` AND `cif` CHANGED, AND SO DID THREE CLAIMS

`Circ.toBaseCom`'s two measured arms used to read

    | .measure q _, env, off => some (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
    | .cif c b,     env, off => … Com.meas (off + c.eval env aenv) b' Com.cskip

— the record index of `measure` was PATTERN-MATCHED AWAY, and a `cif` recovered the outcome by
RE-MEASURING the source qubit at `off + c`.  They now read

    | .measure q c, env, off =>
        some (Com.meas (off + q.eval env aenv) (Com.embedU (BaseUCom.X (c.eval env aenv))) Com.cskip)
    | .cif c b,     env, off => … Com.meas (c.eval env aenv) b' Com.cskip

so the record index is HONOURED (measure the qubit, flip the record wire on outcome 1) and is NOT
shifted by `off`, matching `Circ.runAt`'s `rd s.c (c.eval env aenv)` against `rd s.q (off + …)`.

Three consequences, all recorded in place below rather than papered over:

1. **`Circ.mz q = measure q q ⨾ cif q (X q)` has a NEW LOWERED SHAPE but the SAME MEANING.**  The
   FIRST arm is now already a measure-and-reset (`Com.meas j (X j) cskip`, at `off = 0` where
   `j = q`), and the trailing `cif` reads a wire the reset drove to `0` and therefore SKIPS.  §3b/§4
   below prove exactly that.  Nothing about the channel moved; the syntactic route did.
2. **`mz`'s clearing claim is FALSE at `off ≠ 0`, and that is a real change, not a proof failure.**
   At a nonzero offset `mz q` measures QUBIT `off + q` but writes RECORD SLOT `q` — two different
   wires — and then resets the qubit from that slot.  The channel is still exactly computable
   (`mz_channel_general`), but it is *not* "clear wire `off + q`": it also writes the slot, and
   `mz_general_label_differs` proves the two output labels are genuinely different Bool vectors.
   So §4 and everything downstream of it is stated at `off = 0`, which is where every measurement in
   the tree actually sits (`GateLangLower.lean`: "zero measurements sit under an `embed` anywhere in
   the five programs or their gadget closure").
3. **The ∀-offset release is recovered by `Circ.mzInto q rec`**, the constructor built for a REAL
   record: `mzInto_channel_pureOf` holds at every offset, and additionally says where the outcome
   went.  That is a net gain over the aliased form, which could not express it at all.
-/

namespace FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open Matrix

set_option autoImplicit false

/-! ## §1. A PROJECTOR EITHER FIXES A BASIS STATE OR KILLS IT -/

/-- **★★★★ THE MEASUREMENT LEAF.**  On `|f⟩⟨f|`, the projector onto outcome `b` is the identity when
`f n = b` and zero otherwise — there is no partial collapse, because a basis state is already an
eigenstate. -/
theorem proj_pureOf (dim n : Nat) (hn : n < dim) (b : Bool) (f : Nat → Bool) :
    proj n dim b * pureOf dim f * (proj n dim b)ᴴ
      = if f n = b then pureOf dim f else 0 := by
  have hsplit : proj n dim b * pureOf dim f * (proj n dim b)ᴴ
      = (proj n dim b * f_to_vec dim f) * (proj n dim b * f_to_vec dim f)ᴴ := by
    rw [Matrix.conjTranspose_mul, pureOf]
    simp [Matrix.mul_assoc]
  rw [hsplit]
  by_cases h : f n = b
  · rw [if_pos h, f_to_vec_proj_eq dim n hn b f h, pureOf]
  · rw [if_neg h, f_to_vec_proj_neq dim n hn b f h]
    simp

/-! ## §2. MEASUREMENT IS AN `if`, NOT A SUM -/

/-- **★★★★★ ON A BASIS STATE, `Com.meas` BRANCHES DETERMINISTICALLY.**  The outcome is `f n`, and the
other branch contributes nothing. -/
theorem c_eval_meas_pureOf (dim n : Nat) (hn : n < dim) (A B : BaseCom dim) (f : Nat → Bool) :
    c_eval (Com.meas n A B) (pureOf dim f)
      = if f n then c_eval A (pureOf dim f) else c_eval B (pureOf dim f) := by
  rw [c_eval_meas, proj_pureOf dim n hn true f, proj_pureOf dim n hn false f]
  by_cases h : f n = true
  · rw [if_pos h, if_pos h, if_neg (by simp [h]), c_eval_zero, add_zero]
  · simp only [Bool.not_eq_true] at h
    rw [if_neg (by simp [h]), if_pos h, if_neg (by simp [h]), c_eval_zero, zero_add]

/-- **★★★★ A BARE Z-MEASUREMENT IS THE IDENTITY ON A BASIS STATE.**  This is the fact that makes the
whole measured column tractable: a `Com.meas` with two `cskip` branches is semantically invisible on
computational-basis inputs.

⚠ NOTE what this is now about.  `Circ.measure` NO LONGER lowers to this shape — its `|1⟩` branch is
the record write `embedU (X c)` (see §3b).  A two-`cskip` measurement still occurs inside `Com`, and
this is still the fact about it, but it is no longer the image of a `Circ` constructor. -/
theorem measure_pureOf (dim n : Nat) (hn : n < dim) (f : Nat → Bool) :
    c_eval (FormalRV.Framework.BaseCom.measure n : BaseCom dim) (pureOf dim f) = pureOf dim f := by
  show c_eval (Com.meas n Com.cskip Com.cskip) (pureOf dim f) = _
  rw [c_eval_meas_pureOf dim n hn Com.cskip Com.cskip f]
  by_cases h : f n = true <;> simp [h]

/-! ## §3b. ★★★★★ THE CELL THE WHOLE MEASURED COLUMN IS MADE OF

Both new arms of `Circ.toBaseCom` emit the SAME shape — `Com.meas j (embedU (X r)) cskip`, "measure
wire `j`, and on outcome 1 flip wire `r`".  `measure q c` emits it with `j = off + q`, `r = c`; a
`cif` emits it with an arbitrary body.  Naming the cell once means every equation below is an
instance of two lemmas rather than a re-run of the same matrix computation. -/

/-- **THE WRITE CELL.**  Measure wire `j`; on outcome 1, flip wire `r`.  This is the image of
`Circ.measure q c` at `j = off + q.eval`, `r = c.eval`. -/
noncomputable def writeCell (dim j r : Nat) : BaseCom dim :=
  Com.meas j (Com.embedU (BaseUCom.X r)) Com.cskip

/-- **★★★★ THE WRITE CELL'S CHANNEL.**  On a basis state it is a deterministic conditional XOR: the
record wire `r` is flipped exactly when the measured wire `j` reads 1.

⚠ It is a *flip*, not an assignment — `Com` has no clear instruction.  That is why the language
contract is RECORDS START AT 0 and a slot is WRITTEN AT MOST ONCE (`GateLangLower.lean`'s `.measure`
arm; enforced by `FormalRV/QParamSpec/Parser.lean`'s `checkFile`).  Under `f r = false` the flip IS the
assignment `r := f j`, which is the form every consumer below uses. -/
theorem writeCell_pureOf (dim j r : Nat) (hj : j < dim) (hr : r < dim) (f : Nat → Bool) :
    c_eval (writeCell dim j r) (pureOf dim f)
      = pureOf dim (if f j then update f r (!f r) else f) := by
  show c_eval (Com.meas j (Com.embedU (BaseUCom.X r)) Com.cskip) (pureOf dim f) = _
  rw [c_eval_meas_pureOf dim j hj _ _ f]
  by_cases h : f j = true
  · rw [if_pos h, if_pos h]
    exact FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ f _
      (f_to_vec_X_uc_eval dim r hr f)
  · simp only [Bool.not_eq_true] at h
    rw [if_neg (by simp [h]), if_neg (by simp [h])]
    rfl

/-- **THE RESET CELL** — the write cell whose record wire IS the measured wire: measure `j`, and put
it back to 0.  ★ This is what `Circ.measure q q` (the alias `Circ.mz` uses) lowers to at `off = 0`,
and it is measure-and-reset ALL BY ITSELF. -/
noncomputable def resetCell (dim j : Nat) : BaseCom dim :=
  Com.meas j (Com.embedU (BaseUCom.X j)) Com.cskip

/-- **★★★★ THE RESET CELL CLEARS ITS WIRE**, whatever it read. -/
theorem resetCell_pureOf (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    c_eval (resetCell dim j) (pureOf dim f) = pureOf dim (update f j false) := by
  rw [show resetCell dim j = writeCell dim j j from rfl, writeCell_pureOf dim j j hj hj f]
  congr 1
  by_cases h : f j = true
  · rw [if_pos h, h]; rfl
  · simp only [Bool.not_eq_true] at h
    rw [if_neg (by simp [h])]
    funext i
    by_cases hi : i = j
    · subst hi; rw [update_eq]; exact h
    · rw [update_neq f j i false hi]

/-- **★★★★★ THE TWO-WIRE CELL PAIR.**  Measure qubit `j` onto record `r`, then reset `j` FROM `r`.
Provided the record starts clear and is a different wire, the pair leaves the record holding the
outcome and the qubit at 0.

★ This single lemma is the whole content of `Circ.mzInto` and of `Circ.mz` at a nonzero offset. -/
theorem writeCell_pair_pureOf (dim j r : Nat) (hj : j < dim) (hr : r < dim) (hne : r ≠ j)
    (f : Nat → Bool) (hrec : f r = false) :
    c_eval (Com.useq (writeCell dim j r) (writeCell dim r j)) (pureOf dim f)
      = pureOf dim (update (update f r (f j)) j false) := by
  show c_eval (writeCell dim r j) (c_eval (writeCell dim j r) (pureOf dim f)) = _
  rw [writeCell_pureOf dim j r hj hr f]
  by_cases h : f j = true
  · rw [if_pos h, writeCell_pureOf dim r j hr hj _]
    have h1 : update f r (!f r) r = true := by rw [update_eq, hrec]; rfl
    rw [if_pos h1]
    have h2 : update f r (!f r) j = f j := update_neq f r j _ (Ne.symm hne)
    rw [h2, h, hrec]
    rfl
  · simp only [Bool.not_eq_true] at h
    rw [if_neg (by simp [h]), writeCell_pureOf dim r j hr hj f, if_neg (by simp [hrec])]
    rw [h]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij; rw [update_eq]; exact h
    · rw [update_neq _ _ _ _ hij]
      by_cases hir : i = r
      · subst hir; rw [update_eq]; exact hrec
      · rw [update_neq _ _ _ _ hir]

/-! ## §3. ★★★★★ THE RELEASE PRIMITIVE

`Circ.mz q = measure q q ⨾ cif q (X q)` (`GateLang.lean:491`) is the gadget every G25 release is
built from.

⚠ **ITS LOWERED TERM CHANGED SHAPE (2026-08-17) AND ITS MEANING DID NOT.**  It used to lower to a
bare collapse followed by a conditional `X`.  It now lowers to TWO write cells: `measure q q` writes
its outcome onto the wire it measured — i.e. is already `resetCell` at `off = 0` — and the trailing
`cif q (X q)` reads a wire the reset drove to 0 and SKIPS.  Both statements are proved below
(`mz_toBaseCom` for the term, `mzChan_pureOf` for the channel); the channel is unchanged. -/

/-- The release primitive's explicit density image.

⚠ CLAIM RESTATED.  The right-hand side was
`Com.useq (Com.meas (off+q) cskip cskip) (Com.meas (off+q) (embedU (X (off+q))) cskip)`.
Two things moved: the first `meas` now carries the RECORD WRITE `embedU (X q)` on its `|1⟩` branch
(the record index of `measure q q` is `q`, unshifted), and the second `meas` reads the RECORD SLOT
`q` rather than the qubit `off + q`.  At `off = 0` these coincide, which is the only place the
channel theorems below are stated. -/
theorem mz_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr) :
    (Circ.mz q).toBaseCom aenv dim env off
      = some (Com.useq
          (Com.meas (off + q.eval env aenv)
            (Com.embedU (BaseUCom.X (q.eval env aenv))) Com.cskip)
          (Com.meas (q.eval env aenv)
            (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)) := rfl

/-- The same equation, phrased in the named cells: a qubit→record write followed by a record→qubit
write.  ★ At `off = 0` both cells are `resetCell` and the pair degenerates to §4's `mzChan`. -/
theorem mz_toBaseCom_cells (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr) :
    (Circ.mz q).toBaseCom aenv dim env off
      = some (Com.useq (writeCell dim (off + q.eval env aenv) (q.eval env aenv))
                       (writeCell dim (q.eval env aenv) (off + q.eval env aenv))) := rfl

/-! ### §4. ★★★★★ THE RELEASE RESETS ITS WIRE, ON THE DENSITY RAIL

⚠ **AT `off = 0`, AND THE RESTRICTION IS FORCED, NOT COSMETIC.**  See `mz_channel_general` and
`mz_general_label_differs` immediately below for the offset-`≠ 0` truth and for the proof that the
old ∀-offset statement is now FALSE. -/

/-- The release primitive's channel, named. -/
noncomputable def mzChan (dim j : Nat) : BaseCom dim :=
  Com.useq (resetCell dim j) (resetCell dim j)

/-- ★★ At `off = 0` the two cells collapse onto one wire. -/
theorem mz_toBaseCom' (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr) :
    (Circ.mz q).toBaseCom aenv dim env 0 = some (mzChan dim (q.eval env aenv)) := by
  have h := mz_toBaseCom dim aenv env 0 q
  rw [Nat.zero_add] at h
  exact h

/-- ★★★ The named cell clears its wire.

★ Note WHERE the reset happens now: in the FIRST cell.  The second is the identity, because the
first left the wire at `false` — which is precisely the `cif` of `Circ.mz` skipping. -/
theorem mzChan_pureOf (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    c_eval (mzChan dim j) (pureOf dim f) = pureOf dim (update f j false) := by
  show c_eval (resetCell dim j) (c_eval (resetCell dim j) (pureOf dim f)) = _
  rw [resetCell_pureOf dim j hj f, resetCell_pureOf dim j hj (update f j false), update_idem]

/-- **★★★★★ THE RELEASE RESETS ITS WIRE, ON THE DENSITY RAIL.**  For every basis state,
`Circ.mz q`'s quantum channel maps `|f⟩⟨f|` to `|f with q cleared⟩⟨…|`.

★ This is the primitive `mxDescending`, `gidneyModAddBack`'s flag release and the measured adder's
carry release are all made of.

⚠ CLAIM RESTATED: the offset argument is GONE (it was `∀ off`).  `Circ.mz` aliases its record slot
to its qubit index, and the lowering no longer shifts record slots, so at `off ≠ 0` the two are
different wires and the clearing claim is false — see the next two theorems.  Every measurement in
the frozen tree lowers at `off = 0`, so nothing that used this loses coverage. -/
theorem mz_channel_pureOf (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr)
    (hq : q.eval env aenv < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (Circ.mz q).toBaseCom aenv dim env 0 = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (update f (q.eval env aenv) false) :=
  ⟨_, mz_toBaseCom' dim aenv env q, mzChan_pureOf dim _ hq f⟩

/-- ⚠★★★★ **THE OFFSET-`≠ 0` TRUTH.**  At a nonzero offset `Circ.mz q` measures QUBIT `off + q` and
writes RECORD SLOT `q` — a different wire — then resets the qubit from that slot.  Given the slot
starts clear, this is the exact channel: the qubit ends at 0 and *the slot ends holding the
outcome*.

⇒ It is a perfectly good release; it just is NOT the identity on the slot, so the old ∀-offset
"clears wire `off + q` and nothing else" reading of §4 does not survive. -/
theorem mz_channel_general (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr)
    (hj : off + q.eval env aenv < dim) (hr : q.eval env aenv < dim)
    (hne : q.eval env aenv ≠ off + q.eval env aenv)
    (f : Nat → Bool) (hrec : f (q.eval env aenv) = false) :
    ∃ C : BaseCom dim, (Circ.mz q).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (update (update f (q.eval env aenv) (f (off + q.eval env aenv)))
            (off + q.eval env aenv) false) :=
  ⟨_, mz_toBaseCom_cells dim aenv env off q, writeCell_pair_pureOf dim _ _ hj hr hne f hrec⟩

/-- ⚠★★★ **…AND THE TWO OUTPUT LABELS REALLY DIFFER.**  When the measured qubit reads 1 the general
form sets the record slot, and the old ∀-offset claim said that slot was untouched.  So the
restriction in §4 is a genuine change of claim and not a proof that got harder. -/
theorem mz_general_label_differs (j r : Nat) (hne : r ≠ j) (f : Nat → Bool)
    (hrec : f r = false) (hset : f j = true) :
    update (update f r (f j)) j false ≠ update f j false := by
  intro h
  have hh := congrFun h r
  have e1 : update (update f r (f j)) j false r = f j := by
    rw [update_neq _ _ _ _ hne, update_eq]
  have e2 : update f j false r = f r := update_neq f j r false hne
  rw [e1, e2, hset, hrec] at hh
  exact Bool.noConfusion hh

/-! ### §4b. ★★★★★ THE ∀-OFFSET RELEASE IS RECOVERED — BY THE CONSTRUCTOR BUILT FOR IT

`Circ.mzInto q rec = measure q rec ⨾ cif rec (X q)` (`GateLang.lean:522`) is the recycling primitive
the honoured record index made possible.  It has no alias, so nothing degenerates at `off ≠ 0`, and
its statement says MORE than the old `mz` one did: where the outcome went. -/

/-- `mzInto`'s image, in the named cells. -/
theorem mzInto_toBaseCom_cells (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr) :
    (Circ.mzInto q rec).toBaseCom aenv dim env off
      = some (Com.useq (writeCell dim (off + q.eval env aenv) (rec.eval env aenv))
                       (writeCell dim (rec.eval env aenv) (off + q.eval env aenv))) := rfl

/-- **★★★★★ MEASURE-INTO-A-RECORD, AT EVERY OFFSET.**  Provided the record slot starts clear and is
not the qubit, `Circ.mzInto q rec` clears the qubit AND leaves the record holding the outcome — at
∀ width, ∀ environment, ∀ layout.

★ This is strictly more than §4 ever claimed: the aliased `Circ.mz` could not even say where the
outcome went, because the outcome had nowhere durable to go. -/
theorem mzInto_channel_pureOf (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr)
    (hj : off + q.eval env aenv < dim) (hr : rec.eval env aenv < dim)
    (hne : rec.eval env aenv ≠ off + q.eval env aenv)
    (f : Nat → Bool) (hrec : f (rec.eval env aenv) = false) :
    ∃ C : BaseCom dim, (Circ.mzInto q rec).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (update (update f (rec.eval env aenv) (f (off + q.eval env aenv)))
            (off + q.eval env aenv) false) :=
  ⟨_, mzInto_toBaseCom_cells dim aenv env off q rec,
    writeCell_pair_pureOf dim _ _ hj hr hne f hrec⟩

/-! ## §4c. ⚠ NOT VACUOUS, AND WHY IT IS ABOUT BASIS STATES

★ The reset is a REAL action: it is not the identity channel, because it clears a set wire. -/

/-- ⚠★★ THE RELEASE IS NOT THE IDENTITY.  At a state where the wire is set, the output basis label
differs from the input — so §4 is not certifying a no-op. -/
theorem mz_not_identity (j : Nat) :
    update (fun w => decide (w = j)) j false ≠ (fun w => decide (w = j)) := by
  intro h
  have := congrFun h j
  rw [update_apply] at this
  simp at this

/-! ⚠ **Why basis states, and not superpositions.**  §1 is where the restriction enters: `|f⟩⟨f|` is an
eigenstate of the measured observable, so one projector is the identity and the other is zero.  On a
superposition both projectors act nontrivially and the channel genuinely MIXES — the output is no
longer pure, and no statement of the form `c_eval C ρ = pureOf dim f'` can hold.  Any extension to
superpositions has to carry the coherence explicitly, which is what the `Finset`-indexed forms in
`MeasuredLookupUncompute` and `GE2021/Unlookup/ReleaseJoin.lean` do instead. -/

/-! ## §5. ★★★★★ THE WELD KIT — composing basis-state channels

§4 gives ONE release cell.  A gadget is a sequence, and a release loop is a fold, so two rules turn
cell-level facts into gadget-level ones.  Both are three lines: `c_eval` of a `useq` is composition,
and that is all composition of basis-state maps needs.

★ These are the rules welding NEEDS.  ⚠ But an earlier draft of this header said "this is what
unblocks welding", and that overstated what had been done: at the time `seq_channel_pureOf` had ZERO
uses anywhere, so the reversible and measured bridges did not actually compose in the tree.  §7 now
exercises it, which is the difference between a rule that could compose and one that does. -/

/-- **★★★★★ THE SEQUENTIAL WELD.**  Two gadgets whose channels map basis states to basis states
compose into one that does. -/
theorem seq_channel_pureOf (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (a b : Circ)
    (A B : BaseCom dim) (f fa fb : Nat → Bool)
    (hA : a.toBaseCom aenv dim env off = some A)
    (hAv : c_eval A (pureOf dim f) = pureOf dim fa)
    (hB : b.toBaseCom aenv dim env off = some B)
    (hBv : c_eval B (pureOf dim fa) = pureOf dim fb) :
    ∃ C : BaseCom dim, (Circ.seq a b).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim fb := by
  refine ⟨Com.useq A B, ?_, ?_⟩
  · show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
      | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [hA, hB]
  · show c_eval B (c_eval A (pureOf dim f)) = _
    rw [hAv, hBv]

/-- **★★★★★ THE LOOP WELD.**  A fold of basis-state channels is a basis-state channel, and its label
is the corresponding fold on bit vectors. -/
theorem foldl_useq_pureOf (dim : Nat) (cell : Nat → BaseCom dim)
    (step : (Nat → Bool) → Nat → (Nat → Bool))
    (hcell : ∀ k g, c_eval (cell k) (pureOf dim g) = pureOf dim (step g k)) :
    ∀ (l : List Nat) (acc : BaseCom dim) (f g : Nat → Bool),
      c_eval acc (pureOf dim f) = pureOf dim g →
      c_eval (l.foldl (fun a k => Com.useq a (cell k)) acc) (pureOf dim f)
        = pureOf dim (l.foldl step g) := by
  intro l
  induction l with
  | nil => intro acc f g h; exact h
  | cons k ks ih =>
      intro acc f g h
      refine ih (Com.useq acc (cell k)) f (step g k) ?_
      show c_eval (cell k) (c_eval acc (pureOf dim f)) = _
      rw [h, hcell k g]

/-! ## §6. ★★★★★ A WHOLE SHIPPED RELEASE LOOP, ON THE DENSITY RAIL

`mzDescending` (`GidneyPrograms.lean:677`) is the frozen program's Z-basis release loop:
`for k < W do mz (base + stride*(W-1-k))`.  It is H-free, so §5's rules carry it whole.

⇒ Its quantum channel CLEARS THE ENTIRE BAND, at ∀ width — a measured composite gadget of the
parametric program, fully characterised on the density rail.

⚠ CLAIM RESTATED: this used to read "∀ width and ∀ layout" and carried an offset argument.  It is
now stated at `off = 0` for the reason recorded in §4 — `Circ.mz`'s record slot is not offset-shifted
— and `mzDescending` is only ever lowered at `off = 0`. -/

/-- The shipped `mzDescending` body. -/
def mzDescBody : Circ :=
  Circ.forRange "k" (GExpr.lit 0) (GExpr.var "W")
    (Circ.mz (GExpr.add (GExpr.var "base")
      (GExpr.mul (GExpr.var "stride")
        (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))))

-- ⚠ **NOT ANCHORED HERE.**  An earlier draft of this comment claimed `mzDescBody` "IS the shipped
-- body" and pointed at `Inline.lean`'s `mzDescendingBody_is_library`.  That was an OVERCLAIM: the
-- anchor names `mzDescendingBody`, a DIFFERENT constant, and no theorem identifies the two.  The
-- terms are character-identical, so `mzDescBody = Inline.mzDescendingBody := rfl` would close it in
-- one line.
--
-- ✅ **THAT LINE NOW EXISTS** (2026-07-31): `Gidney2025/Program/Release.lean` §9 proves
-- `mzDescBody_is_library_body` (`rfl`, axiom-free) and re-states §6 on the library object as
-- `mzDescendingBody_channel_clears`.  It is stated downstream because THIS file cannot import
-- `Inline` without a cycle.  §6 is no longer about a transcription.

/-- **★★★★★ THE RELEASE LOOP'S CHANNEL CLEARS THE BAND.**  At every width, stride and base, provided
the band lies on the register, `mzDescending`'s density channel maps `|f⟩⟨f|` to the basis state with
every band wire cleared — descending, exactly as the paper's uncompute requires. -/
theorem mzDescBody_channel_clears (dim : Nat) (W base stride : Nat)
    (hb : ∀ k, base + stride * (W - 1 - k) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      mzDescBody.toBaseCom [] dim [("W", W), ("base", base), ("stride", stride)] 0 = some C
        ∧ c_eval C (pureOf dim f)
          = pureOf dim ((List.range W).foldl
              (fun g k => update g (base + stride * (W - 1 - k)) false) f) := by
  have hlow : mzDescBody.toBaseCom [] dim [("W", W), ("base", base), ("stride", stride)] 0
      = some ((List.range W).foldl
          (fun a k => Com.useq a (mzChan dim (base + stride * (W - 1 - k)))) Com.cskip) := by
    have h := FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
      dim [] [("W", W), ("base", base), ("stride", stride)] 0 "k" (GExpr.lit 0) (GExpr.var "W")
      (Circ.mz (GExpr.add (GExpr.var "base")
        (GExpr.mul (GExpr.var "stride")
          (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))))
      (fun k => mzChan dim (base + stride * (W - 1 - k)))
      (fun k => by
        show (Circ.mz _).toBaseCom [] dim _ 0 = _
        rw [mz_toBaseCom' dim [] _]
        show some (mzChan dim (base + stride * (W - 1 - (0 + k)))) = _
        rw [Nat.zero_add])
    show (Circ.forRange "k" (GExpr.lit 0) (GExpr.var "W") _).toBaseCom _ _ _ _ = _
    rw [h]
    rfl
  refine ⟨_, hlow, ?_⟩
  refine foldl_useq_pureOf dim (fun k => mzChan dim (base + stride * (W - 1 - k)))
    (fun g k => update g (base + stride * (W - 1 - k)) false) ?_
    (List.range W) Com.cskip f f rfl
  intro k g
  exact mzChan_pureOf dim _ (hb k) g

/-! ## §7. ★★★ THE WELD RULE, EXERCISED

A rule with no consumer is not infrastructure, it is a claim.  §7 uses `seq_channel_pureOf` on the
smallest genuine composite — two releases in sequence — so the rule is load-bearing rather than
merely stated. -/

/-- **★★★ TWO RELEASES COMPOSE.**  Sequencing two `Circ.mz` cells clears both wires, on the density
rail.  ★ Proved BY the weld rule, not around it.

⚠ CLAIM RESTATED: at `off = 0`, for the §4 reason. -/
theorem mz_seq_clears_both (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q r : GExpr)
    (hq : q.eval env aenv < dim) (hr : r.eval env aenv < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (Circ.seq (Circ.mz q) (Circ.mz r)).toBaseCom aenv dim env 0 = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (update (update f (q.eval env aenv) false) (r.eval env aenv) false) := by
  obtain ⟨A, hA, hAv⟩ := mz_channel_pureOf dim aenv env q hq f
  obtain ⟨B, hB, hBv⟩ := mz_channel_pureOf dim aenv env r hr (update f (q.eval env aenv) false)
  exact seq_channel_pureOf dim aenv env 0 _ _ A B f _ _ hA hAv hB hBv

/-! ## §8. ★★★★★ `Circ.cif` — the classical conditional, on the density rail

An audit called this "the single hardest blocker", because `Circ.denote` branches on a CLASSICAL
slot while `Circ.toBaseCom` branches on the QUANTUM wire, and reconciling those needs a coherence
invariant nobody had proved.

★★ **THAT MISMATCH IS NOW GONE AT THE SOURCE.**  `Circ.cif c b` lowers to `Com.meas (c) b' cskip` —
the guard index is the RECORD SLOT `c`, *unshifted*, exactly the index `Circ.runAt` reads with
`rd s.c`.  Both rails branch on the same thing.  §2 then says a `Com.meas` on a BASIS STATE branches
deterministically, so the conditional's channel is an `if` on that slot, full stop.

⚠ CLAIM RESTATED throughout §8: every `off + c.eval env aenv` below is now `c.eval env aenv`.  The
`off` parameter survives because the BODY is still offset-shifted — a body acts on qubits. -/

/-- ★★ The classical conditional's density image: a two-branch measurement of the RECORD SLOT whose
else-branch is `skip`. -/
theorem cif_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (B : BaseCom dim)
    (hb : b.toBaseCom aenv dim env off = some B) :
    (Circ.cif c b).toBaseCom aenv dim env off
      = some (Com.meas (c.eval env aenv) B Com.cskip) := by
  show (match b.toBaseCom aenv dim env off with
    | some x => some (Com.meas (c.eval env aenv) x Com.cskip)
    | none => none) = _
  rw [hb]

/-- **★★★★★ THE CLASSICAL CONDITIONAL'S CHANNEL.**  On a basis state, `Circ.cif c b` applies `b`'s
channel exactly when the record slot `c` is set, and is the identity otherwise — deterministically,
with no mixing. -/
theorem cif_channel_pureOf (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (B : BaseCom dim)
    (hb : b.toBaseCom aenv dim env off = some B)
    (hc : c.eval env aenv < dim)
    (f f' : Nat → Bool) (hB : c_eval B (pureOf dim f) = pureOf dim f') :
    ∃ C : BaseCom dim, (Circ.cif c b).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (if f (c.eval env aenv) then f' else f) := by
  refine ⟨_, cif_toBaseCom dim aenv env off c b B hb, ?_⟩
  rw [c_eval_meas_pureOf dim _ hc B Com.cskip f]
  by_cases h : f (c.eval env aenv) = true
  · rw [if_pos h, if_pos h]; exact hB
  · simp only [Bool.not_eq_true] at h
    rw [if_neg (by simp [h]), if_neg (by simp [h])]
    rfl

/-- **★★★★ THE GUARD-OFF FORM.**  When the record slot is clear the conditional is the identity
channel — the fact a caller uses to frame an untaken branch.

★ This is also the exact reason `Circ.mz`'s trailing `cif` is now a no-op (§4): the preceding
`measure` already reset the wire it guards on. -/
theorem cif_channel_skip (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (B : BaseCom dim)
    (hb : b.toBaseCom aenv dim env off = some B)
    (hc : c.eval env aenv < dim)
    (f : Nat → Bool) (hoff : f (c.eval env aenv) = false) :
    ∃ C : BaseCom dim, (Circ.cif c b).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim f := by
  refine ⟨_, cif_toBaseCom dim aenv env off c b B hb, ?_⟩
  rw [c_eval_meas_pureOf dim _ hc B Com.cskip f, hoff]
  rfl

/-- ⚠★★ NOT VACUOUS — the conditional is NOT unconditionally the identity: with the record slot SET
it really applies the body.  So §8 is a genuine branch, not a dressed-up `skip`. -/
theorem cif_really_branches (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (B : BaseCom dim)
    (hb : b.toBaseCom aenv dim env off = some B)
    (hc : c.eval env aenv < dim)
    (f f' : Nat → Bool) (hB : c_eval B (pureOf dim f) = pureOf dim f')
    (hon : f (c.eval env aenv) = true) :
    ∃ C : BaseCom dim, (Circ.cif c b).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim f' := by
  obtain ⟨C, hC, hv⟩ := cif_channel_pureOf dim aenv env off c b B hb hc f f' hB
  exact ⟨C, hC, by rw [hv, hon]; rfl⟩

/-! ### §8b. ⚠★★★★★ THE STRENGTHENED CONTROL — THE GUARD IS SET BY A REAL MEASUREMENT

`cif_really_branches` above assumes the guard wire reads 1 in the INPUT state.  That is satisfiable
and therefore not vacuous, but it is weaker than what the language now supports: with the record
index honoured, a `measure q -> c` genuinely WRITES the slot a later `when c` reads, and the two can
be exhibited together.

★ §8b does that.  It is a STRENGTHENING of the non-vacuity control, not a weakening: the guard is no
longer assumed set, it is set by the program, on a record slot that started at 0 exactly as the
language contract requires.  And it comes with its attributable negative control — with the measured
qubit CLEAR the same program leaves everything alone, so the branch is caused by the measurement and
not by the shape of the term. -/

/-- **★★★★★ `measure q -> rec ⨾ when rec: b` FIRES THE BODY** when the measured qubit reads 1 and the
record slot started clear.  ★ The whole feed-forward route, on one basis state, at ∀ offset. -/
theorem measure_then_cif_fires (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr) (b : Circ) (B : BaseCom dim)
    (hb : b.toBaseCom aenv dim env off = some B)
    (hq : off + q.eval env aenv < dim) (hr : rec.eval env aenv < dim)
    (f : Nat → Bool)
    (hrec : f (rec.eval env aenv) = false)
    (hset : f (off + q.eval env aenv) = true) :
    ∃ C : BaseCom dim,
      (Circ.seq (Circ.measure q rec) (Circ.cif rec b)).toBaseCom aenv dim env off = some C
        ∧ c_eval C (pureOf dim f)
          = c_eval B (pureOf dim (update f (rec.eval env aenv) true)) := by
  refine ⟨Com.useq (writeCell dim (off + q.eval env aenv) (rec.eval env aenv))
            (Com.meas (rec.eval env aenv) B Com.cskip), ?_, ?_⟩
  · show (match (Circ.measure q rec).toBaseCom aenv dim env off,
        (Circ.cif rec b).toBaseCom aenv dim env off with
      | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [show (Circ.measure q rec).toBaseCom aenv dim env off
          = some (writeCell dim (off + q.eval env aenv) (rec.eval env aenv)) from rfl,
      cif_toBaseCom dim aenv env off rec b B hb]
  · show c_eval (Com.meas (rec.eval env aenv) B Com.cskip)
        (c_eval (writeCell dim (off + q.eval env aenv) (rec.eval env aenv)) (pureOf dim f)) = _
    rw [writeCell_pureOf dim _ _ hq hr f, if_pos hset, hrec, Bool.not_false,
      c_eval_meas_pureOf dim _ hr B Com.cskip _, if_pos (update_eq f (rec.eval env aenv) true)]

/-- ⚠★★★★ **THE ATTRIBUTABLE NEGATIVE CONTROL.**  Same program, same record contract, measured qubit
CLEAR ⇒ the body does not run and the state is untouched.  So the firing above is caused by the
measurement outcome, not by the term. -/
theorem measure_then_cif_skips (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr) (b : Circ) (B : BaseCom dim)
    (hb : b.toBaseCom aenv dim env off = some B)
    (hq : off + q.eval env aenv < dim) (hr : rec.eval env aenv < dim)
    (f : Nat → Bool)
    (hrec : f (rec.eval env aenv) = false)
    (hclear : f (off + q.eval env aenv) = false) :
    ∃ C : BaseCom dim,
      (Circ.seq (Circ.measure q rec) (Circ.cif rec b)).toBaseCom aenv dim env off = some C
        ∧ c_eval C (pureOf dim f) = pureOf dim f := by
  refine ⟨Com.useq (writeCell dim (off + q.eval env aenv) (rec.eval env aenv))
            (Com.meas (rec.eval env aenv) B Com.cskip), ?_, ?_⟩
  · show (match (Circ.measure q rec).toBaseCom aenv dim env off,
        (Circ.cif rec b).toBaseCom aenv dim env off with
      | some x, some y => some (Com.useq x y) | _, _ => none) = _
    rw [show (Circ.measure q rec).toBaseCom aenv dim env off
          = some (writeCell dim (off + q.eval env aenv) (rec.eval env aenv)) from rfl,
      cif_toBaseCom dim aenv env off rec b B hb]
  · show c_eval (Com.meas (rec.eval env aenv) B Com.cskip)
        (c_eval (writeCell dim (off + q.eval env aenv) (rec.eval env aenv)) (pureOf dim f)) = _
    rw [writeCell_pureOf dim _ _ hq hr f, if_neg (by simp [hclear]),
      c_eval_meas_pureOf dim _ hr B Com.cskip f, if_neg (by simp [hrec])]
    rfl

/-! ## §9. ⚠ THE `H` FRAGMENT — the blocker is NARROWER than recorded, and here is exactly what it is

The development records that nine gadgets acquire an `H` once inlined and concludes (`Inline.lean:2676`)
that no value theorem may be attempted for them.  For the `denote` rail that is right — `denote`
sends `.H` to the identity, so it LIES about them.

⚠ **But it does not follow that the DENSITY rail is blocked, and the received framing that "H breaks
purity" is wrong for the pattern that actually occurs.**  Every `H` in those nine arrives as the
X-basis release cell `H q ⨾ mz q` (`mxDescending`, `gidneyModAddBack`, `powerProductRelease`), and
that composite is purity-PRESERVING:

    ρ = |f⟩⟨f|                                   f q = b
    H q             ↦ (|0⟩ + (-1)^b|1⟩)/√2 on q
    measure q       ↦ two branches, each of weight 1/2
    …with the outcome fed straight back as `X q`  ⇒ BOTH branches end with q = 0
    ⇒ (1/2)|f[q↦0]⟩⟨f[q↦0]| + (1/2)|f[q↦0]⟩⟨f[q↦0]|  =  |f[q↦0]⟩⟨f[q↦0]|

i.e. the same conclusion §4's `mz_channel_pureOf` reaches for the Z-basis release.  The superposition
is created and then completely erased; it never escapes the cell.

⚠ ONE LINE OF THIS PROSE CHANGED: the feed-back used to be the SECOND node (`cif q (X q)`) and is now
the `|1⟩` branch of the FIRST (`measure q q` writing its own wire).  The physics, and the arithmetic
below, are identical — the `X` still fires exactly on outcome 1.

★ The ingredient is `H`'s action on a basis vector, and it ALREADY EXISTS:

    f_to_vec_H_uc_eval / f_to_vec_H_proved
      (`Core/PadAction/PadActionGateEntry/FToVecBridge.lean:39`)
    pad_u dim n hMatrix * f_to_vec dim f
      = (√2/2) • f_to_vec dim (update f n false)
        + ((if f n then -1 else 1) * (√2/2)) • f_to_vec dim (update f n true)

⚠ **AN EARLIER DRAFT OF THIS NOTE SAID THAT LEMMA WAS "NOT FOUND ANYWHERE IN THE TREE".  THAT WAS
WRONG** — the grep behind it was too narrow (it matched only `CCXToffoliComplete`'s CONJUGATION
identities).  `f_to_vec_H_uc_eval` has at least four consumers, including `Core/GidneyAND.lean:86`
and `Audit/…/Loop4Coh/BorrowPhaseCircuit.lean:257`.  The claim is withdrawn.

⇒ So nothing is missing; what remains is the COMPUTATION.  Write `H|f⟩ = a·v₀ + b·v₁` with
`a = b = ±√2/2`, expand `|H f⟩⟨H f|` into four terms, and note §1's `proj_pureOf` kills both CROSS
terms (`P_c (v₀v₁ᴴ) P_cᴴ = 0` either way) while the diagonal terms survive with weights `|a|², |b|²`.
The reset then maps `v₁ ↦ v₀`, so the two branches recombine with total weight `|a|² + |b|² = 1`. -/

/-! ## §10. ★★★★★ THE X-BASIS RELEASE PRESERVES PURITY

§9 identified the computation; this is it.  `H q ⨾ mz q` — the X-basis release cell that every one of
the nine H-bearing gadgets is built from — maps `|f⟩⟨f|` to `|f with q cleared⟩⟨…|`, exactly like the
Z-basis release of §4.

★ The superposition `H` creates never escapes the cell: the measurement splits it into two
half-weight branches and the reset sends BOTH to `q = 0`, so they recombine into a pure state with
total weight `|a|² + |b|² = 1`.

⇒ `H` is NOT an obstruction to the basis-state route.  The development's blanket note that no value
theorem may be attempted for the nine H-bearing gadgets is correct for `Circ.denote` (which sends
`.H` to the identity and therefore LIES about them) and wrong for the density rail. -/

/-- **★★★★★ THE RESET CELL ABSORBS AN `H`.**  On `H|f⟩⟨f|H†`, one write cell already recombines the
two half-weight branches into the single basis state with wire `j` cleared.

★ This is the whole content of the X-basis release; §11's cells are `H ⨾ resetCell ⨾ resetCell` and
the second reset is the identity by §3b. -/
theorem resetCell_after_H_pureOf (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    c_eval (resetCell dim j) (c_eval (Com.embedU (BaseUCom.H j)) (pureOf dim f))
      = pureOf dim (update f j false) := by
  set v0 := f_to_vec dim (update f j false) with hv0
  set v1 := f_to_vec dim (update f j true) with hv1
  set a : ℂ := (Real.sqrt 2 / 2 : ℂ) with ha
  set b : ℂ := (if f j then (-1 : ℂ) else 1) * (Real.sqrt 2 / 2 : ℂ) with hb
  -- projector actions on the two branch vectors
  have hp0v0 : proj j dim false * v0 = v0 :=
    f_to_vec_proj_eq dim j hj false _ (update_eq f j false)
  have hp0v1 : proj j dim false * v1 = 0 :=
    f_to_vec_proj_neq dim j hj false _ (by rw [update_eq]; simp)
  have hp1v0 : proj j dim true * v0 = 0 :=
    f_to_vec_proj_neq dim j hj true _ (by rw [update_eq]; simp)
  have hp1v1 : proj j dim true * v1 = v1 :=
    f_to_vec_proj_eq dim j hj true _ (update_eq f j true)
  -- the state after H
  have hHv : uc_eval (BaseUCom.H j : BaseUCom dim) * f_to_vec dim f = a • v0 + b • v1 :=
    f_to_vec_H_uc_eval dim j hj f
  -- |a|² = |b|² = 1/2
  have haa : a * star a = 1 / 2 := FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
  have hneg : ∀ z : ℂ, z * star z = 1 / 2 → ((-1 : ℂ) * z) * star ((-1 : ℂ) * z) = 1 / 2 := by
    intro z hz
    rw [star_mul', star_neg, star_one]
    calc ((-1 : ℂ) * z) * ((-1 : ℂ) * star z)
        = (z * star z) * ((-1 : ℂ) * (-1 : ℂ)) := by ring
      _ = 1 / 2 := by rw [hz]; ring
  have hbb : b * star b = 1 / 2 := by
    rw [hb]
    by_cases h : f j
    · rw [if_pos h]
      exact hneg _ FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
    · simp only [Bool.not_eq_true] at h
      rw [h]
      simp only [Bool.false_eq_true, if_false, one_mul]
      exact FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
  -- the two projected branches, each a pure outer product
  have hP1 : proj j dim true * ((a • v0 + b • v1) * (a • v0 + b • v1)ᴴ) * (proj j dim true)ᴴ
      = (b • v1) * (b • v1)ᴴ := by
    rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, hp1v0, hp1v1]
    simp only [smul_zero, zero_add]
  have hP0 : proj j dim false * ((a • v0 + b • v1) * (a • v0 + b • v1)ᴴ) * (proj j dim false)ᴴ
      = (a • v0) * (a • v0)ᴴ := by
    rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, hp0v0, hp0v1]
    simp only [smul_zero, add_zero]
  -- stage 1: H, as an outer product of the superposed vector
  rw [show c_eval (Com.embedU (BaseUCom.H j)) (pureOf dim f)
        = (a • v0 + b • v1) * (a • v0 + b • v1)ᴴ by
      show uc_eval (BaseUCom.H j : BaseUCom dim) * (f_to_vec dim f * (f_to_vec dim f)ᴴ)
          * (uc_eval (BaseUCom.H j : BaseUCom dim))ᴴ = _
      rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, hHv]]
  -- stage 2: the write cell — projectors kill the cross terms, the `1` branch gets `X`
  show c_eval (Com.embedU (BaseUCom.X j))
      (proj j dim true * _ * (proj j dim true)ᴴ)
      + c_eval Com.cskip (proj j dim false * _ * (proj j dim false)ᴴ) = _
  rw [hP1, hP0]
  rw [show c_eval (Com.embedU (BaseUCom.X j)) ((b • v1) * (b • v1)ᴴ)
        = (b • v0) * (b • v0)ᴴ by
      show uc_eval (BaseUCom.X j : BaseUCom dim) * _ * (uc_eval (BaseUCom.X j : BaseUCom dim))ᴴ = _
      rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product, Matrix.mul_smul,
        f_to_vec_X_uc_eval dim j hj (update f j true), update_eq, update_idem]
      simp [hv0]]
  show (b • v0) * (b • v0)ᴴ + (a • v0) * (a • v0)ᴴ = v0 * v0ᴴ
  rw [FormalRV.Shor.MeasuredANDUncompute.smul_outer_product,
    FormalRV.Shor.MeasuredANDUncompute.smul_outer_product, haa, hbb, ← add_smul]
  norm_num

/-! ## §11. ★★★★★ `mxDescending` — THE WHOLE X-BASIS RELEASE LOOP

§10 gives one X-basis cell; §5's weld kit composes them.  `mxDescending`
(`Gidney2025Vocab.lean:135`) is the frozen program's descending X-basis release —
`for k < W do H (base + stride*(W-1-k)) ; mz (…)` — and it is what `mxDescending`,
`gidneyModAddBack` and the three H-bearing L5 step gadgets all reduce to.

⇒ Its quantum channel CLEARS THE ENTIRE BAND, at ∀ width, exactly like the Z-basis loop of §6.  This
is the shared component of `gLoop3Step`, `gLoop4Step` and `gUnloop3Step`.

⚠ CLAIM RESTATED: at `off = 0`, inherited from §4. -/

/-- The X-basis release cell's channel, named. -/
noncomputable def mxChanX (dim j : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H j)) (mzChan dim j)

theorem mxCell_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr) :
    (Circ.seq (Circ.H q) (Circ.mz q)).toBaseCom aenv dim env 0
      = some (mxChanX dim (q.eval env aenv)) := by
  have h : (Circ.seq (Circ.H q) (Circ.mz q)).toBaseCom aenv dim env 0
      = some (Com.useq (Com.embedU (BaseUCom.H (0 + q.eval env aenv)))
          (Com.useq
            (Com.meas (0 + q.eval env aenv)
              (Com.embedU (BaseUCom.X (q.eval env aenv))) Com.cskip)
            (Com.meas (q.eval env aenv)
              (Com.embedU (BaseUCom.X (0 + q.eval env aenv))) Com.cskip))) := rfl
  rw [Nat.zero_add] at h
  exact h

/-- ★★★ The named X-basis cell clears its wire. -/
theorem mxChanX_pureOf (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    c_eval (mxChanX dim j) (pureOf dim f) = pureOf dim (update f j false) := by
  show c_eval (resetCell dim j) (c_eval (resetCell dim j)
      (c_eval (Com.embedU (BaseUCom.H j)) (pureOf dim f))) = _
  rw [resetCell_after_H_pureOf dim j hj f, resetCell_pureOf dim j hj (update f j false),
    update_idem]

/-- **★★★★★ THE X-BASIS RELEASE CELL, ON A `Circ`.** -/
theorem mxCell_channel_pureOf (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr)
    (hq : q.eval env aenv < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (Circ.seq (Circ.H q) (Circ.mz q)).toBaseCom aenv dim env 0 = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (update f (q.eval env aenv) false) :=
  ⟨_, mxCell_toBaseCom dim aenv env q, mxChanX_pureOf dim _ hq f⟩

/-- The shipped `mxDescending` body. -/
def mxDescBody : Circ :=
  Circ.forRange "k" (GExpr.lit 0) (GExpr.var "W")
    (Circ.seq
      (Circ.H (GExpr.add (GExpr.var "base")
        (GExpr.mul (GExpr.var "stride")
          (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))))
      (Circ.mz (GExpr.add (GExpr.var "base")
        (GExpr.mul (GExpr.var "stride")
          (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k"))))))

/-- **★★★★★ THE X-BASIS RELEASE LOOP'S CHANNEL CLEARS THE BAND.**  At every width, stride and base,
`mxDescending`'s density channel maps `|f⟩⟨f|` to the basis state with every band wire cleared —
descending, as the paper's uncompute requires.

★ This is the object the three H-bearing L5 step gadgets share, and it needed no new mathematics
beyond §10: the weld kit of §5 composes the cells. -/
theorem mxDescBody_channel_clears (dim : Nat) (W base stride : Nat)
    (hb : ∀ k, base + stride * (W - 1 - k) < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      mxDescBody.toBaseCom [] dim [("W", W), ("base", base), ("stride", stride)] 0 = some C
        ∧ c_eval C (pureOf dim f)
          = pureOf dim ((List.range W).foldl
              (fun g k => update g (base + stride * (W - 1 - k)) false) f) := by
  have hlow : mxDescBody.toBaseCom [] dim [("W", W), ("base", base), ("stride", stride)] 0
      = some ((List.range W).foldl
          (fun a k => Com.useq a (mxChanX dim (base + stride * (W - 1 - k)))) Com.cskip) := by
    have h := FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
      dim [] [("W", W), ("base", base), ("stride", stride)] 0 "k" (GExpr.lit 0) (GExpr.var "W")
      (Circ.seq
        (Circ.H (GExpr.add (GExpr.var "base")
          (GExpr.mul (GExpr.var "stride")
            (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))))
        (Circ.mz (GExpr.add (GExpr.var "base")
          (GExpr.mul (GExpr.var "stride")
            (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k"))))))
      (fun k => mxChanX dim (base + stride * (W - 1 - k)))
      (fun k => by
        rw [mxCell_toBaseCom dim [] _]
        show some (mxChanX dim (base + stride * (W - 1 - (0 + k)))) = _
        rw [Nat.zero_add])
    show (Circ.forRange "k" (GExpr.lit 0) (GExpr.var "W") _).toBaseCom _ _ _ _ = _
    rw [h]
    rfl
  refine ⟨_, hlow, ?_⟩
  refine foldl_useq_pureOf dim (fun k => mxChanX dim (base + stride * (W - 1 - k)))
    (fun g k => update g (base + stride * (W - 1 - k)) false) ?_
    (List.range W) Com.cskip f f rfl
  intro k g
  exact mxChanX_pureOf dim _ (hb k) g

/-! ## §12. ★★★★★ THE RELEASE LOOP, GENERIC IN ITS INDEX EXPRESSION — AND BOUNDED

§6 and §11 state the two shipped release loops at their own parameter names, at `aenv = []`, and at
a fixed environment.  That is unusable inside a gadget expansion: after `substE` the loop appears at
whatever expressions its CALLER supplied.  `mxDescending` is reached from `gLoop3Step` as
`[add (v "ell") n1, v "helpBase", n3]` and from `gLoop4Step` / `gUnloop3Step` at yet other
expressions — never as `[("W", W), ("base", base), ("stride", stride)]`.

★ §12 states it once, generically: ∀ `aenv`, ∀ `env`, ∀ loop variable, ∀ bounds, and ∀ index
EXPRESSION.  Each of the three remaining L5 step gadgets calls `mxDescending` exactly once, so this
is the form each of them needs.

⚠ CLAIM RESTATED: "∀ offset" is GONE (§4).  The loop still holds at every environment and every
index expression; it is the `off` argument, and only that, that is pinned to 0.

⚠ The band hypothesis is **BOUNDED** (`k < hi − lo`), for the reason recorded in
`Gidney2025/Program/DensityValue.lean` §7: an unbounded `∀ k, jf k < dim` is UNSATISFIABLE whenever
the index grows with `k`, and a theorem carrying it is vacuous while still passing `#verify_clean`
exactly like a real proof.  §6's and §11's `∀ k` forms happen to be harmless — their index counts
DOWN through a truncated subtraction, so it is bounded by `base + stride*(W−1)` — but the shape must
not be copied to a loop whose index ascends. -/

/-- ★★★ §5's fold rule, with the per-cell obligation restricted to the indices the fold actually
visits.  ★ This is the bounded rung; prefer it. -/
theorem foldl_useq_pureOf_mem (dim : Nat) (cell : Nat → BaseCom dim)
    (step : (Nat → Bool) → Nat → (Nat → Bool)) :
    ∀ (l : List Nat),
      (∀ k, k ∈ l → ∀ g, c_eval (cell k) (pureOf dim g) = pureOf dim (step g k)) →
      ∀ (acc : BaseCom dim) (f g : Nat → Bool),
        c_eval acc (pureOf dim f) = pureOf dim g →
        c_eval (l.foldl (fun a k => Com.useq a (cell k)) acc) (pureOf dim f)
          = pureOf dim (l.foldl step g) := by
  intro l
  induction l with
  | nil => intro _ acc f g h; exact h
  | cons k ks ih =>
      intro hcell acc f g h
      refine ih (fun j hj => hcell j (List.mem_cons_of_mem k hj))
        (Com.useq acc (cell k)) f (step g k) ?_
      show c_eval (cell k) (c_eval acc (pureOf dim f)) = _
      rw [h, hcell k (List.mem_cons_self ..) g]

/-- **★★★★★ AN X-BASIS RELEASE LOOP, AT ANY INDEX EXPRESSION AND ANY ENVIRONMENT.**  Whatever wires
the index expression names, the loop's density channel clears exactly those wires — through the `H`,
which `Circ.denote` cannot see at all. -/
theorem mxLoop_channel_pureOf (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (v : String) (lo hi idxE : GExpr) (jf : Nat → Nat)
    (hidx : ∀ k, idxE.eval ((v, lo.eval env aenv + k) :: env) aenv = jf k)
    (hjf : ∀ k, k < hi.eval env aenv - lo.eval env aenv → jf k < dim)
    (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (Circ.forRange v lo hi (Circ.seq (Circ.H idxE) (Circ.mz idxE))).toBaseCom aenv dim env 0
          = some C
        ∧ c_eval C (pureOf dim f)
          = pureOf dim ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
              (fun g k => update g (jf k) false) f) := by
  have hlow := FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_forRange_foldl
    dim aenv env 0 v lo hi (Circ.seq (Circ.H idxE) (Circ.mz idxE))
    (fun k => mxChanX dim (jf k)) (fun k => by
      have h := mxCell_toBaseCom dim aenv ((v, lo.eval env aenv + k) :: env) idxE
      rw [hidx k] at h
      exact h)
  refine ⟨_, hlow, ?_⟩
  exact foldl_useq_pureOf_mem dim (fun k => mxChanX dim (jf k))
    (fun g k => update g (jf k) false)
    (List.range (hi.eval env aenv - lo.eval env aenv))
    (fun k hk g => mxChanX_pureOf dim (jf k) (hjf k (List.mem_range.mp hk)) g)
    Com.cskip f f rfl

/-- **★★★★★ THE SHIPPED `mxDescending`, AT ANY CALLER'S EXPRESSIONS.**  The frozen body is
`for k < W do H(base + stride*(W−1−k)) ; mz(…)`; after `substE` the three parameters become whatever
GExpr the caller passed.  This is that loop's channel, with the caller's expressions abstracted into
three evaluation hypotheses.

⇒ The X-basis release is no longer a blocker for ANY caller: `gLoop3Step`, `gLoop4Step` and
`gUnloop3Step` each reach `mxDescending` at different expressions and all three are instances. -/
theorem mxDescendingG_channel_clears (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (WE baseE strideE : GExpr) (W base stride : Nat)
    (hWk : ∀ k, WE.eval (("k", k) :: env) aenv = W)
    (hbk : ∀ k, baseE.eval (("k", k) :: env) aenv = base)
    (hsk : ∀ k, strideE.eval (("k", k) :: env) aenv = stride)
    (hWe : WE.eval env aenv = W)
    (hband : ∀ k, k < W → base + stride * (W - 1 - k) < dim)
    (f : Nat → Bool) :
    ∃ C : BaseCom dim,
      (Circ.forRange "k" (GExpr.lit 0) WE
          (Circ.seq
            (Circ.H (GExpr.add baseE (GExpr.mul strideE
              (GExpr.sub (GExpr.sub WE (GExpr.lit 1)) (GExpr.var "k")))))
            (Circ.mz (GExpr.add baseE (GExpr.mul strideE
              (GExpr.sub (GExpr.sub WE (GExpr.lit 1)) (GExpr.var "k"))))))).toBaseCom
          aenv dim env 0 = some C
        ∧ c_eval C (pureOf dim f)
          = pureOf dim ((List.range W).foldl
              (fun g k => update g (base + stride * (W - 1 - k)) false) f) := by
  have hrange : (WE.eval env aenv) - ((GExpr.lit 0).eval env aenv) = W := by
    show WE.eval env aenv - 0 = W
    rw [Nat.sub_zero, hWe]
  obtain ⟨C, hC, hv⟩ := mxLoop_channel_pureOf dim aenv env "k" (GExpr.lit 0) WE
    (GExpr.add baseE (GExpr.mul strideE
      (GExpr.sub (GExpr.sub WE (GExpr.lit 1)) (GExpr.var "k"))))
    (fun k => base + stride * (W - 1 - k))
    (fun k => by
      show baseE.eval (("k", (GExpr.lit 0).eval env aenv + k) :: env) aenv
        + strideE.eval (("k", (GExpr.lit 0).eval env aenv + k) :: env) aenv
          * (WE.eval (("k", (GExpr.lit 0).eval env aenv + k) :: env) aenv - 1
            - ((GExpr.lit 0).eval env aenv + k)) = _
      show baseE.eval (("k", 0 + k) :: env) aenv
        + strideE.eval (("k", 0 + k) :: env) aenv
          * (WE.eval (("k", 0 + k) :: env) aenv - 1 - (0 + k)) = _
      rw [hbk (0 + k), hsk (0 + k), hWk (0 + k), Nat.zero_add])
    (fun k hk => hband k (by rw [hrange] at hk; exact hk)) f
  refine ⟨C, hC, ?_⟩
  rw [hv, hrange]

/-! ### ⚠ NOT VACUOUS, AT THE SHIPPED CALL SITE

`gLoop3Step` reaches `mxDescending` as `[add (v "ell") n1, v "helpBase", n3]` — width `ell+1`, base
`helpBase`, stride 3.  The control below states §12's OWN band hypothesis at exactly that shape. -/

/-- ⚠★★★ The band condition is met at the shipped `mxDescending` call: `W = 5` (i.e. `ell = 4`),
helper register based at wire 64, stride 3, inside 128 qubits. -/
theorem mxDescendingG_band_inhabited :
    ∀ k, k < 5 → 64 + 3 * (5 - 1 - k) < 128 := by
  intro k _; omega

/-- ⚠★★★ …and it is a REAL constraint, not a tautology: the same band does NOT fit a 70-qubit
register, because the loop's FIRST release sits at the top of the band (`64 + 3*4 = 76`).

★ So a caller really must supply register-size arithmetic, and `#verify_clean` on the theorem above
is not certifying an empty hypothesis. -/
theorem mxDescendingG_band_refuses_small_register :
    ¬ (∀ k, k < 5 → 64 + 3 * (5 - 1 - k) < 70) := by
  intro h
  have := h 0 (by omega)
  omega

end FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge

#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.proj_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.c_eval_meas_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.measure_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.writeCell_pair_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mz_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mz_toBaseCom_cells
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mz_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mz_channel_general
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mz_general_label_differs
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzInto_toBaseCom_cells
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzInto_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mz_not_identity
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mz_toBaseCom'
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzChan_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.seq_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.foldl_useq_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mzDescBody_channel_clears
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mz_seq_clears_both
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.cif_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.cif_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.cif_channel_skip
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.cif_really_branches
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.measure_then_cif_fires
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.measure_then_cif_skips
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.resetCell_after_H_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxCell_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxCell_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxChanX_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxDescBody_channel_clears
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.foldl_useq_pureOf_mem
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxLoop_channel_pureOf
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxDescendingG_channel_clears
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxDescendingG_band_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge.mxDescendingG_band_refuses_small_register
