import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircTwoRailBridge
import FormalRV.Core.GateDecompositions
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Verifier.ProofGate

/-!
# Measurement on a computational basis state

`CircTwoRailBridge` shows that on a basis state a straight-line gadget's density channel is its
bit-value action. It does not cover `measure` and `cif`, on which `Circ.toGate?` is `none`. This
module treats them on basis states, where a Z-basis measurement does not change the state: `|f⟩⟨f|`
is already an eigenstate of the measured observable, so one projector acts as the identity and the
other annihilates.  The two-branch channel is therefore a deterministic branch selected by `f n`. On
a superposition the same measurement mixes, so the theorems here are about basis states only.

## What is proved

* §1 `proj_pureOf` — a projector either fixes `|f⟩⟨f|` or kills it, according to `f n`.
* §2 `c_eval_meas_pureOf` — hence `Com.meas` is an `if`, not a sum.
* §3 `measure_pureOf` — a bare measurement is the identity channel on a basis state.
* §3b `writeCell_pureOf` / `resetCell_pureOf` — the cell that a measurement and a reset lower to.
* §4 `mz_channel_pureOf` — the release `Circ.mz q` resets wire `q` to `false`, whatever `f q` was.
* §5–§8 the composition rules for `seq` and loops, the Z-basis release loop and the conditional
  `Circ.cif`.
* §10–§12 the X-basis release cell and its loop.

## The lowering of `measure` and `cif`

`Circ.toBaseCom`'s two measured arms read

    | .measure q c, env, off =>
        some (Com.meas (off + q.eval env aenv) (Com.embedU (BaseUCom.X (c.eval env aenv)))
        Com.cskip)
    | .cif c b,     env, off => … Com.meas (c.eval env aenv) b' Com.cskip

so the measurement flips the record wire on outcome 1, and the record index is not shifted by `off`,
matching `Circ.runAt`'s `rd s.c (c.eval env aenv)` against `rd s.q (off + …)`. Three consequences:

1. **`Circ.mz q = measure q q ⨾ cif q (X q)`.**  The first arm is already a measure-and-reset
   (`Com.meas j (X j) cskip`, at `off = 0` where `j = q`), and the trailing `cif` reads a wire the
   reset drove to `0` and therefore skips.  §3b and §4 prove this.
2. **`mz` clears its wire only at `off = 0`.**  At a nonzero offset `mz q` measures qubit `off + q`
   but writes record slot `q` — two different wires — and then resets the qubit from that slot.
   The channel is still exactly computable (`mz_channel_general`), but it is not "clear wire
   `off + q`": it also writes the slot, and `mz_general_label_differs` proves the two output
   labels are different Bool vectors.  So §4 and everything downstream of it is stated at
   `off = 0`.
3. **The release at every offset is `Circ.mzInto q rec`**, the constructor with a separate record:
   `mzInto_channel_pureOf` holds at every offset and also says where the outcome went.
-/

namespace FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open Matrix

set_option autoImplicit false

/-! ## §1. A projector either fixes a basis state or kills it -/

/-- **The measurement leaf.**  On `|f⟩⟨f|`, the projector onto outcome `b` is the identity when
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
  · rw [ite_eq_left h, f_to_vec_proj_eq dim n hn b f h, pureOf]
  · rw [ite_eq_right h, f_to_vec_proj_neq dim n hn b f h]
    simp

/-! ## §2. Measurement is an `if`, not a sum -/

/-- **On a basis state, `Com.meas` branches deterministically.**  The outcome is `f n`, and the
other branch contributes nothing. -/
theorem c_eval_meas_pureOf (dim n : Nat) (hn : n < dim) (A B : BaseCom dim) (f : Nat → Bool) :
    c_eval (Com.meas n A B) (pureOf dim f)
      = if f n then c_eval A (pureOf dim f) else c_eval B (pureOf dim f) := by
  rw [c_eval_meas, proj_pureOf dim n hn true f, proj_pureOf dim n hn false f]
  by_cases h : f n = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by simp [h]), c_eval_zero, add_zero]
  · simp only [Bool.not_eq_true] at h
    rw [ite_eq_right (by simp [h]), ite_eq_left h, ite_eq_right (by simp [h]), c_eval_zero,
    zero_add]

/-- **A bare Z-measurement is the identity on a basis state.**  This is the fact that makes the
whole measured column tractable: a `Com.meas` with two `cskip` branches is semantically invisible on
computational-basis inputs.

Note what this is about.  `Circ.measure` does not lower to this shape — its `|1⟩` branch is the
record write `embedU (X c)` (see §3b).  A two-`cskip` measurement occurs inside `Com`, and this is
the fact about it, but it is not the image of a `Circ` constructor. -/
theorem measure_pureOf (dim n : Nat) (hn : n < dim) (f : Nat → Bool) :
    c_eval (FormalRV.Framework.BaseCom.measure n : BaseCom dim) (pureOf dim f) = pureOf dim f := by
  show c_eval (Com.meas n Com.cskip Com.cskip) (pureOf dim f) = _
  rw [c_eval_meas_pureOf dim n hn Com.cskip Com.cskip f]
  by_cases h : f n = true <;> simp [h]

/-! ## §3b. The cell the whole measured column is made of

Both new arms of `Circ.toBaseCom` emit the same shape — `Com.meas j (embedU (X r)) cskip`, "measure
wire `j`, and on outcome 1 flip wire `r`".  `measure q c` emits it with `j = off + q`, `r = c`; a
`cif` emits it with an arbitrary body.  Naming the cell once means every equation below is an
instance of two lemmas rather than a re-run of the same matrix computation. -/

/-- **The write cell.**  Measure wire `j`; on outcome 1, flip wire `r`.  This is the image of
`Circ.measure q c` at `j = off + q.eval`, `r = c.eval`. -/
noncomputable def writeCell (dim j r : Nat) : BaseCom dim :=
  Com.meas j (Com.embedU (BaseUCom.X r)) Com.cskip

/-- **The write cell's channel.**  On a basis state it is a deterministic conditional XOR: the
record wire `r` is flipped exactly when the measured wire `j` reads 1.

It is a *flip*, not an assignment — `Com` has no clear instruction.  That is why the language
contract is records start at 0 and a slot is written at most once (`GateLangLower.lean`'s `.measure`
arm; enforced by `FormalRV/QParamSpec/Parser.lean`'s `checkFile`).  Under `f r = false` the flip is
the assignment `r := f j`, which is the form every consumer below uses. -/
theorem writeCell_pureOf (dim j r : Nat) (hj : j < dim) (hr : r < dim) (f : Nat → Bool) :
    c_eval (writeCell dim j r) (pureOf dim f)
      = pureOf dim (if f j then update f r (!f r) else f) := by
  show c_eval (Com.meas j (Com.embedU (BaseUCom.X r)) Com.cskip) (pureOf dim f) = _
  rw [c_eval_meas_pureOf dim j hj _ _ f]
  by_cases h : f j = true
  · rw [ite_eq_left h, ite_eq_left h]
    exact FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.c_eval_embedU_pureOf dim _ f _
      (f_to_vec_X_uc_eval dim r hr f)
  · simp only [Bool.not_eq_true] at h
    rw [ite_eq_right (by simp [h]), ite_eq_right (by simp [h])]
    rfl

/-- **The reset cell** — the write cell whose record wire is the measured wire: measure `j`, and put
it back to 0.  This is what `Circ.measure q q` (the alias `Circ.mz` uses) lowers to at `off = 0`,
and it is measure-and-reset all by itself. -/
noncomputable def resetCell (dim j : Nat) : BaseCom dim :=
  Com.meas j (Com.embedU (BaseUCom.X j)) Com.cskip

/-- **The reset cell clears its wire**, whatever it read. -/
theorem resetCell_pureOf (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    c_eval (resetCell dim j) (pureOf dim f) = pureOf dim (update f j false) := by
  rw [show resetCell dim j = writeCell dim j j from rfl, writeCell_pureOf dim j j hj hj f]
  congr 1
  by_cases h : f j = true
  · rw [ite_eq_left h, h]; rfl
  · simp only [Bool.not_eq_true] at h
    rw [ite_eq_right (by simp [h])]
    funext i
    by_cases hi : i = j
    · subst hi; rw [update_eq]; exact h
    · rw [update_neq f j i false hi]

/-- **The two-wire cell pair.**  Measure qubit `j` onto record `r`, then reset `j` from `r`.
Provided the record starts clear and is a different wire, the pair leaves the record holding the
outcome and the qubit at 0.

This single lemma is the whole content of `Circ.mzInto` and of `Circ.mz` at a nonzero offset. -/
theorem writeCell_pair_pureOf (dim j r : Nat) (hj : j < dim) (hr : r < dim) (hne : r ≠ j)
    (f : Nat → Bool) (hrec : f r = false) :
    c_eval (Com.useq (writeCell dim j r) (writeCell dim r j)) (pureOf dim f)
      = pureOf dim (update (update f r (f j)) j false) := by
  show c_eval (writeCell dim r j) (c_eval (writeCell dim j r) (pureOf dim f)) = _
  rw [writeCell_pureOf dim j r hj hr f]
  by_cases h : f j = true
  · rw [ite_eq_left h, writeCell_pureOf dim r j hr hj _]
    have h1 : update f r (!f r) r = true := by rw [update_eq, hrec]; rfl
    rw [ite_eq_left h1]
    have h2 : update f r (!f r) j = f j := update_neq f r j _ (Ne.symm hne)
    rw [h2, h, hrec]
    rfl
  · simp only [Bool.not_eq_true] at h
    rw [ite_eq_right (by simp [h]), writeCell_pureOf dim r j hr hj f, ite_eq_right (by simp [hrec])]
    rw [h]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij; rw [update_eq]; exact h
    · rw [update_neq _ _ _ _ hij]
      by_cases hir : i = r
      · subst hir; rw [update_eq]; exact hrec
      · rw [update_neq _ _ _ _ hir]

/-! ## §3. The release primitive

`Circ.mz q = measure q q ⨾ cif q (X q)` (`GateLang.lean`) is the gadget every G25 release is
built from.

It lowers to two write cells: `measure q q` writes its outcome onto the wire it measured — i.e. is
already `resetCell` at `off = 0` — and the trailing `cif q (X q)` reads a wire the reset drove to 0
and skips.  Both statements are proved below (`mz_toBaseCom` for the term, `mzChan_pureOf` for the
channel). -/

/-- The release primitive's explicit density image.

The first `meas` carries the record write `embedU (X q)` on its `|1⟩` branch (the record index of
`measure q q` is `q`, unshifted), and the second `meas` reads the record slot `q` rather than the
qubit `off + q`.  At `off = 0` these coincide, which is the only place the channel theorems below
are stated. -/
theorem mz_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr) :
    (Circ.mz q).toBaseCom aenv dim env off
      = some (Com.useq
          (Com.meas (off + q.eval env aenv)
            (Com.embedU (BaseUCom.X (q.eval env aenv))) Com.cskip)
          (Com.meas (q.eval env aenv)
            (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)) := rfl

/-- The same equation, phrased in the named cells: a qubit→record write followed by a record→qubit
write.  At `off = 0` both cells are `resetCell` and the pair degenerates to §4's `mzChan`. -/
theorem mz_toBaseCom_cells (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr) :
    (Circ.mz q).toBaseCom aenv dim env off
      = some (Com.useq (writeCell dim (off + q.eval env aenv) (q.eval env aenv))
                       (writeCell dim (q.eval env aenv) (off + q.eval env aenv))) := rfl

/-! ### §4. The release resets its wire, on the density rail

**At `off = 0`, and the restriction is forced, not cosmetic.**  See `mz_channel_general` and
`mz_general_label_differs` immediately below for the offset-`≠ 0` truth and for the proof that the
old ∀-offset statement is now false. -/

/-- The release primitive's channel, named. -/
noncomputable def mzChan (dim j : Nat) : BaseCom dim :=
  Com.useq (resetCell dim j) (resetCell dim j)

/-- At `off = 0` the two cells collapse onto one wire. -/
theorem mz_toBaseCom' (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr) :
    (Circ.mz q).toBaseCom aenv dim env 0 = some (mzChan dim (q.eval env aenv)) := by
  have h := mz_toBaseCom dim aenv env 0 q
  rw [Nat.zero_add] at h
  exact h

/-- The named cell clears its wire.

Note where the reset happens now: in the first cell.  The second is the identity, because the
first left the wire at `false` — which is precisely the `cif` of `Circ.mz` skipping. -/
theorem mzChan_pureOf (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    c_eval (mzChan dim j) (pureOf dim f) = pureOf dim (update f j false) := by
  show c_eval (resetCell dim j) (c_eval (resetCell dim j) (pureOf dim f)) = _
  rw [resetCell_pureOf dim j hj f, resetCell_pureOf dim j hj (update f j false), update_idem]

/-- **The release resets its wire, on the density rail.**  For every basis state,
`Circ.mz q`'s quantum channel maps `|f⟩⟨f|` to `|f with q cleared⟩⟨…|`.

The claim is at `off = 0`. `Circ.mz` uses its qubit index as its record slot, and the lowering does
not shift record slots, so at `off ≠ 0` the two are different wires and the clearing claim is false
(see the next two theorems). -/
theorem mz_channel_pureOf (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr)
    (hq : q.eval env aenv < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (Circ.mz q).toBaseCom aenv dim env 0 = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (update f (q.eval env aenv) false) :=
  ⟨_, mz_toBaseCom' dim aenv env q, mzChan_pureOf dim _ hq f⟩

/-- **The channel at a nonzero offset.**  There `Circ.mz q` measures qubit `off + q` and
writes record slot `q` — a different wire — then resets the qubit from that slot.  Given the slot
starts clear, this is the exact channel: the qubit ends at 0 and the slot ends holding the
outcome. -/
theorem mz_channel_general (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) (q : GExpr)
    (hj : off + q.eval env aenv < dim) (hr : q.eval env aenv < dim)
    (hne : q.eval env aenv ≠ off + q.eval env aenv)
    (f : Nat → Bool) (hrec : f (q.eval env aenv) = false) :
    ∃ C : BaseCom dim, (Circ.mz q).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (update (update f (q.eval env aenv) (f (off + q.eval env aenv)))
            (off + q.eval env aenv) false) :=
  ⟨_, mz_toBaseCom_cells dim aenv env off q, writeCell_pair_pureOf dim _ _ hj hr hne f hrec⟩

/-- **…and the two output labels really differ.**  When the measured qubit reads 1 the general form
sets the record slot, so §4's conclusion does not hold at a nonzero offset. -/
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

/-! ### §4b. A release at every offset

`Circ.mzInto q rec = measure q rec ⨾ cif rec (X q)` (`FormalRV/QParam/GateLang/CircAndGadgets.lean`)
has a record separate from the qubit, so its theorem holds at every offset. It also says where the
outcome is recorded. -/

/-- `mzInto`'s image, in the named cells. -/
theorem mzInto_toBaseCom_cells (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q rec : GExpr) :
    (Circ.mzInto q rec).toBaseCom aenv dim env off
      = some (Com.useq (writeCell dim (off + q.eval env aenv) (rec.eval env aenv))
                       (writeCell dim (rec.eval env aenv) (off + q.eval env aenv))) := rfl

/-- **Measure-into-A-record, at every offset.**  Provided the record slot starts clear and is
not the qubit, `Circ.mzInto q rec` clears the qubit and leaves the record holding the outcome, for
every width, environment and offset. -/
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

/-! ## §4c. Non-vacuity, and the restriction to basis states -/

/-- The release is not the identity.  At a state where the wire is set, the output basis label
differs from the input. -/
theorem mz_not_identity (j : Nat) :
    update (fun w => decide (w = j)) j false ≠ (fun w => decide (w = j)) := by
  intro h
  have := congrFun h j
  rw [update_apply] at this
  simp at this

/-! The statements are restricted to basis states because §1 uses that `|f⟩⟨f|` is
an eigenstate of the measured observable, so one projector fixes it and the other sends it to zero.
On a superposition both projectors can act nontrivially. The output is then a mixture, and
`c_eval C ρ = pureOf dim f'` does not hold. The `Finset`-indexed forms in `MeasuredLookupUncompute`
treat superpositions by carrying the coherence explicitly. -/

/-! ## §5. Composing basis-state channels

§4 gives one release cell. A gadget is a sequence and a release loop is a fold, so the two rules
below turn cell-level facts into gadget-level ones. -/

/-- **Sequential composition.**  Two gadgets whose channels map basis states to basis states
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

/-- **Loop composition.**  A fold of basis-state channels is a basis-state channel, and its label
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

/-! ## §6. The Z-basis release loop

`mzDescending` (`gidneyGadgets` in `FormalRV/Shor/Program/GidneyPrograms/GadgetLibrary.lean`) is the
loop `for k < W do mz (base + stride*(W-1-k))`. Its channel clears the entire band, at every width.
The statement is at `off = 0`, for the reason given in §4. -/

/-- The `mzDescending` body, transcribed from the library. -/
def mzDescBody : Circ :=
  Circ.forRange "k" (GExpr.lit 0) (GExpr.var "W")
    (Circ.mz (GExpr.add (GExpr.var "base")
      (GExpr.mul (GExpr.var "stride")
        (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))))

-- No theorem in this file identifies `mzDescBody` with the library gadget's
-- body, so §6 is about this transcription.

/-- **The release loop's channel clears the band.**  At every width, stride and base, provided
the band lies on the register, `mzDescending`'s density channel maps `|f⟩⟨f|` to the basis state
with every band wire cleared — descending, exactly as the paper's uncompute requires. -/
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

/-! ## §7. The sequential rule applied to two releases -/

/-- **Two releases compose.**  Sequencing two `Circ.mz` cells clears both wires, on the density
semantics. The statement is at `off = 0`, for the reason given in §4. -/
theorem mz_seq_clears_both (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q r : GExpr)
    (hq : q.eval env aenv < dim) (hr : r.eval env aenv < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (Circ.seq (Circ.mz q) (Circ.mz r)).toBaseCom aenv dim env 0 = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (update (update f (q.eval env aenv) false) (r.eval env aenv) false) := by
  obtain ⟨A, hA, hAv⟩ := mz_channel_pureOf dim aenv env q hq f
  obtain ⟨B, hB, hBv⟩ := mz_channel_pureOf dim aenv env r hr (update f (q.eval env aenv) false)
  exact seq_channel_pureOf dim aenv env 0 _ _ A B f _ _ hA hAv hB hBv

/-! ## §8. The classical conditional `Circ.cif`

`Circ.cif c b` lowers to `Com.meas c b' cskip`. The guard index is the record slot `c`, not shifted
by `off`, which is the index `Circ.runAt` reads (`rd s.c`). By §2 a `Com.meas` on a basis state
branches deterministically, so the conditional's channel is an `if` on that slot. The body is
shifted by `off`, because it acts on qubits. -/

/-- **The classical conditional's channel.**  On a basis state, `Circ.cif c b` applies `b`'s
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
  refine ⟨_, CircBaseComBridge.cif_toBaseCom dim aenv env off c b B hb, ?_⟩
  rw [c_eval_meas_pureOf dim _ hc B Com.cskip f]
  by_cases h : f (c.eval env aenv) = true
  · rw [ite_eq_left h, ite_eq_left h]; exact hB
  · simp only [Bool.not_eq_true] at h
    rw [ite_eq_right (by simp [h]), ite_eq_right (by simp [h])]
    rfl

/-- **The guard-off form.**  When the record slot is clear the conditional is the identity
channel — the fact a caller uses to frame an untaken branch.

At `off = 0` this is why `Circ.mz`'s trailing `cif` does nothing (§4): the preceding `measure`
already reset the wire it guards on. -/
theorem cif_channel_skip (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (B : BaseCom dim)
    (hb : b.toBaseCom aenv dim env off = some B)
    (hc : c.eval env aenv < dim)
    (f : Nat → Bool) (hoff : f (c.eval env aenv) = false) :
    ∃ C : BaseCom dim, (Circ.cif c b).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim f := by
  refine ⟨_, CircBaseComBridge.cif_toBaseCom dim aenv env off c b B hb, ?_⟩
  rw [c_eval_meas_pureOf dim _ hc B Com.cskip f, hoff]
  rfl

/-- Non-vacuity: with the record slot set the conditional applies the body. -/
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

/-! ### §8b. A guard set by a measurement

`cif_really_branches` assumes that the guard wire reads 1 in the input state. Here the program
itself sets the guard, by a `measure q -> rec` on a record slot that starts at 0, as the language
requires. The second theorem is the negative control: with the measured qubit clear the same program
leaves the state unchanged. -/

/-- **`measure q -> rec ⨾ when rec: b` fires the body** when the measured qubit reads 1 and the
record slot started clear.  It holds for one basis state at every offset. -/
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
      CircBaseComBridge.cif_toBaseCom dim aenv env off rec b B hb]
  · show c_eval (Com.meas (rec.eval env aenv) B Com.cskip)
        (c_eval (writeCell dim (off + q.eval env aenv) (rec.eval env aenv)) (pureOf dim f)) = _
    rw [writeCell_pureOf dim _ _ hq hr f, ite_eq_left hset, hrec, Bool.not_false,
      c_eval_meas_pureOf dim _ hr B Com.cskip _, ite_eq_left (update_eq f (rec.eval env aenv) true)]

/-- **Negative control.**  With the measured qubit clear, the same program does not run the body and
leaves the state unchanged. -/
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
      CircBaseComBridge.cif_toBaseCom dim aenv env off rec b B hb]
  · show c_eval (Com.meas (rec.eval env aenv) B Com.cskip)
        (c_eval (writeCell dim (off + q.eval env aenv) (rec.eval env aenv)) (pureOf dim f)) = _
    rw [writeCell_pureOf dim _ _ hq hr f, ite_eq_right (by simp [hclear]),
      c_eval_meas_pureOf dim _ hr B Com.cskip f, ite_eq_right (by simp [hrec])]
    rfl

/-! ## §9. The `H` fragment

`Circ.denote` sends `.H` to the identity, so a value theorem about it does not describe a gadget
that contains an `H`. In the library's release gadgets the `H` occurs in the X-basis release cell
`H q ⨾ mz q` (`mxDescending`, `gidneyModAddBack`, `powerProductRelease`), and on a basis state that
composite preserves purity:

    ρ = |f⟩⟨f|                                   f q = b
    H q             ↦ (|0⟩ + (-1)^b|1⟩)/√2 on q
    measure q       ↦ two branches, each of weight 1/2
    …with the outcome fed back as `X q` on the `|1⟩` branch  ⇒ both branches end with q = 0
    ⇒ (1/2)|f[q↦0]⟩⟨f[q↦0]| + (1/2)|f[q↦0]⟩⟨f[q↦0]|  =  |f[q↦0]⟩⟨f[q↦0]|

i.e. the same conclusion §4's `mz_channel_pureOf` reaches for the Z-basis release.  The ingredient
is `H`'s action on a basis vector:

    f_to_vec_H_uc_eval / f_to_vec_H_proved
      (`Core/PadAction/PadActionGateEntry/FToVecBridge.lean`)
    pad_u dim n hMatrix * f_to_vec dim f
      = (√2/2) • f_to_vec dim (update f n false)
        + ((if f n then -1 else 1) * (√2/2)) • f_to_vec dim (update f n true)

Write `H|f⟩ = a·v₀ + b·v₁` with `a = b = ±√2/2`, expand `|H f⟩⟨H f|` into four terms, and §1's
`proj_pureOf` kills both cross terms (`P_c (v₀v₁ᴴ) P_cᴴ = 0` either way) while the diagonal terms
survive with weights `|a|², |b|²`.  The reset then maps `v₁ ↦ v₀`, so the two branches recombine
with total weight `|a|² + |b|² = 1`. -/

/-! ## §10. The X-basis release preserves purity

This is §9's computation. `H q ⨾ mz q`, the X-basis release cell, maps `|f⟩⟨f|` to
`|f with q cleared⟩⟨…|`, exactly like the Z-basis release of §4.

The superposition `H` creates never escapes the cell: the measurement splits it into two
half-weight branches and the reset sends both to `q = 0`, so they recombine into a pure state with
total weight `|a|² + |b|² = 1`. -/

/-- **The reset cell absorbs an `H`.**  On `H|f⟩⟨f|H†`, one write cell already recombines the
two half-weight branches into the single basis state with wire `j` cleared.

§11's cells are `H ⨾ resetCell ⨾ resetCell` and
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
    · rw [ite_eq_left h]
      exact hneg _ FormalRV.Shor.MeasuredANDUncompute.sqrt2_half_mul_star
    · simp only [Bool.not_eq_true] at h
      rw [h]
      simp only [Bool.false_eq_true, ite_false, one_mul]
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

/-! ## §11. The X-basis release loop

§10 gives one X-basis cell and §5 composes them. `mxDescBody` is the loop
`for k < W do H (base + stride*(W-1-k)) ; mz (…)`. Its channel clears the entire band, at every
width, like the Z-basis loop of §6. The statement is at `off = 0`, as in §4.

The gadget `mxDescending` of `Audit/Gidney2025/Gidney2025.prog` releases the same band in ascending
order and writes each outcome to a record slot of its own, so no theorem here is about that text. -/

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

/-- The named X-basis cell clears its wire. -/
theorem mxChanX_pureOf (dim j : Nat) (hj : j < dim) (f : Nat → Bool) :
    c_eval (mxChanX dim j) (pureOf dim f) = pureOf dim (update f j false) := by
  show c_eval (resetCell dim j) (c_eval (resetCell dim j)
      (c_eval (Com.embedU (BaseUCom.H j)) (pureOf dim f))) = _
  rw [resetCell_after_H_pureOf dim j hj f, resetCell_pureOf dim j hj (update f j false),
    update_idem]

/-- **The X-basis release cell, on a `Circ`.** -/
theorem mxCell_channel_pureOf (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (q : GExpr)
    (hq : q.eval env aenv < dim) (f : Nat → Bool) :
    ∃ C : BaseCom dim, (Circ.seq (Circ.H q) (Circ.mz q)).toBaseCom aenv dim env 0 = some C
      ∧ c_eval C (pureOf dim f)
        = pureOf dim (update f (q.eval env aenv) false) :=
  ⟨_, mxCell_toBaseCom dim aenv env q, mxChanX_pureOf dim _ hq f⟩

/-- The X-basis release loop, in descending order, with `Circ.mz` as the measurement. -/
def mxDescBody : Circ :=
  Circ.forRange "k" (GExpr.lit 0) (GExpr.var "W")
    (Circ.seq
      (Circ.H (GExpr.add (GExpr.var "base")
        (GExpr.mul (GExpr.var "stride")
          (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k")))))
      (Circ.mz (GExpr.add (GExpr.var "base")
        (GExpr.mul (GExpr.var "stride")
          (GExpr.sub (GExpr.sub (GExpr.var "W") (GExpr.lit 1)) (GExpr.var "k"))))))

/-- **The X-basis release loop's channel clears the band.**  At every width, stride and base,
`mxDescending`'s density channel maps `|f⟩⟨f|` to the basis state with every band wire cleared —
in descending order. -/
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

/-! ## §12. The release loop, generic in its index expression — and bounded

§6 and §11 state the two release loops at their own parameter names, at `aenv = []` and at a fixed
environment. Inside a gadget expansion the loop appears, after `substE`, at the expressions its
caller supplied. §12 therefore states it for every `aenv`, `env`, loop variable, bound and index
expression, at `off = 0` (§4).

The band hypothesis is **bounded** (`k < hi − lo`), because an unbounded `∀ k, jf k < dim` is
unsatisfiable whenever the index grows with `k`, and a theorem carrying it is vacuous, which
`#verify_clean` does not detect. In §6 and §11 the `∀ k` form is satisfiable, because the index
counts down through a truncated subtraction and is bounded by `base + stride*(W−1)`. -/

/-- §5's fold rule, with the per-cell obligation restricted to the indices the fold visits. -/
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

/-- **An X-basis release loop, at any index expression and any environment.**  Whatever wires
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

/-- **The X-basis release loop, at any caller's expressions.**  The loop is
`for k < W do H(base + stride*(W−1−k)) ; mz(…)`, with the three parameters replaced by arbitrary
expressions. The three evaluation hypotheses say that these expressions do not depend on the loop
variable `k`. -/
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

/-! ### Non-vacuity of the band hypothesis

The two facts below state §12's band hypothesis at width 5, base 64 and stride 3. -/

/-- The band condition is met for `W = 5`, base wire 64 and stride 3 inside 128 qubits. -/
theorem mxDescendingG_band_inhabited :
    ∀ k, k < 5 → 64 + 3 * (5 - 1 - k) < 128 := by
  intro k _; omega

/-- The same band does not fit a 70-qubit register, because the loop's first release sits at the top
of the band (`64 + 3*4 = 76`). -/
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
