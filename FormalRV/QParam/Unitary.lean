/-
  FormalRV.QParam.Unitary — **THE MISSING ARROW: `BaseCom → BaseUCom`, MERGED INTO THE ONE PATH.**

  ## The gap this closes, and the correction of record it forces

  `FormalRV/QParam/NORM.md` §3 records the one gap that pushes people off the canonical path:

    > ⚠ **The known gap that pushes people off-path:** there is no `Com → BaseUCom` extractor, so a
    > purely unitary circuit can currently only be spoken about through the density semantics. That
    > single missing arrow is why unitary statements went elsewhere (`denoteU`, `toEGate`,
    > `Circ.toGate`). Building it is a **merge** — it absorbs what those rails provided.

  ⚠ **CORRECTION OF RECORD — the premise is FALSE, and it is false in a way that made things
  worse, not better.** The tree does not have zero `Com → BaseUCom` extractors. It has **TWO**,
  in two different columns, and neither is reachable from `FormalRV/QParam/`:

    1. `SignedBasis.comUnitary` (`Shor/ProgramAdapters/SignedCircBridge.lean:46`) — PARTIAL and
       SOUND: `Option (BaseUCom dim)`, `none` exactly at `Com.meas`. Used by the GE2021 capstone.
    2. `CircBaseComMeasFragment.flattenU` (`Semantics/BaseCom/CircBaseComMeasFragment.lean:57`) —
       TOTAL and, on `Com.meas`, WRONG: it returns `BaseUCom.ID 0`, i.e. it silently asserts that
       measurement is the identity channel. Its own module says so
       (`without_measFree_the_target_is_the_identity`) and guards every use with `measFree`.

  So the actual defect was never "no arrow" — it was "two arrows, no theorem between them, neither
  one in the canonical location". That is the same shape as the sixteen-semantics problem one level
  down, and it is why this module's FIRST theorem (§1.3, `comUnitary_eq_some_iff`) is the MERGE:

      comUnitary C = some u   ↔   measFreeB C = true  ∧  u = flattenU C

  ⇒ the partial extractor and the total-but-guarded one are the SAME FUNCTION wherever both are
  defined, and `comUnitary`'s `Option` is exactly `flattenU`'s side condition. There is no
  seventeenth semantics here, and now there provably cannot be a third extractor that differs.

  ## WE DO NOT DEFINE A SECOND `comUnitary`

  §1 `export`s the shipped one. It is NOT re-defined and NOT aliased: `NORM.md` §4 says in terms
  that *"a new **name** for an existing rail is itself a violation"*, so the lane's proposed name
  `comUnitary?` is deliberately NOT introduced — `FormalRV.QParam.comUnitary` IS
  `FormalRV.Shor.ProgramAdapters.SignedBasis.comUnitary`, the same constant, and its four arms are
  already exactly the four the lane specifies (`cskip ↦ SKIP`, `embedU u ↦ u`,
  `useq a b ↦ seq <$> _ <*> _`, `meas ↦ none`).

  ## THE POINT (§2): "this program is unitary" becomes a MATRIX statement

  `c_eval` is a superoperator, so on the density rail the strongest thing sayable is
  `c_eval C ρ = U ρ U†`. `Ex1_ParallelH.lean` records the cost of that as defect **D6**: a purely
  unitary gadget had to re-derive `M ρ M†` by hand (`c_eval_hBandCom`, a bespoke induction) and
  then needed a private `conj_pure` to get back to a vector. §2 removes both:

      c_eval C (v * vᴴ) = (uc_eval u * v) * (uc_eval u * v)ᴴ

  at ∀ vector `v` — the density channel of a measurement-free program IS the unitary acting on the
  ket. `uc_eval u * v` is a matrix product; nothing about it mentions a density operator. D6's
  "bespoke induction per gadget" is now one `comUnitary` computation.

  ## THE ONE-CALL ENTRY POINT (§3) — and what was done to make it pleasant

  `circUnitary? dim c` — TWO arguments in the common case. The other five are Lean default
  arguments, overridden by name (`circUnitary? dim c (env := [("n", n)])`):

    * `env := []`, `off := 0`, `genv := []`, `aenv := []` — the values every exercise uses;
    * ★ `fuel := depth c` — the default is PROVABLY ENOUGH, in both senses. It reaches GROUND
      (`circUnitary?_default_fuel_grounds`, from `Elab.ground_of_elab`), and raising it past the
      default changes NOTHING (`circUnitary?_fuel_saturates`, from `Elab.elab_saturates`). Fuel was
      the single knob a caller could get silently wrong (`Ex1`'s defect **D9**: at fuel `0`
      elaboration is the IDENTITY and returns the un-elaborated loop with no error). Defaulting it
      to a value that is proved sufficient is the difference between a convenience and a trap.

  ⚠ Not `noncomputable`-free: `Circ.toBaseCom` is noncomputable (the gate set carries real angles),
  so `circUnitary?` is too. That is a property of the repo's quantum IR, not of this entry point;
  it is why §6's non-vacuity is theorems, not `#eval`.

  ## SYNTAX ⇒ UNITARY (§4)

  The entry point is only pleasant if "is it unitary?" is answerable from the SOURCE. `unitaryFrag`
  is that read-off, and `circUnitary?_isSome_of_source` says it suffices: a `Circ` with no
  `.measure` and no `.cif`, over a gadget library with none either, that lowers at all, lowers to a
  unitary. §4.1 (`unitaryFrag_elabAt`) is what makes the check apply to the SOURCE rather than to
  the elaborate — an elaborated loop at an abstract trip count is a fold that does not compute, so
  a side condition stated there is one nobody can discharge.

  ⚠ `unitaryFrag` is NOT `GE2021.IdealQFT.Cost.measFree`, and the difference is a live trap:
  that predicate ACCEPTS `.cif` (`Cost.lean:239`), because for COSTING a `cif` tallies no
  measurement. But `Circ.toBaseCom` lowers `.cif c b` to `Com.meas` (`GateLangLower.lean:80-83`),
  so a `measFree`-passing program can lower to a non-unitary. Reusing it here would have been a
  silent unsoundness; `unitaryFrag_stricter_than_cost_measFree` (§6) exhibits the separating term.

  ## THE RESOURCE ENTRY POINT (§5)

  `circCostSym? c` — one call, parametric `Circ` to symbolic cost, reusing `Circ.costSymN` and
  `costSymN_sound`. Default `fuel := 0`, which is the RIGHT default here and the opposite of §3's:
  `costSymN` already walks loops symbolically (`CostExpr.sum` binds the index), so elaborating first
  would unroll the loop and destroy the parametricity the R-spec is stated in. Fuel is raised only
  to inline a `.call`, which `costSymN` refuses. `circCostSym?_sound` delivers agreement with the
  concrete walk at EVERY environment, which is what makes an R-spec ∀-parametric.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom; `#verify_clean` on every
  deliverable.
-/
import FormalRV.QParam.Elab
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Shor.Program.CostSym
import FormalRV.Shor.ProgramAdapters.SignedCircBridge
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComMeasFragment
import FormalRV.Verifier.ProofGate

-- Same hygiene as `Lang/Elab.lean`: an auto-bound implicit in a THEOREM STATEMENT is a vacuity
-- hazard (a mistyped identifier silently becomes a fresh universal variable).
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParam

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.ProgramAdapters.CircBaseComMeasFragment (measFreeB flattenU)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open Matrix

/-! ## §1. THE EXTRACTOR — target side only

⚠ `Circ` does not appear anywhere in §1 or §2. Both sections would still typecheck if the language
did not exist; that separation is the design under test. -/

/-! ### **THE `BaseCom → BaseUCom` EXTRACTOR**, re-exported into the canonical location.

`FormalRV.QParam.comUnitary` IS `FormalRV.Shor.ProgramAdapters.SignedBasis.comUnitary` — the same
constant, not a copy and not an alias. Its four arms:

    cskip ↦ some SKIP     embedU u ↦ some u     useq a b ↦ seq <$> · <*> ·     meas ↦ none -/
export FormalRV.Shor.ProgramAdapters.SignedBasis
  (comUnitary comUnitary_cskip comUnitary_embedU comUnitary_meas c_eval_of_comUnitary)

/-! ### §1.1 The structural rules -/

/-- **THE `useq` RULE.** Both halves extract ⇒ the composite extracts to their composition. This is
the rule the loop folds run on: every `Circ` loop lowers to a `useq` chain over `cskip`. -/
theorem comUnitary_useq {dim : Nat} {a b : BaseCom dim} {ua ub : BaseUCom dim}
    (ha : comUnitary a = some ua) (hb : comUnitary b = some ub) :
    comUnitary (Com.useq a b) = some (UCom.seq ua ub) := by
  show (match comUnitary a, comUnitary b with
        | some x, some y => some (UCom.seq x y)
        | _, _ => none) = _
  rw [ha, hb]

/-- …and the converse: if the composite extracts, both halves did. -/
theorem comUnitary_useq_inv {dim : Nat} {a b : BaseCom dim} {u : BaseUCom dim}
    (h : comUnitary (Com.useq a b) = some u) :
    ∃ ua ub, comUnitary a = some ua ∧ comUnitary b = some ub ∧ u = UCom.seq ua ub := by
  have h' : (match comUnitary a, comUnitary b with
             | some x, some y => some (UCom.seq x y)
             | _, _ => none) = some u := h
  cases ha : comUnitary a with
  | none => rw [ha] at h'; exact absurd h' (by simp)
  | some ua =>
    cases hb : comUnitary b with
    | none => rw [ha, hb] at h'; exact absurd h' (by simp)
    | some ub =>
      rw [ha, hb] at h'
      exact ⟨ua, ub, rfl, rfl, (Option.some.inj h').symm⟩

/-! ### §1.2 …AND THE MERGE WITH THE OTHER EXTRACTOR

The tree already had a SECOND `BaseCom → BaseUCom` map, `flattenU`, total and guarded by a separate
`measFreeB`. Two extractors with no theorem between them is exactly the shape the norm exists to
prevent, so the merge is proved before anything is built on top. -/

/-- **★★★★★ THE TWO EXTRACTORS ARE ONE FUNCTION.** `comUnitary` succeeds exactly on the fragment
`flattenU` is guarded to, and returns exactly `flattenU`'s value there.

⇒ `comUnitary`'s `Option` IS `measFreeB`, and its value IS `flattenU`. No third extractor can
disagree with either without disagreeing with this equivalence. -/
theorem comUnitary_eq_some_iff {dim : Nat} :
    ∀ (C : BaseCom dim) (u : BaseUCom dim),
      comUnitary C = some u ↔ (measFreeB C = true ∧ u = flattenU C) := by
  intro C
  induction C with
  | cskip =>
      intro u
      constructor
      · intro h; exact ⟨rfl, (Option.some.inj h).symm⟩
      · intro h; rw [h.2]; rfl
  | embedU v =>
      intro u
      constructor
      · intro h; exact ⟨rfl, (Option.some.inj h).symm⟩
      · intro h; rw [h.2]; rfl
  | useq a b iha ihb =>
      intro u
      constructor
      · intro h
        obtain ⟨ua, ub, ha, hb, rfl⟩ := comUnitary_useq_inv h
        obtain ⟨hma, hva⟩ := (iha ua).mp ha
        obtain ⟨hmb, hvb⟩ := (ihb ub).mp hb
        refine ⟨by simp [measFreeB, hma, hmb], ?_⟩
        show UCom.seq ua ub = UCom.seq (flattenU a) (flattenU b)
        rw [hva, hvb]
      · intro h
        have hm : measFreeB a = true ∧ measFreeB b = true := by
          have := h.1
          simp only [measFreeB, Bool.and_eq_true] at this
          exact this
        have ha := (iha (flattenU a)).mpr ⟨hm.1, rfl⟩
        have hb := (ihb (flattenU b)).mpr ⟨hm.2, rfl⟩
        rw [h.2]
        exact comUnitary_useq ha hb
  | meas n c₁ c₂ _ _ =>
      intro u
      constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd h.1 (by simp [measFreeB])

/-- **THE DECIDABLE SIDE CONDITION.** Extraction succeeds exactly on the `measFreeB` fragment — so
a caller can DISCHARGE "is this unitary?" rather than assume it. -/
theorem comUnitary_isSome_iff {dim : Nat} (C : BaseCom dim) :
    (comUnitary C).isSome = measFreeB C := by
  cases h : comUnitary C with
  | some u =>
      simp only [Option.isSome_some]
      exact ((comUnitary_eq_some_iff C u).mp h).1.symm
  | none =>
      simp only [Option.isSome_none]
      cases hm : measFreeB C with
      | false => rfl
      | true =>
        have := (comUnitary_eq_some_iff C (flattenU C)).mpr ⟨hm, rfl⟩
        rw [h] at this
        exact absurd this (by simp)

/-- The form a consumer wants: a Boolean check in, a NAMED unitary out. -/
theorem comUnitary_of_measFreeB {dim : Nat} (C : BaseCom dim) (h : measFreeB C = true) :
    comUnitary C = some (flattenU C) :=
  (comUnitary_eq_some_iff C (flattenU C)).mpr ⟨h, rfl⟩

/-! ## §2. ★★★★★★ ADEQUACY — density agrees with unitary ON PURE STATES

This is the point of the whole module. §2 mentions no `Circ` and no lowering; it is a fact about
the target IR alone. -/

/-- **★★★★★★ THE ADEQUACY THEOREM.** On a measurement-free `BaseCom`, the DENSITY channel of the
program is the UNITARY acting on the ket — at ∀ vector, not just at basis states.

    c_eval C (v vᴴ) = (u v) (u v)ᴴ

⇒ "this program is unitary" is now a statement whose right-hand side is a MATRIX PRODUCT. Nothing
in it mentions a density operator, so a Layer-2 fact proved about `uc_eval u` transfers verbatim.

REUSE: this is `c_eval_of_comUnitary` (the superoperator form, already proved in
`SignedCircBridge.lean:67` by induction) composed with the conjugation step of
`CircTwoRailBridge.c_eval_embedU_pureOf`. No new induction. -/
theorem c_eval_pure_of_comUnitary {dim : Nat} (hd : 0 < dim) (C : BaseCom dim) (u : BaseUCom dim)
    (h : comUnitary C = some u) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval C (v * vᴴ) = (uc_eval u * v) * (uc_eval u * v)ᴴ := by
  rw [c_eval_of_comUnitary hd C u h, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **THE BASIS-STATE FORM** — the shape the lane names, with `pureOf` the repo's own
`|f⟩⟨f|` (`CircTwoRailBridge.lean:66`). -/
theorem c_eval_pureOf_of_comUnitary {dim : Nat} (hd : 0 < dim) (C : BaseCom dim)
    (u : BaseUCom dim) (h : comUnitary C = some u) (f : Nat → Bool) :
    c_eval C (pureOf dim f)
      = (uc_eval u * f_to_vec dim f) * (uc_eval u * f_to_vec dim f)ᴴ :=
  c_eval_pure_of_comUnitary hd C u h (f_to_vec dim f)

/-- **BASIS IN, BASIS OUT.** When the unitary happens to map a basis state to a basis state — the
reversible-arithmetic case — the channel maps `pureOf` to `pureOf`, with the label following.

REUSE: `CircTwoRailBridge.c_eval_embedU_pureOf` is exactly this for a single `Com.embedU`; §1's
extraction is what carries it to an arbitrary measurement-free command. -/
theorem c_eval_pureOf_label {dim : Nat} (hd : 0 < dim) (C : BaseCom dim) (u : BaseUCom dim)
    (h : comUnitary C = some u) (f f' : Nat → Bool)
    (hu : uc_eval u * f_to_vec dim f = f_to_vec dim f') :
    c_eval C (pureOf dim f) = pureOf dim f' := by
  rw [c_eval_pureOf_of_comUnitary hd C u h f, hu]
  rfl

/-! ## §3. ★★★★★ THE ONE-CALL ENTRY POINT — elab, lower, extract

`Circ` reappears here and nowhere earlier. This section is the COMPOSITION of §1-§2 with the two
shipped arrows of the canonical path, and it introduces no third one. -/

/-- **★★★★★ THE CANONICAL PATH, IN ONE CALL.**  `elab → lower → extract`:

    circUnitary? dim c  =  comUnitary (toBaseCom (elabAt … c))

Five of the seven arguments are Lean DEFAULTS, so the common case is `circUnitary? dim c` and an
override is by name — `circUnitary? dim c (env := [("n", n)])`.

★ `fuel := depth c` is the design decision. `Elab.elab_saturates` proves any fuel at or above
`depth c` gives the identical elaborate for a call-free program, so the default is provably
sufficient (`circUnitary?_fuel_saturates`) — and fuel is the one knob whose wrong value fails
SILENTLY (`elab_fuel_zero`: at fuel 0 elaboration is the identity). Programs containing `.call`
must raise it by hand; no measure of the syntax can bound a recursive gadget environment. -/
noncomputable def circUnitary? (dim : Nat) (c : Circ)
    (env : VarEnv := []) (off : Nat := 0)
    (genv : GadgetEnv := []) (aenv : ArrEnv := [])
    (fuel : Nat := depth c) : Option (BaseUCom dim) :=
  ((elabAt genv aenv fuel env c).toBaseCom aenv dim env off).bind comUnitary

/-- The unfolding, named — so a proof never has to `unfold`. -/
theorem circUnitary?_eq (dim : Nat) (c : Circ) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) :
    circUnitary? dim c env off genv aenv fuel
      = ((elabAt genv aenv fuel env c).toBaseCom aenv dim env off).bind comUnitary := rfl

/-- **★★★★★★ THE ENTRY POINT IS ADEQUATE.** One hypothesis — the one-call extraction succeeded —
and out come BOTH halves: the lowering is total at that point, and its density channel is
conjugation by `u`, on kets.

⚠ The conclusion names the LOWERING, not only `u`. A version whose conclusion mentioned only `u`
would carry the `Circ` decoratively; `SignedCircBridge` records that as the shape its own first
draft had, and it is the "prose two layers above the Lean" failure. -/
theorem circUnitary?_sound {dim : Nat} (hd : 0 < dim) (c : Circ) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (u : BaseUCom dim)
    (h : circUnitary? dim c env off genv aenv fuel = some u) :
    ∃ C : BaseCom dim, (elabAt genv aenv fuel env c).toBaseCom aenv dim env off = some C
      ∧ (∀ ρ : DensityMat dim, c_eval C ρ = uc_eval u * ρ * (uc_eval u)ᴴ)
      ∧ (∀ v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          c_eval C (v * vᴴ) = (uc_eval u * v) * (uc_eval u * v)ᴴ) := by
  rw [circUnitary?_eq] at h
  cases hC : (elabAt genv aenv fuel env c).toBaseCom aenv dim env off with
  | none => rw [hC] at h; exact absurd h (by simp)
  | some C =>
    rw [hC] at h
    exact ⟨C, rfl, c_eval_of_comUnitary hd C u h,
      fun v => c_eval_pure_of_comUnitary hd C u h v⟩

/-- **THE BASIS-STATE COROLLARY** — the form a caller with an arithmetic value theorem wants. -/
theorem circUnitary?_pureOf {dim : Nat} (hd : 0 < dim) (c : Circ) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat) (u : BaseUCom dim)
    (h : circUnitary? dim c env off genv aenv fuel = some u) (f f' : Nat → Bool)
    (hu : uc_eval u * f_to_vec dim f = f_to_vec dim f') :
    ∃ C : BaseCom dim, (elabAt genv aenv fuel env c).toBaseCom aenv dim env off = some C
      ∧ c_eval C (pureOf dim f) = pureOf dim f' := by
  rw [circUnitary?_eq] at h
  cases hC : (elabAt genv aenv fuel env c).toBaseCom aenv dim env off with
  | none => rw [hC] at h; exact absurd h (by simp)
  | some C =>
    rw [hC] at h
    exact ⟨C, rfl, c_eval_pureOf_label hd C u h f f' hu⟩

/-- **★ THE DEFAULT FUEL IS ENOUGH.** For a call-free program, `circUnitary?`'s default
`fuel := depth c` agrees with EVERY larger fuel — so the one knob a caller can silently get wrong
has a correct default, and raising it is provably a no-op.

REUSE: `Elab.elab_saturates`, unchanged. -/
theorem circUnitary?_fuel_saturates {dim : Nat} (c : Circ) (hc : c.hasCall = false)
    (env : VarEnv) (off : Nat) (genv : GadgetEnv) (aenv : ArrEnv)
    (n : Nat) (hn : depth c ≤ n) :
    circUnitary? dim c env off genv aenv n = circUnitary? dim c env off genv aenv (depth c) := by
  rw [circUnitary?_eq, circUnitary?_eq, elab_saturates genv aenv c hc (depth c) n (le_refl _) hn]

/-- **★ …AND THE DEFAULT FUEL REACHES GROUND.** Saturation alone would only say the default is
self-consistent. This says it is CORRECT: for a call-free program, `fuel := depth c` elaborates all
the way — no `call` / `ite` / `forRange*` / `inv` node survives and every index is a literal — so a
caller who never touches the fuel argument still gets a fully elaborated program.

REUSE: `Elab.ground_of_elab`, unchanged. -/
theorem circUnitary?_default_fuel_grounds (c : Circ) (hc : c.hasCall = false)
    (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv) :
    isGround (elabAt genv aenv (depth c) env c) = true :=
  ground_of_elab genv aenv c hc (depth c) (le_refl _) env

/-! ## §4. SYNTAX ⇒ UNITARY — answering "is it unitary?" from the source

§3 is only pleasant if the caller can SEE that extraction will succeed. `unitaryFrag` is the
read-off, and §4 proves it suffices. -/

/-- The unitary fragment of the language: no `.measure`, no `.cif`, anywhere.

⚠ `.cif` is EXCLUDED and that is the whole content of this definition. `Circ.toBaseCom` lowers
`.cif c b` to `Com.meas (off + c) b' cskip` (`GateLangLower.lean:80-83`), so a `cif` is a
measurement in the target however "classical" it looks in the source. The costing predicate
`GE2021.IdealQFT.Cost.measFree` accepts `.cif` — correctly, for costing — and is therefore NOT
reusable here; see `unitaryFrag_stricter_than_cost_measFree` (§6). -/
def unitaryFrag : Circ → Bool
  | .measure _ _ => false
  | .cif _ _ => false
  -- ★ a record parity lowers to `Com.meas` on each selected record: a measurement, like `cif`.
  | .cifPar _ _ _ _ _ => false
  | .ctrl _ b | .embed _ b => unitaryFrag b
  | .ite _ a b | .seq a b => unitaryFrag a && unitaryFrag b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => unitaryFrag b
  | _ => true

/-- Once the accumulating fold has failed it stays failed — the `Option` analogue of
`CircTwoRailBridge.toGate_fold_none`, which the `Gate` rail needed for exactly this reason. -/
private theorem foldl_useq_none {dim : Nat} (cell : Nat → Option (BaseCom dim)) :
    ∀ (l : List Nat) (C : BaseCom dim),
      l.foldl (fun a k => match a, cell k with
                          | some x, some y => some (Com.useq x y)
                          | _, _ => none) none ≠ some C := by
  intro l
  induction l with
  | nil => intro C h; exact absurd h (by simp)
  | cons k ks ih => intro C; exact ih C

/-- The accumulating `useq` fold that `toBaseCom` emits for `forRange` / `forRangeDown` preserves
measurement-freedom.

★ The accumulator is a `BaseCom`, not an `Option (BaseCom)`: the fold seeds at `some Com.cskip` and
`foldl_useq_none` disposes of the failed branch, so the invariant never has to be carried under an
`Option`. -/
private theorem measFreeB_foldl {dim : Nat} (cell : Nat → Option (BaseCom dim))
    (hcell : ∀ k C, cell k = some C → measFreeB C = true) :
    ∀ (l : List Nat) (a : BaseCom dim), measFreeB a = true →
      ∀ C : BaseCom dim,
        l.foldl (fun acc k => match acc, cell k with
                              | some x, some y => some (Com.useq x y)
                              | _, _ => none) (some a) = some C →
        measFreeB C = true := by
  intro l
  induction l with
  | nil => intro a ha C h; rw [← Option.some.inj h]; exact ha
  | cons k ks ih =>
      intro a ha C h
      cases hc : cell k with
      | none =>
          simp only [List.foldl_cons, hc] at h
          exact absurd h (foldl_useq_none cell ks C)
      | some y =>
          simp only [List.foldl_cons, hc] at h
          exact ih (Com.useq a y) (by simp [measFreeB, ha, hcell k y hc]) C h

/-- The head-first `foldr` shape that `toBaseCom` emits for `forRangeH`. -/
private theorem measFreeB_foldr {dim : Nat} (cell : Nat → Option (BaseCom dim))
    (hcell : ∀ k C, cell k = some C → measFreeB C = true) :
    ∀ (l : List Nat) (C : BaseCom dim),
      l.foldr (fun k a => match cell k, a with
                          | some x, some y => some (Com.useq x y)
                          | _, _ => none) (some Com.cskip) = some C →
      measFreeB C = true := by
  intro l
  induction l with
  | nil => intro C h; rw [← Option.some.inj h]; rfl
  | cons k ks ih =>
      intro C h
      cases hc : cell k with
      | none => rw [List.foldr_cons, hc] at h; exact absurd h (by cases (ks.foldr _ _) <;> simp)
      | some x =>
        cases hr : ks.foldr (fun k a => match cell k, a with
                                        | some x, some y => some (Com.useq x y)
                                        | _, _ => none) (some Com.cskip) with
        | none => rw [List.foldr_cons, hc, hr] at h; exact absurd h (by simp)
        | some y =>
          rw [List.foldr_cons, hc, hr] at h
          have : C = Com.useq x y := (Option.some.inj h).symm
          subst this
          simp [measFreeB, hcell k x hc, ih y hr]

/-- **`Com.control?` never emits a measurement** — its arms emit `cskip` / `embedU` / `useq`
only and REFUSE `Com.meas`, so the compiled control of ANY input is measurement-free.  (The
`.ctrl`-arm half of `measFreeB_ctrl` below, exposed because the exercises consume it too.) -/
theorem measFreeB_control? {dim : Nat} (c : Nat) :
    ∀ (C C' : BaseCom dim), Com.control? c C = some C' → measFreeB C' = true := by
  intro C
  induction C with
  | cskip => intro C' h; rw [← Option.some.inj h]; rfl
  | embedU u =>
      intro C' h
      by_cases hm : c ∈ u.support
      · rw [Com.control?_embedU_of_mem c u hm] at h; exact absurd h (by simp)
      · rw [Com.control?_embedU_of_not_mem c u hm] at h
        rw [← Option.some.inj h]; rfl
  | useq a b iha ihb =>
      intro C' h
      obtain ⟨a', b', ha, hb, rfl⟩ := Com.control?_useq_inv c h
      simp [measFreeB, iha a' ha, ihb b' hb]
  | meas n a b _ _ => intro C' h; exact absurd h (by simp)

/-- **A LOWERED `ctrl` IS MEASUREMENT-FREE, whatever its body is** — the controlled-phase arm
emits a literal `Com.embedU` (`GateLangLower.lean:101-110`), and the general arm emits the
image of `Com.control?`, which never contains a `Com.meas` (`measFreeB_control?` above; the
arm REFUSES a measured body rather than controlling it).

The proof is one uniform script under `cases b`: unfold the arm, split every `match` the arm
contains, and every leaf is a literal `Com.embedU`, a `Com.control?` success (closed by
`measFreeB_control?`), or a `none` that contradicts `hC`. -/
private theorem measFreeB_ctrl {dim : Nat} (aenv : ArrEnv) (q : GExpr) (b : Circ)
    (env : VarEnv) (off : Nat) (C : BaseCom dim)
    (hC : (Circ.ctrl q b).toBaseCom aenv dim env off = some C) : measFreeB C = true := by
  cases b <;>
    (try simp only [Circ.toBaseCom] at hC) <;>
    (repeat' split at hC) <;>
    first
      | (rw [← Option.some.inj hC]; rfl)
      | (exact measFreeB_control? _ _ _ hC)
      | simp at hC

/-- **★★★★★ THE SYNTACTIC CONDITION SUFFICES.** A `Circ` in the unitary fragment that lowers at all
lowers to a MEASUREMENT-FREE command — at ∀ environment, ∀ offset, ∀ width.

The induction follows `Circ.toBaseCom` arm for arm; the three loop arms share `measFreeB_foldl` /
`measFreeB_foldr` and the two `ctrl` arms share `measFreeB_ctrl_general`. -/
theorem measFreeB_toBaseCom {dim : Nat} (aenv : ArrEnv) :
    ∀ c : Circ, unitaryFrag c = true →
      ∀ (env : VarEnv) (off : Nat) (C : BaseCom dim),
        c.toBaseCom aenv dim env off = some C → measFreeB C = true := by
  intro c
  induction c with
  | skip => intro _ env off C h; rw [← Option.some.inj h]; rfl
  | X q => intro _ env off C h; rw [← Option.some.inj h]; rfl
  | CX a b => intro _ env off C h; rw [← Option.some.inj h]; rfl
  | CCX a b c => intro _ env off C h; rw [← Option.some.inj h]; rfl
  | H q => intro _ env off C h; rw [← Option.some.inj h]; rfl
  | Rz q k => intro _ env off C h; rw [← Option.some.inj h]; rfl
  | measure q c => intro hf; exact absurd hf (by simp [unitaryFrag])
  | cif c b _ => intro hf; exact absurd hf (by simp [unitaryFrag])
  | cifPar _ _ _ _ _ _ => intro hf; exact absurd hf (by simp [unitaryFrag])
  | prim n args => intro _ env off C h; exact absurd h (by simp [Circ.toBaseCom])
  | call n args => intro _ env off C h; exact absurd h (by simp [Circ.toBaseCom])
  | ctrl q b _ => intro _ env off C h; exact measFreeB_ctrl aenv q b env off C h
  | embed o b ih =>
      intro hf env off C h
      exact ih hf env (off + o.eval env aenv) C h
  | ite p a b iha ihb =>
      intro hf env off C h
      have hf' := Bool.and_eq_true_iff.mp hf
      have hsplit : (Circ.ite p a b).toBaseCom aenv dim env off
          = if p.eval env aenv then a.toBaseCom aenv dim env off
            else b.toBaseCom aenv dim env off := rfl
      rw [hsplit] at h
      by_cases hp : p.eval env aenv = true
      · rw [if_pos hp] at h; exact iha hf'.1 env off C h
      · simp only [Bool.not_eq_true] at hp
        rw [hp] at h
        simp only [Bool.false_eq_true, if_false] at h
        exact ihb hf'.2 env off C h
  | seq a b iha ihb =>
      intro hf env off C h
      have hf' := Bool.and_eq_true_iff.mp hf
      have hsplit : (Circ.seq a b).toBaseCom aenv dim env off
          = (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
             | some x, some y => some (Com.useq x y)
             | _, _ => none) := rfl
      rw [hsplit] at h
      cases ha : a.toBaseCom aenv dim env off with
      | none => rw [ha] at h; exact absurd h (by simp)
      | some x =>
        cases hb : b.toBaseCom aenv dim env off with
        | none => rw [ha, hb] at h; exact absurd h (by simp)
        | some y =>
          rw [ha, hb] at h
          rw [← Option.some.inj h]
          simp [measFreeB, iha hf'.1 env off x ha, ihb hf'.2 env off y hb]
  | forRange v lo hi b ih =>
      intro hf env off C h
      exact measFreeB_foldl
        (fun k => b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off)
        (fun k Ck hk => ih hf _ off Ck hk)
        (List.range (hi.eval env aenv - lo.eval env aenv)) Com.cskip rfl C h
  | forRangeH v lo hi b ih =>
      intro hf env off C h
      exact measFreeB_foldr
        (fun k => b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off)
        (fun k Ck hk => ih hf _ off Ck hk)
        (List.range (hi.eval env aenv - lo.eval env aenv)) C h
  | forRangeDown v hi b ih =>
      intro hf env off C h
      exact measFreeB_foldl
        (fun k => b.toBaseCom aenv dim ((v, k) :: env) off)
        (fun k Ck hk => ih hf _ off Ck hk)
        ((List.range (hi.eval env aenv)).reverse) Com.cskip rfl C h

/-- **★★★★ THE CONVENIENCE THEOREM.** A fragment check on the ELABORATED circuit plus a successful
lowering give a NAMED unitary out of the one-call entry point. -/
theorem circUnitary?_isSome_of_unitaryFrag {dim : Nat} (c : Circ) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (hf : unitaryFrag (elabAt genv aenv fuel env c) = true)
    (C : BaseCom dim) (hC : (elabAt genv aenv fuel env c).toBaseCom aenv dim env off = some C) :
    circUnitary? dim c env off genv aenv fuel = some (flattenU C) := by
  rw [circUnitary?_eq, hC, Option.bind_some]
  exact comUnitary_of_measFreeB C (measFreeB_toBaseCom aenv _ hf env off C hC)

/-! ### §4.1 ELABORATION PRESERVES THE FRAGMENT — so the check is on the SOURCE

Without §4.1 the theorem above asks a caller to inspect `elabAt genv aenv fuel env c`, which at an
abstract trip count is a fold that does not compute. That is not a check anyone can perform, and an
entry point whose side condition cannot be discharged is an entry point people route around. -/

/-- `unitaryFrag` reads only the CONSTRUCTOR SHAPE, and `substE` is shape-preserving — so
substitution cannot move a circuit into or out of the fragment. (Same statement, same proof shape,
as `Elab.depth_substE`.) -/
theorem unitaryFrag_substE : ∀ (c : Circ) (σ : List (String × GExpr)),
    unitaryFrag (c.substE σ) = unitaryFrag c := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ =>
      intro σ; rfl
  | cif _ b _ => intro σ; rfl
  | cifPar _ _ _ _ b _ => intro σ; rfl
  | ctrl _ b ih => intro σ; simp only [Circ.substE, unitaryFrag, ih]
  | embed _ b ih => intro σ; simp only [Circ.substE, unitaryFrag, ih]
  | ite _ a b iha ihb => intro σ; simp only [Circ.substE, unitaryFrag, iha, ihb]
  | seq a b iha ihb => intro σ; simp only [Circ.substE, unitaryFrag, iha, ihb]
  | forRange _ _ _ b ih => intro σ; simp only [Circ.substE, unitaryFrag, ih]
  | forRangeH _ _ _ b ih => intro σ; simp only [Circ.substE, unitaryFrag, ih]
  | forRangeDown _ _ b ih => intro σ; simp only [Circ.substE, unitaryFrag, ih]

/-- **REVERSAL STAYS IN THE FRAGMENT.** Needed for the `.inv` arm of elaboration, which is
elaborate-then-`Circ.reverse`; the loop arms of `reverse` re-index the body with `substE`, which is
why the previous lemma comes first. -/
theorem unitaryFrag_reverse : ∀ c : Circ, unitaryFrag c = true → unitaryFrag c.reverse = true := by
  intro c
  induction c with
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | prim _ _ | call _ _ => intro h; exact h
  | measure _ _ => intro h; exact absurd h (by simp [unitaryFrag])
  | cif _ _ _ => intro h; exact absurd h (by simp [unitaryFrag])
  | cifPar _ _ _ _ _ _ => intro h; exact absurd h (by simp [unitaryFrag])
  | ctrl _ b ih => intro h; exact ih h
  | embed _ b ih => intro h; exact ih h
  | ite _ a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true_iff.mp h
      simp only [Circ.reverse, unitaryFrag, iha h'.1, ihb h'.2, Bool.and_self]
  | seq a b iha ihb =>
      intro h
      have h' := Bool.and_eq_true_iff.mp h
      simp only [Circ.reverse, unitaryFrag, iha h'.1, ihb h'.2, Bool.and_self]
  | forRange _ _ _ b ih =>
      intro h; simp only [Circ.reverse, unitaryFrag, unitaryFrag_substE, ih h]
  | forRangeH _ _ _ b ih =>
      intro h; simp only [Circ.reverse, unitaryFrag, unitaryFrag_substE, ih h]
  | forRangeDown _ _ b ih => intro h; exact ih h

/-- The accumulating unrolled shape stays in the fragment (`forRange`, and `forRangeDown` via
`downFrom`). -/
private theorem unitaryFrag_foldl_seq (g : Nat → Circ) (hg : ∀ k, unitaryFrag (g k) = true) :
    ∀ (l : List Nat) (init : Circ), unitaryFrag init = true →
      unitaryFrag (l.foldl (fun acc k => Circ.seq acc (g k)) init) = true := by
  intro l
  induction l with
  | nil => intro init h; exact h
  | cons k ks ih =>
      intro init h
      exact ih (Circ.seq init (g k)) (by simp [unitaryFrag, h, hg k])

/-- …and the head-first shape (`forRangeH`). -/
private theorem unitaryFrag_foldr_seq (g : Nat → Circ) (hg : ∀ k, unitaryFrag (g k) = true) :
    ∀ l : List Nat,
      unitaryFrag (l.foldr (fun k acc => Circ.seq (g k) acc) Circ.skip) = true := by
  intro l
  induction l with
  | nil => rfl
  | cons k ks ih => simp [unitaryFrag, hg k, ih]

/-- **★ PLACEMENT PRESERVES THE UNITARY FRAGMENT.**  `Circ.place` moves WIRES; it never introduces
a `.measure` or a `.cif`.  ∀ body, ∀ map, ∀ result.

⚠ This lemma is not decoration and it did not exist before the placement field did.  A call with a
non-identity map inlines its PLACED body (`Elab.elab_call_placed`), so the `.call` arm of
`unitaryFrag_elabAt` below has a branch whose subject is `Circ.place m (callee body)` — and without
this the arm would have to assume exactly what it is proving.  The `prim` and `table`-refusal arms
of `place` return `none` and so are discharged by the hypothesis, not by a catch-all. -/
theorem unitaryFrag_place : ∀ (b : Circ) (m : MapExpr) (b' : Circ),
    Circ.place m b = some b' → unitaryFrag b = true → unitaryFrag b' = true := by
  intro b
  induction b with
  | skip => intro m b' hp _; cases Option.some.inj hp; rfl
  | X q => intro m b' hp _
           cases hq : m.apply q with
           | none => rw [Circ.place, hq] at hp; exact absurd hp (by simp)
           | some q' => rw [Circ.place, hq] at hp; cases Option.some.inj hp; rfl
  | H q => intro m b' hp _
           cases hq : m.apply q with
           | none => rw [Circ.place, hq] at hp; exact absurd hp (by simp)
           | some q' => rw [Circ.place, hq] at hp; cases Option.some.inj hp; rfl
  | CX a c => intro m b' hp _
              cases h1 : m.apply a <;> cases h2 : m.apply c <;>
                simp_all [Circ.place, unitaryFrag] <;> subst hp <;> rfl
  | CCX a c d => intro m b' hp _
                 cases h1 : m.apply a <;> cases h2 : m.apply c <;> cases h3 : m.apply d <;>
                   simp_all [Circ.place, unitaryFrag] <;> subst hp <;> rfl
  | Rz q k => intro m b' hp _
              cases hq : m.apply q with
              | none => rw [Circ.place, hq] at hp; exact absurd hp (by simp)
              | some q' => rw [Circ.place, hq] at hp; cases Option.some.inj hp; rfl
  -- ★ REFUSED BY HYPOTHESIS, NOT BY A CATCH-ALL: a measured body is outside the fragment already.
  | measure _ _ => intro _ _ _ h; exact absurd h (by simp [unitaryFrag])
  | cif _ _ _ => intro _ _ _ h; exact absurd h (by simp [unitaryFrag])
  | cifPar _ _ _ _ _ _ => intro _ _ _ h; exact absurd h (by simp [unitaryFrag])
  -- ★ `place` REFUSES `prim` (`GateLang.lean:666`), so there is no result to constrain.
  | prim _ _ => intro _ _ hp _; exact absurd hp (by simp [Circ.place])
  | call n args p =>
      intro m b' hp _
      cases hc : m.comp p with
      | none => rw [Circ.place, hc] at hp; exact absurd hp (by simp)
      | some p' => rw [Circ.place, hc] at hp; cases Option.some.inj hp; rfl
  | ctrl c bd ih =>
      intro m b' hp hu
      have hu' : unitaryFrag bd = true := by simpa [unitaryFrag] using hu
      cases h1 : m.apply c with
      | none => simp [Circ.place, h1] at hp
      | some c' =>
          cases hb : Circ.place m bd with
          | none => simp [Circ.place, h1, hb] at hp
          | some bd' =>
              simp only [Circ.place, h1, hb, Option.some.injEq] at hp
              subst hp
              simpa [unitaryFrag] using ih m bd' hb hu'
  | embed o bd ih =>
      intro m b' hp hu
      cases hc : m.comp (MapExpr.shift o) with
      | none => rw [Circ.place, hc] at hp; exact absurd hp (by simp)
      | some m' =>
          rw [Circ.place, hc] at hp
          exact ih m' _ hp (by simpa [unitaryFrag] using hu)
  | ite p a c iha ihc =>
      intro m b' hp hu
      have hu' := Bool.and_eq_true_iff.mp hu
      cases ha : Circ.place m a with
      | none => simp [Circ.place, ha] at hp
      | some a' =>
          cases hc : Circ.place m c with
          | none => simp [Circ.place, ha, hc] at hp
          | some c' =>
              simp only [Circ.place, ha, hc, Option.some.injEq] at hp
              subst hp
              exact Bool.and_eq_true_iff.mpr ⟨iha m a' ha hu'.1, ihc m c' hc hu'.2⟩
  | seq a c iha ihc =>
      intro m b' hp hu
      have hu' := Bool.and_eq_true_iff.mp hu
      cases ha : Circ.place m a with
      | none => simp [Circ.place, ha] at hp
      | some a' =>
          cases hc : Circ.place m c with
          | none => simp [Circ.place, ha, hc] at hp
          | some c' =>
              simp only [Circ.place, ha, hc, Option.some.injEq] at hp
              subst hp
              exact Bool.and_eq_true_iff.mpr ⟨iha m a' ha hu'.1, ihc m c' hc hu'.2⟩
  | forRange v lo hi bd ih =>
      intro m b' hp hu
      cases hb : Circ.place m bd with
      | none => rw [Circ.place, hb] at hp; exact absurd hp (by simp)
      | some bd' =>
          rw [Circ.place, hb] at hp
          cases Option.some.inj hp
          exact ih m bd' hb (by simpa [unitaryFrag] using hu)
  | forRangeH v lo hi bd ih =>
      intro m b' hp hu
      cases hb : Circ.place m bd with
      | none => rw [Circ.place, hb] at hp; exact absurd hp (by simp)
      | some bd' =>
          rw [Circ.place, hb] at hp
          cases Option.some.inj hp
          exact ih m bd' hb (by simpa [unitaryFrag] using hu)
  | forRangeDown v hi bd ih =>
      intro m b' hp hu
      cases hb : Circ.place m bd with
      | none => rw [Circ.place, hb] at hp; exact absurd hp (by simp)
      | some bd' =>
          rw [Circ.place, hb] at hp
          cases Option.some.inj hp
          exact ih m bd' hb (by simpa [unitaryFrag] using hu)

/-- **★★★★★ ELABORATION PRESERVES THE UNITARY FRAGMENT.** If the SOURCE has no `.measure` and no
`.cif`, and no gadget in the environment does either, then neither does the elaborate — at ∀ fuel,
∀ environment.

⚠ The `hgenv` hypothesis is load-bearing and is not decoration: `.call` inlines a gadget BODY, and
a body containing a `cif` would carry a measurement into an otherwise measurement-free program.
Elaboration is the only place in the pipeline where that can happen. -/
theorem unitaryFrag_elabAt (genv : GadgetEnv) (aenv : ArrEnv)
    (hgenv : ∀ d ∈ genv, unitaryFrag d.body = true) :
    ∀ (fuel : Nat) (env : VarEnv) (c : Circ), unitaryFrag c = true →
      unitaryFrag (elabAt genv aenv fuel env c) = true := by
  intro fuel
  induction fuel with
  | zero => intro env c h; rw [elab_fuel_zero]; exact h
  | succ f ihf =>
      intro env c h
      cases c with
      | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | prim _ _ => rfl
      | measure _ _ => exact absurd h (by simp [unitaryFrag])
      | cif _ _ => exact absurd h (by simp [unitaryFrag])
      | cifPar _ _ _ _ _ => exact absurd h (by simp [unitaryFrag])
      | call n args m =>
          -- ⚠ THE DIRECTION SPLITS THIS ARM since 2026-08-17.  A call whose name `isRev` inlines
          -- the FORWARD gadget and reverses the elaborated result, so the fragment must survive
          -- reversal — which is exactly `unitaryFrag_reverse`, already in this file for the `.inv`
          -- arm it was written for.
          by_cases hrv : isRev n
          · show unitaryFrag (Circ.instantiate genv aenv _ env (Circ.call n args m)) = true
            simp only [Circ.instantiate, hrv, if_true]
            cases hfind : genv.find (dropRev n) with
            | none => simp only [hfind]; rfl
            | some d =>
                simp only [hfind]
                refine unitaryFrag_reverse _ (ihf env _ ?_)
                have hbody : unitaryFrag
                    (d.body.substE (d.params.zip
                      (args.map (fun e => GExpr.lit (e.eval env aenv))))) = true := by
                  rw [unitaryFrag_substE]; exact hgenv d (List.mem_of_find?_eq_some hfind)
                by_cases hm : m.isId = true
                · simpa [hm] using hbody
                · simp only [hm, Bool.false_eq_true, if_false]
                  cases hpl : Circ.place (m.freeze env aenv) (d.body.substE (d.params.zip
                      (args.map (fun e => GExpr.lit (e.eval env aenv))))) with
                  | none => rfl
                  | some b' => simpa using unitaryFrag_place _ (m.freeze env aenv) b' hpl hbody
          cases hfind : genv.find n with
          | none =>
              rw [elab_call_unknown genv aenv f env (by simpa [hrv] using hfind) args m]; rfl
          | some d =>
              -- ⚠ THE PLACEMENT SPLITS THIS ARM.  At the identity the callee body is inlined as
              -- written; at a real map the PLACED body is (`unitaryFrag_place`); and when `place`
              -- refuses, `GateLang.lean:1528` hands back the un-inlined call, which is in the
              -- fragment because `unitaryFrag`'s catch-all says a `call` is.
              rw [elab_call genv aenv f env hfind args m (hr := by simpa using hrv)]
              refine ihf env _ ?_
              have hbody : unitaryFrag
                  (d.body.substE (d.params.zip
                    (args.map (fun e => GExpr.lit (e.eval env aenv))))) = true := by
                rw [unitaryFrag_substE]
                exact hgenv d (List.mem_of_find?_eq_some hfind)
              by_cases hm : m.isId = true
              · simpa [hm] using hbody
              · simp only [hm, Bool.false_eq_true, if_false]
                cases hpl : Circ.place (m.freeze env aenv)
                    (d.body.substE (d.params.zip
                      (args.map (fun e => GExpr.lit (e.eval env aenv))))) with
                | none => rfl
                | some b' => simpa using unitaryFrag_place _ (m.freeze env aenv) b' hpl hbody
      | ctrl q b => rw [elab_ctrl]; exact ihf env b h
      | embed o b => rw [elab_embed]; exact ihf env b h
      | ite p a b =>
          have h' := Bool.and_eq_true_iff.mp h
          by_cases hp : p.eval env aenv = true
          · rw [elab_ite_true genv aenv f env hp]; exact ihf env a h'.1
          · simp only [Bool.not_eq_true] at hp
            rw [elab_ite_false genv aenv f env hp]; exact ihf env b h'.2
      | seq a b =>
          have h' := Bool.and_eq_true_iff.mp h
          rw [elab_seq]
          simp [unitaryFrag, ihf env a h'.1, ihf env b h'.2]
      | forRange v lo hi b =>
          rw [elab_forRange]
          exact unitaryFrag_foldl_seq _ (fun k => ihf _ b h) _ Circ.skip rfl
      | forRangeH v lo hi b =>
          rw [elab_forRangeH]
          exact unitaryFrag_foldr_seq _ (fun k => ihf _ b h) _
      | forRangeDown v hi b =>
          rw [elab_forRangeDown]
          exact unitaryFrag_foldl_seq _ (fun k => ihf _ b h) _ Circ.skip rfl

/-- **★★★★★★ THE FORM A CALLER ACTUALLY HAS.** Check the SOURCE circuit and the gadget library;
supply the lowering; receive a NAMED unitary from the one-call entry point.

Every hypothesis is dischargeable: `hc` and `hgenv` are Boolean facts about syntax, and `hC` is the
lowering the caller is proving anyway. -/
theorem circUnitary?_isSome_of_source {dim : Nat} (c : Circ) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (hc : unitaryFrag c = true) (hgenv : ∀ d ∈ genv, unitaryFrag d.body = true)
    (C : BaseCom dim) (hC : (elabAt genv aenv fuel env c).toBaseCom aenv dim env off = some C) :
    circUnitary? dim c env off genv aenv fuel = some (flattenU C) :=
  circUnitary?_isSome_of_unitaryFrag c env off genv aenv fuel
    (unitaryFrag_elabAt genv aenv hgenv fuel env c hc) C hC

/-! ## §5. THE RESOURCE ENTRY POINT — one call from a parametric `Circ` to its cost

Independent of §1-§4: nothing here mentions a state, a matrix or a `BaseCom`. -/

/-- **★★★★★ THE R-SPEC IN ONE CALL.** `circCostSym? c` is the parametric resource cost of `c` as an
EXPRESSION in the program's parameters.

★ `fuel := 0` — the opposite default to §3, and deliberately so. `Circ.costSymN` already walks
loops symbolically (`CostExpr.sum` binds the loop index), so it is stated at the PARAMETRIC term;
elaborating first would unroll the loop at a concrete trip count and destroy exactly the
parametricity an R-spec is made of. At fuel `0`, `elabAt` is the identity (`elab_fuel_zero`), so
the default is "do not elaborate". Raise it only to inline a `.call` or resolve an `.inv`, which
`costSymN` refuses (`CostSym.lean:118-119`). -/
def circCostSym? (c : Circ) (env : VarEnv := []) (genv : GadgetEnv := []) (aenv : ArrEnv := [])
    (fuel : Nat := 0) : Option CostExpr :=
  Circ.costSymN 0 (elabAt genv aenv fuel env c)

/-- At the default fuel the entry point is the shipped symbolic walk, unchanged. -/
theorem circCostSym?_default (c : Circ) (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv) :
    circCostSym? c env genv aenv 0 = Circ.costSym c := rfl

/-- **★★★★★ SOUND AT EVERY ENVIRONMENT.** Whenever the one-call symbolic walk succeeds, evaluating
its expression at ANY environment and ANY array environment gives exactly what the shipped concrete
walk computes there. That ∀-quantifier is what makes an R-spec proved through this entry point
∀-parametric rather than true at one size.

REUSE: `CostSym.costSymN_sound`, unchanged. -/
theorem circCostSym?_sound (c : Circ) (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv)
    (fuel : Nat) (ce : CostExpr) (h : circCostSym? c env genv aenv fuel = some ce) :
    ∀ (env' : VarEnv) (aenv' : ArrEnv),
      Circ.costN? 0 env' aenv' (elabAt genv aenv fuel env c) = some (ce.eval env' aenv') :=
  fun env' aenv' => costSymN_sound aenv' (elabAt genv aenv fuel env c) 0 ce env' h

/-- The `Cost`-valued form, for a caller who wants a number rather than an expression. -/
def circCost? (c : Circ) (env : VarEnv := []) (genv : GadgetEnv := []) (aenv : ArrEnv := [])
    (fuel : Nat := 0) : Option Cost :=
  (circCostSym? c env genv aenv fuel).map (fun ce => ce.eval env aenv)

/-- …and it agrees with the shipped `Circ.cost?` on the elaborated program. -/
theorem circCost?_eq_cost? (c : Circ) (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv)
    (fuel : Nat) (k : Cost) (h : circCost? c env genv aenv fuel = some k) :
    Circ.cost? env aenv (elabAt genv aenv fuel env c) = some k := by
  simp only [circCost?, Option.map_eq_some_iff] at h
  obtain ⟨ce, hce, rfl⟩ := h
  exact circCostSym?_sound c env genv aenv fuel ce hce env aenv

/-! ## §6. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROLS

Every hypothesis above could in principle be unsatisfiable. §6 exhibits them met at ABSTRACT
parameters, and exhibits configurations where each claim is FALSE. -/

/-- ⚠★★ NOT VACUOUS — the entry point SUCCEEDS on a real parametric gadget, at ∀ wire, ∀ width,
∀ environment, ∀ offset. Proved by the rules, not by evaluating a closed term. -/
theorem circUnitary?_H {dim : Nat} (q : GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) :
    circUnitary? dim (Circ.H q) env off genv aenv (f + 1)
      = some (BaseUCom.H (off + q.eval env aenv)) := by
  rw [circUnitary?_eq, elab_H]
  rfl

/-- ⚠★★ …and on a COMPOSITE, so the `useq` rule is exercised and not merely stated. -/
theorem circUnitary?_seq_H {dim : Nat} (q r : GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) :
    circUnitary? dim (Circ.seq (Circ.H q) (Circ.H r)) env off genv aenv (f + 2)
      = some (UCom.seq (BaseUCom.H (off + q.eval env aenv))
                       (BaseUCom.H (off + r.eval env aenv))) := by
  rw [circUnitary?_eq, elab_seq, elab_H, elab_H]
  rfl

/-- ⚠★★★ **ATTRIBUTABLE NEGATIVE CONTROL — the entry point REFUSES A MEASUREMENT.** The whole point
of the `Option` is that a measured program cannot be silently reported as a unitary. -/
theorem circUnitary?_measure_eq_none {dim : Nat} (q c : GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) :
    circUnitary? dim (Circ.measure q c) env off genv aenv (f + 1) = none := by
  rw [circUnitary?_eq, elab_measure]
  rfl

/-- ⚠★★★ …and it refuses a `cif`, which is the case a *costing* predicate would have let through.
This is the separating term for §4's warning. -/
theorem circUnitary?_cif_eq_none {dim : Nat} (c : GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) :
    circUnitary? dim (Circ.cif c (Circ.X (.lit 0))) env off genv aenv (f + 2) = none := by
  rw [circUnitary?_eq, elab_cif, elab_X]
  rfl

/-- ⚠ **THE COSTING PREDICATE, RESTATED VERBATIM AS A CONTROL — DO NOT USE IT FOR ANYTHING.**

This is `FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.Cost.measFree` (`Cost.lean:237-243`) copied
arm for arm. It is NOT imported (that module is in the GE2021 adapter column and this one is not
allowed to depend on it), and it exists here for exactly one purpose: to make
`unitaryFrag_stricter_than_cost_measFree` a theorem about the ACTUAL recursion rather than a
remark. ★ The difference from `unitaryFrag` is the single arm `| .cif _ b => …`, marked below. -/
def cifBlindMeasFree : Circ → Bool
  | .measure _ _ => false
  | .cif _ b => cifBlindMeasFree b            -- ← THE DIFFERING ARM: recurses THROUGH a `cif`
  | .cifPar _ _ _ _ b => cifBlindMeasFree b   -- (and through a record parity, the same way)
  | .ctrl _ b | .embed _ b => cifBlindMeasFree b
  | .ite _ a b | .seq a b => cifBlindMeasFree a && cifBlindMeasFree b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => cifBlindMeasFree b
  | _ => true

/-- ⚠★★★ **THE PREDICATE SEPARATION, AS AN ATTRIBUTABLE THEOREM.** On one and the same term, all
three of the following hold at ∀ classical slot:

  * the costing predicate ACCEPTS it (`cifBlindMeasFree = true`) — correctly, for costing: a `cif`
    tallies no measurement;
  * `unitaryFrag` REJECTS it;
  * and the one-call entry point returns `none`, i.e. the term really does NOT lower to a unitary.

⇒ Reusing the costing predicate as a unitarity check would have asserted that a measured program
was unitary. The rejection is attributable to the `.cif` arm and to nothing else: the body
`Circ.X (.lit 0)` is accepted by both predicates. -/
theorem unitaryFrag_stricter_than_cost_measFree {dim : Nat} (c : GExpr) (env : VarEnv) (off : Nat)
    (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) :
    cifBlindMeasFree (Circ.cif c (Circ.X (.lit 0))) = true
      ∧ unitaryFrag (Circ.cif c (Circ.X (.lit 0))) = false
      ∧ circUnitary? dim (Circ.cif c (Circ.X (.lit 0))) env off genv aenv (f + 2) = none
      ∧ unitaryFrag (Circ.X (.lit 0)) = true ∧ cifBlindMeasFree (Circ.X (.lit 0)) = true :=
  ⟨rfl, rfl, circUnitary?_cif_eq_none c env off genv aenv f, rfl, rfl⟩

/-- ⚠★★ NOT VACUOUS — `unitaryFrag` accepts a real parametric loop, so §4's hypothesis is
satisfiable on the shape every gadget in this development has. -/
theorem unitaryFrag_forRange (v : String) (lo hi : GExpr) (q : GExpr) :
    unitaryFrag (Circ.forRange v lo hi (Circ.H q)) = true := rfl

/-- ⚠★★★ NOT VACUOUS — ALL FOUR hypotheses of `circUnitary?_isSome_of_source` are JOINTLY
satisfiable at abstract parameters (∀ wire expression, ∀ width, ∀ environment, ∀ offset, ∀ fuel).
Without this the source-level theorem could be a true statement about an empty class. -/
theorem circUnitary?_isSome_of_source_inhabited {dim : Nat} (q : GExpr) (env : VarEnv) (off : Nat)
    (aenv : ArrEnv) (f : Nat) :
    circUnitary? dim (Circ.H q) env off [] aenv (f + 1)
      = some (flattenU (Com.embedU (BaseUCom.H (off + q.eval env aenv)) : BaseCom dim)) :=
  circUnitary?_isSome_of_source (Circ.H q) env off [] aenv (f + 1) rfl (by simp) _ rfl

/-- ⚠★★ **THE LOWERING'S OWN REFUSAL IS STILL LIVE.** `unitaryFrag` accepts a `.call` (it contains
no measurement), but `Circ.toBaseCom` refuses it — so §4's `hC` hypothesis is load-bearing and the
entry point returns `none`, not a wrong unitary. -/
theorem circUnitary?_call_eq_none {dim : Nat} (n : String) (args : List GExpr)
    (env : VarEnv) (off : Nat) (genv : GadgetEnv) (aenv : ArrEnv) :
    circUnitary? dim (Circ.call n args MapExpr.idM) env off genv aenv 0 = none := rfl

/-- ⚠★★ **THE RESOURCE ENTRY POINT IS NOT VACUOUS EITHER** — it succeeds on the parametric loop,
with the loop index still BOUND in the result, which is the property that makes it an R-spec rather
than a measurement. -/
theorem circCostSym?_forRange_H (v : String) (lo hi : GExpr) (q : GExpr)
    (env : VarEnv) (genv : GadgetEnv) (aenv : ArrEnv) :
    circCostSym? (Circ.forRange v lo hi (Circ.H q)) env genv aenv 0
      = some (CostExpr.sum v lo hi (CostExpr.lit { cliff := 1 })) := rfl

/-- ⚠★★★ **ATTRIBUTABLE NEGATIVE CONTROL FOR §5** — the resource walk REFUSES an un-inlined call,
so a cost of `0` can never be reported for a gadget whose body was never inlined. -/
theorem circCostSym?_call_eq_none (n : String) (args : List GExpr) (env : VarEnv)
    (genv : GadgetEnv) (aenv : ArrEnv) :
    circCostSym? (Circ.call n args MapExpr.idM) env genv aenv 0 = none := rfl

/-! ## §7. WHAT IS AND IS NOT CLOSED

* **CLOSED.** `Ex1_ParallelH`'s defect **D6** ("the shipped lowering has no unitary-fragment
  target", so every unitary gadget's Layer 2 is forced through density matrices and a bespoke
  induction). `c_eval_hBandCom`'s hand induction and the private `conj_pure` are now instances of
  `comUnitary` + `c_eval_pure_of_comUnitary`; the `n`-ary fusion D6 says Core lacks is
  `c_eval_of_comUnitary`.

* **CLOSED.** The two-extractor split (§1.2). `comUnitary` and `flattenU` are proved to be one
  function on one fragment.

* **NOT CLOSED — depth.** The R-spec of `SPECS.md` asks for gate counts **and DEPTH**, and depth is
  where all the parallelism lives ("parallel H: `n` gates, DEPTH 1"). §5 delivers counts only:
  `Cost` is a five-field tally (`t`, `toff`, `cliff`, `rot`, `meas`) with no layering, and there is
  no `Circ → layers` function in the tree at all. A depth entry point cannot be a wrapper over
  `costSymN`; it needs a schedule, and a schedule needs `Circ.wires` per node plus a
  disjointness/`Nodup` rule. `WiresFootprint.lean` supplies the wire side; the layering does not
  exist. ⇒ **PATH GAP, named, not worked around.**

* **NOT CLOSED — measured programs.** `comUnitary` is `none` at `Com.meas` by design, so §3 says
  nothing about any gadget containing `.measure` or `.cif`. That is the correct split (the refusal
  is what makes the `Option` mean something), but it means the measured column still has no
  one-call entry point. `Ex3_MeasUncompute` routes through `nd_eval` for that reason and this
  module does not change that.

* **NOT CLOSED — `.prim` and recursive gadget environments.** `toBaseCom` refuses `.prim`, and
  `depth` cannot bound the fuel a recursive `GadgetEnv` needs (`Elab.elab_saturates`' own scope
  note), so `circUnitary?`'s default fuel is sufficient only for the call-free fragment. Both are
  pre-existing and both are visible as `none`, never as a wrong answer.

* **NOT CLOSED — the lowering's own totality.** Every §4 theorem still takes `hC`, i.e. the caller
  must prove `toBaseCom … = some C`. `unitaryFrag` does NOT imply the lowering succeeds: the
  general `.ctrl` arm (rewired 2026-08-13 through `Com.control?`, so `CCX`/`H`/`Rz`/loop bodies
  are now IN range) still refuses a body that does not itself lower, a body whose lowering
  carries a measurement, and a control wire inside one of the body's own leaves' supports —
  and `.prim` fails outright. A `Circ → Bool` predicate implying totality of
  `toBaseCom` would be the natural companion to `unitaryFrag`; it does not exist here. Because it
  is missing, `circUnitary?_isSome_of_source`'s conclusion is `some (flattenU C)` rather than
  `(circUnitary? …).isSome` — the caller names the lowered command, which is honest but is one
  obligation more than "check the syntax". -/

end FormalRV.QParam

#verify_clean FormalRV.QParam.comUnitary_useq
#verify_clean FormalRV.QParam.comUnitary_useq_inv
#verify_clean FormalRV.QParam.comUnitary_eq_some_iff
#verify_clean FormalRV.QParam.comUnitary_isSome_iff
#verify_clean FormalRV.QParam.comUnitary_of_measFreeB
#verify_clean FormalRV.QParam.c_eval_pure_of_comUnitary
#verify_clean FormalRV.QParam.c_eval_pureOf_of_comUnitary
#verify_clean FormalRV.QParam.c_eval_pureOf_label
#verify_clean FormalRV.QParam.circUnitary?_eq
#verify_clean FormalRV.QParam.circUnitary?_sound
#verify_clean FormalRV.QParam.circUnitary?_pureOf
#verify_clean FormalRV.QParam.circUnitary?_fuel_saturates
#verify_clean FormalRV.QParam.circUnitary?_default_fuel_grounds
#verify_clean FormalRV.QParam.measFreeB_toBaseCom
#verify_clean FormalRV.QParam.circUnitary?_isSome_of_unitaryFrag
#verify_clean FormalRV.QParam.unitaryFrag_substE
#verify_clean FormalRV.QParam.unitaryFrag_reverse
#verify_clean FormalRV.QParam.unitaryFrag_elabAt
#verify_clean FormalRV.QParam.circUnitary?_isSome_of_source
#verify_clean FormalRV.QParam.circCostSym?_default
#verify_clean FormalRV.QParam.circCostSym?_sound
#verify_clean FormalRV.QParam.circCost?_eq_cost?
#verify_clean FormalRV.QParam.circUnitary?_H
#verify_clean FormalRV.QParam.circUnitary?_seq_H
#verify_clean FormalRV.QParam.circUnitary?_measure_eq_none
#verify_clean FormalRV.QParam.circUnitary?_cif_eq_none
#verify_clean FormalRV.QParam.unitaryFrag_stricter_than_cost_measFree
#verify_clean FormalRV.QParam.unitaryFrag_forRange
#verify_clean FormalRV.QParam.circUnitary?_isSome_of_source_inhabited
#verify_clean FormalRV.QParam.circUnitary?_call_eq_none
#verify_clean FormalRV.QParam.circCostSym?_forRange_H
#verify_clean FormalRV.QParam.circCostSym?_call_eq_none
