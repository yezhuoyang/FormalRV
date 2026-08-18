/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue
  ═══════════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE CIRCUIT → SPEC BRIDGE for the frozen `lookupPP` cascade.**

  ## What this closes

  `LookupValue.lean` proves genuine mathematics about `cascadeSpec` — a `List.range (2^a)` XOR fold
  DEFINED IN THAT FILE — and anchors the frozen AST by `rfl`.  An adversarial audit found the two
  were never connected: that module contains zero occurrences of `Circ.applyNat`, `Circ.denote` or
  `c_eval`, so `cascadeComputesTable` was a statement about a specification, not about a circuit.
  Its own header now says so.

  This module supplies the missing arrow, in three steps:

  * §3  `cascadeCirc_applyNat` — the **raw** semantic content.  `Circ.applyNat` of the INSTANTIATED
        frozen cascade equals `cascadeAction`, the state fold the AST describes.  ∀ width `a`, ∀
        output count `W`, ∀ table, ∀ base/stride, ∀ input state.  No hypotheses at all.
  * §4  `cascadeAction_target` — the **closed form**.  Under band disjointness and a nonzero stride
        the final value on output wire `jOut` is the input XOR the gated sum over `S`.
  * §5  `cascade_computes_cascadeSpec` — the **join**.  If the pp band carries `ppAt` (FACTOR 1,
        already proved ∀-width by `ppBody_value`), the circuit's output bit is `cascadeSpec`.

  ## Why this could not be stated before

  `Circ.applyNat` takes no `ArrEnv` (`GateLang.lean:238`), so on the un-instantiated cascade
  `idx "Tanf" _` evaluates to `0`, every `testBit` is `false`, every arm selects `skip`, and the
  frozen AST is the IDENTITY on the bit-value rail.  `CircGround.applyNat_on_uninstantiated_cascade_is_identity`
  exhibits exactly that.  `Circ.instantiate` resolves each guard at the REAL `aenv` and emits
  literals; `CircGround.ground_denote_eq_applyNat` is the licence that says the bit-value reading of
  the emitted circuit agrees with `Circ.denote` at any environments.  Everything here is stated on
  `Circ.instantiate genv [("Tanf", tbl)] (m+4) (lpEnv …) cascadeCirc`.

  ## Honest residue

  * FACTOR 3 (`powerProductRelease`) is untouched here; this is the middle factor only.
  * ⚠ **This does not yet reach `lookupPPBody` itself.**  `CircGround.ground_instantiate`'s guard is
    `c.hasCall = false`, and `lookupPPBody` HAS two calls (`powerProduct`, `powerProductRelease`),
    so that route covers only `cascadeCirc` (`hasCall = false`, `depth = 3`).  Lifting to the whole
    body needs either a genv-relative call-depth measure — which `CircBaseComBridge.lean:876-885`
    deliberately does not attempt, because at a `.call` the measure must look the callee up in
    `genv` and descend — or `Inline.beta_call_instantiate` (`Inline.lean:646`), the fuel-1 β-rule
    that carries NO capture side condition (it rests on `instantiate_sigma_ground`, `:629`).
    The β-rule is the cheaper route and is the named next step.
  * The `hdisj` hypothesis of §4 is a REAL side condition on the caller's layout, not a formality:
    §6's control shows the conclusion is FALSE when the pp band and the output band overlap.
  * §5 assumes the pp band carries `ppAt` on entry.  That is `ppBody_value`'s conclusion, but
    welding the two into one statement about `lookupPPBody` also needs FACTOR 1's own
    `hk`/`hdisj`/`hclean` and is not done here.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.LookupValue
import FormalRV.Shor.ProgramAdapters.Semantics.Core.CircGround
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircGround
open FormalRV.Shor.ProgramAdapters.Gidney2025.LookupValue
open FormalRV.Arithmetic.PowerProductLookup (natAddr wireSubsetAt)
open FormalRV.Shor.Program.Gidney2025Direct (envD)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies (ppBody ppOuterBody ppInner relBody
  relOuter relInner relInnerBody relCopies)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue (ppSpec ppBody_value)

set_option autoImplicit false

/-! ## §1. THE ANCHOR — the frozen middle factor, quoted -/

/-- The table-driven cascade: the MIDDLE factor of the frozen `lookupPP` body. -/
def cascadeCirc : Circ :=
  Circ.forRange "S" (GExpr.lit 0) (GExpr.pow (GExpr.lit 2) (GExpr.var "a"))
    (Circ.forRange "jOut" (GExpr.lit 0) (GExpr.var "W")
      (Circ.ite
        (GPred.testBit (GExpr.idx "Tanf" (GExpr.add (GExpr.var "tOff") (GExpr.var "S")))
          (GExpr.var "jOut"))
        (Circ.CX (GExpr.add (GExpr.var "ppBase") (GExpr.var "S"))
          (GExpr.add (GExpr.var "posBase")
            (GExpr.mul (GExpr.var "posStride") (GExpr.var "jOut"))))
        Circ.skip))

/-- ★★★ **THE ANCHOR.**  `cascadeCirc` is not a transcription — it is the frozen gadget's own
    middle factor, and this `rfl` fails if `Gidney2025Vocab.lean`'s `lookupPP` ever changes shape. -/
theorem cascadeCirc_is_the_frozen_middle_factor :
    lookupPPBody =
      Circ.seq
        (Circ.call "powerProduct" [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] MapExpr.idM)
        (Circ.seq cascadeCirc
          (Circ.call "powerProductRelease"
            [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] MapExpr.idM)) := rfl

/-- **The cascade, parameterised by `GExpr`** — the idiom `Unlookup/Bodies.lean:108-111` adopted for
`ppBody`/`relBody`, for exactly the reason that matters here: `Circ.instantiate`'s `.call` arm
substitutes LITERALS into a gadget body, so a version pinned to bare `.var` names cannot be plugged
in at the call site.

★ Numerically established first (`.recycle_design/validate_substE_instantiate_commute.py`): the
alternative route — a `substE`/`instantiate` commutation lemma — is **FALSE in general** (a callee
with a free variable that the substitution also binds emits `X 1` on one side and `X 17` on the
other) and additionally fails below fuel 6. Parameterising by `GExpr` avoids needing it. -/
def cascadeCircE (aE WE ppBaseE posBaseE posStrideE tOffE : GExpr) : Circ :=
  Circ.forRange "S" (.lit 0) (.pow (.lit 2) aE)
    (Circ.forRange "jOut" (.lit 0) WE
      (Circ.ite (GPred.testBit (.idx "Tanf" (.add tOffE (.var "S"))) (.var "jOut"))
        (Circ.CX (.add ppBaseE (.var "S"))
          (.add posBaseE (.mul posStrideE (.var "jOut"))))
        Circ.skip))

/-- `cascadeCirc` is `cascadeCircE` at the bare parameter names — so the frozen anchor still holds
and the generalisation is not a second, drifting transcription. -/
theorem cascadeCirc_is_cascadeCircE :
    cascadeCirc = cascadeCircE (.var "a") (.var "W") (.var "ppBase") (.var "posBase")
      (.var "posStride") (.var "tOff") := rfl

/-- **★★★ THE `substE` ANCHOR.**  Substituting literal arguments into the frozen `lookupPP` body —
which is precisely what `Circ.instantiate` does at a `.call` — yields the three factors at literal
arguments, with the cascade in its `cascadeCircE` form.  `rfl`, so it tracks the frozen gadget. -/
theorem lookupPPBody_substE_literals (a W addrBase ppBase posBase posStride tOff : Nat) :
    lookupPPBody.substE (["a", "W", "addrBase", "ppBase", "posBase", "posStride", "tOff"].zip
      [GExpr.lit a, .lit W, .lit addrBase, .lit ppBase, .lit posBase, .lit posStride, .lit tOff])
      = Circ.seq
          (Circ.call "powerProduct" [.lit a, .lit addrBase, .lit ppBase] MapExpr.idM)
          (Circ.seq (cascadeCircE (.lit a) (.lit W) (.lit ppBase) (.lit posBase) (.lit posStride)
              (.lit tOff))
            (Circ.call "powerProductRelease" [.lit a, .lit addrBase, .lit ppBase] MapExpr.idM)) := rfl

/-- The gadget's own parameter binding, in its own declared order. -/
def lpEnv (a W addrBase ppBase posBase posStride tOff : Nat) : VarEnv :=
  [("a", a), ("W", W), ("addrBase", addrBase), ("ppBase", ppBase),
   ("posBase", posBase), ("posStride", posStride), ("tOff", tOff)]

/-- The array environment the cascade reads: the ANF/Möbius pre-image table. -/
def lpArr (tbl : Nat → Nat) : ArrEnv := [("Tanf", tbl)]

/-! ## §2. THE STATE FOLD the AST describes -/

/-- One cascade cell: if table entry `tOff+S` has bit `jOut` set, XOR pp wire `ppBase+S` into
    output wire `posBase + posStride*jOut`.  Otherwise do nothing. -/
def cellAction (tbl : Nat → Nat) (tOff ppBase posBase posStride S jOut : Nat)
    (st : Nat → Bool) : Nat → Bool :=
  if (tbl (tOff + S)).testBit jOut then
    setBit st (posBase + posStride * jOut)
      (xor (st (posBase + posStride * jOut)) (st (ppBase + S)))
  else st

/-- The whole cascade, as a fold in the loops' own order: `S` outermost, `jOut` innermost. -/
def cascadeAction (tbl : Nat → Nat) (a W tOff ppBase posBase posStride : Nat)
    (f : Nat → Bool) : Nat → Bool :=
  (List.range (2 ^ a)).foldl
    (fun st S => (List.range W).foldl
      (fun st' jOut => cellAction tbl tOff ppBase posBase posStride S jOut st') st) f

/-! ## §3. ★★★★★ THE CIRCUIT THEOREM -/

/-- **★★★★★ `Circ.applyNat` of the INSTANTIATED frozen cascade is `cascadeAction`.**

∀ width `a`, ∀ output count `W`, ∀ table `tbl`, ∀ `tOff`/`ppBase`/`posBase`/`posStride`, ∀ input
state `f`, ∀ gadget environment, ∀ ambient read environment `E`, ∀ spare fuel `m`.  There are no
hypotheses: this is the definitional content of the emitted circuit, extracted.

This is the arrow `LookupValue.lean` lacked.  Note where the table is consulted: on the right it is
`tbl (tOff + S)`, i.e. the array environment SUPPLIED to `instantiate` — not the empty one
`Circ.applyNat` would have used on the un-instantiated AST. -/
theorem cascadeCirc_applyNat (tbl : Nat → Nat)
    (a W addrBase ppBase posBase posStride tOff : Nat)
    (genv : GadgetEnv) (m : Nat) (E : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E
        (Circ.instantiate genv (lpArr tbl) (m + 4)
          (lpEnv a W addrBase ppBase posBase posStride tOff) cascadeCirc) f
      = cascadeAction tbl a W tOff ppBase posBase posStride f := by
  simp only [cascadeCirc, cascadeAction, cellAction, lpEnv, lpArr,
    applyNat_instantiate_forRange, applyNat_instantiate_ite, applyNat_instantiate_CX,
    applyNat_instantiate_skip, GExpr.eval, GPred.eval, List.find?, Nat.zero_add, Nat.sub_zero]
  rfl

/-- **★★★★ THE CALL-SITE SHAPE.**  `Circ.instantiate`'s `.call` arm hands the callee its body with
LITERAL arguments substituted in (`lookupPPBody_substE_literals`); this is `cascadeCirc_applyNat` at
exactly that shape, and at an ARBITRARY variable environment rather than the pinned `lpEnv`. -/
theorem cascadeCircL_applyNat (tbl : Nat → Nat) (a W ppBase posBase posStride tOff : Nat)
    (genv : GadgetEnv) (m : Nat) (E env : VarEnv) (f : Nat → Bool) :
    Circ.applyNat E
        (Circ.instantiate genv (lpArr tbl) (m + 4) env
          (cascadeCircE (.lit a) (.lit W) (.lit ppBase) (.lit posBase) (.lit posStride)
            (.lit tOff))) f
      = cascadeAction tbl a W tOff ppBase posBase posStride f := by
  simp only [cascadeCircE, cascadeAction, cellAction, lpArr,
    applyNat_instantiate_forRange, applyNat_instantiate_ite, applyNat_instantiate_CX,
    applyNat_instantiate_skip, GExpr.eval, GPred.eval, List.find?, Nat.zero_add, Nat.sub_zero]
  rfl

/-! ## §4. THE CLOSED FORM — what lands on an output wire

The cascade only ever WRITES the output band `posBase + posStride*·`, so a pp wire keeps its input
value throughout.  That is the content of the disjointness hypothesis. -/

/-- The gated XOR the spec side accumulates, as a `List.foldl` over `S` in the loop's own order. -/
def gatedXor (tbl : Nat → Nat) (tOff ppBase : Nat) (jOut : Nat) (f : Nat → Bool) :
    List Nat → Bool → Bool :=
  fun ks b => ks.foldl
    (fun acc S => if (tbl (tOff + S)).testBit jOut then xor acc (f (ppBase + S)) else acc) b

/-- `foldl` congruence restricted to the list's own members — every use below identifies step
functions that only agree on the indices the circuit actually visits (`S < 2^a`, `j < W`), so the
unrestricted `CircGround.foldl_congr_fn` is not applicable. -/
private theorem foldl_congr_mem {A : Type} (g g' : A → Nat → A) :
    ∀ (l : List Nat), (∀ S ∈ l, ∀ x, g x S = g' x S) → ∀ (x : A), l.foldl g x = l.foldl g' x := by
  intro l
  induction l with
  | nil => intro _ x; rfl
  | cons y ys ih =>
      intro h x
      rw [List.foldl_cons, List.foldl_cons, h y List.mem_cons_self x]
      exact ih (fun S hS => h S (List.mem_cons_of_mem _ hS)) _

/-- One cell only ever writes ITS OWN output wire. -/
private theorem cell_preserves (tbl : Nat → Nat) (tOff ppBase posBase posStride S j : Nat)
    (w : Nat) (hw : w ≠ posBase + posStride * j) (st : Nat → Bool) :
    (cellAction tbl tOff ppBase posBase posStride S j st) w = st w := by
  simp only [cellAction]
  by_cases hb : (tbl (tOff + S)).testBit j = true
  · rw [if_pos hb]; simp only [setBit]; rw [if_neg hw]
  · rw [if_neg hb]

/-- An `S`-sweep preserves every wire that is not one of ITS OWN targets. -/
private theorem inner_preserves (tbl : Nat → Nat) (tOff ppBase posBase posStride S : Nat)
    (w : Nat) :
    ∀ (ks : List Nat) (st : Nat → Bool), (∀ j ∈ ks, w ≠ posBase + posStride * j) →
      (ks.foldl (fun st' jOut => cellAction tbl tOff ppBase posBase posStride S jOut st') st) w
        = st w := by
  intro ks
  induction ks with
  | nil => intro st _; rfl
  | cons j rest ih =>
      intro st hw
      rw [List.foldl_cons, ih _ (fun j' hj' => hw j' (List.mem_cons_of_mem _ hj'))]
      exact cell_preserves tbl tOff ppBase posBase posStride S j w (hw j List.mem_cons_self) st

/-- The whole cascade preserves every wire outside the output band. -/
theorem cascadeAction_preserves_off_band (tbl : Nat → Nat) (a W tOff ppBase posBase posStride : Nat)
    (f : Nat → Bool) (w : Nat) (hw : ∀ jOut, w ≠ posBase + posStride * jOut) :
    cascadeAction tbl a W tOff ppBase posBase posStride f w = f w := by
  simp only [cascadeAction]
  generalize (List.range (2 ^ a)) = ks
  induction ks generalizing f with
  | nil => rfl
  | cons S rest ih =>
      rw [List.foldl_cons, ih]
      exact inner_preserves tbl tOff ppBase posBase posStride S w (List.range W) f
        (fun j _ => hw j)

/-- **An `S`-sweep, read at output wire `jOut`.**  Distinct `jOut` have distinct targets (nonzero
stride), and the pp band is disjoint from the output band ON THE RANGES THE CIRCUIT ACTUALLY USES,
so the read value is the sweep's INPUT value on both wires.

⚠ `hdisj` is BOUNDED (`S < 2^a`, `j < W`) and that is not a stylistic choice: the unbounded form
is jointly UNSATISFIABLE with `hstride`, which would have made every theorem below vacuous.
`unbounded_disjointness_is_unsatisfiable` (§6) proves that. -/
private theorem inner_at_target (tbl : Nat → Nat) (a W tOff ppBase posBase posStride S jOut : Nat)
    (hS : S < 2 ^ a) (hstride : 0 < posStride)
    (hdisj : ∀ S' j', S' < 2 ^ a → j' < W → posBase + posStride * j' ≠ ppBase + S') :
    ∀ (ks : List Nat), (∀ j ∈ ks, j < W) → ∀ (st : Nat → Bool), jOut ∈ ks → ks.Nodup →
      (ks.foldl (fun st' j => cellAction tbl tOff ppBase posBase posStride S j st') st)
          (posBase + posStride * jOut)
        = (if (tbl (tOff + S)).testBit jOut then
             xor (st (posBase + posStride * jOut)) (st (ppBase + S))
           else st (posBase + posStride * jOut)) := by
  have hinj : ∀ x y : Nat, posBase + posStride * x = posBase + posStride * y → x = y :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hstride (Nat.add_left_cancel h)
  intro ks
  induction ks with
  | nil => intro _ st hmem _; exact absurd hmem (List.not_mem_nil)
  | cons j rest ih =>
      intro hkW st hmem hnd
      have hjW : j < W := hkW j List.mem_cons_self
      have hrestW : ∀ j' ∈ rest, j' < W := fun j' hj' => hkW j' (List.mem_cons_of_mem _ hj')
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons]
      by_cases hj : j = jOut
      · subst hj
        -- `j` occurs once, so the remaining sweep never touches `j`'s target again
        rw [inner_preserves tbl tOff ppBase posBase posStride S _ rest _
              (fun j' hj' hc => hnd.1 (by rw [hinj _ _ hc]; exact hj'))]
        simp only [cellAction]
        by_cases hb : (tbl (tOff + S)).testBit j = true
        · rw [if_pos hb, if_pos hb]
          simp [setBit]
        · rw [if_neg hb, if_neg hb]
      · have hmem' : jOut ∈ rest := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h.symm hj
          · exact h
        rw [ih hrestW _ hmem' hnd.2,
          cell_preserves tbl tOff ppBase posBase posStride S j _
            (fun hc => hj (hinj _ _ hc).symm) st,
          cell_preserves tbl tOff ppBase posBase posStride S j _
            (fun hc => hdisj S j hS hjW hc.symm) st]

/-- **★★★★ THE CLOSED FORM.**  On output wire `jOut < W`, with a nonzero stride and the pp band
disjoint from the output band, the cascade leaves the input value XORed with the gated sum over
`S < 2^a` of the pp wires. -/
private theorem cascadeAction_target_aux (tbl : Nat → Nat) (a W tOff ppBase posBase posStride : Nat)
    (jOut : Nat) (hjW : jOut < W) (hstride : 0 < posStride)
    (hdisj : ∀ S' j', S' < 2 ^ a → j' < W → posBase + posStride * j' ≠ ppBase + S') :
    ∀ (ks : List Nat), (∀ S ∈ ks, S < 2 ^ a) → ∀ (f : Nat → Bool),
      (ks.foldl (fun st S => (List.range W).foldl
        (fun st' j => cellAction tbl tOff ppBase posBase posStride S j st') st) f)
          (posBase + posStride * jOut)
        = gatedXor tbl tOff ppBase jOut f ks (f (posBase + posStride * jOut)) := by
  intro ks
  induction ks with
  | nil => intro _ f; rfl
  | cons S rest ih =>
      intro hks f
      have hSlt : S < 2 ^ a := hks S List.mem_cons_self
      have hrest : ∀ S' ∈ rest, S' < 2 ^ a := fun S' hS' => hks S' (List.mem_cons_of_mem _ hS')
      have hpp : ∀ S', S' < 2 ^ a →
          ((List.range W).foldl
            (fun st' j => cellAction tbl tOff ppBase posBase posStride S j st') f) (ppBase + S')
            = f (ppBase + S') :=
        fun S' hS' => inner_preserves tbl tOff ppBase posBase posStride S _ (List.range W) f
          (fun j hj hc => hdisj S' j hS' (List.mem_range.mp hj) hc.symm)
      have htgt := inner_at_target tbl a W tOff ppBase posBase posStride S jOut hSlt hstride hdisj
        (List.range W) (fun j hj => List.mem_range.mp hj) f (List.mem_range.mpr hjW)
        List.nodup_range
      show _ = gatedXor tbl tOff ppBase jOut f (S :: rest) _
      simp only [gatedXor] at *
      rw [List.foldl_cons, List.foldl_cons, ih hrest, htgt]
      exact foldl_congr_mem _ _ rest (fun S' hS' acc => by rw [hpp S' (hrest S' hS')]) _

/-- **★★★★ THE CLOSED FORM.**  On output wire `jOut < W`, with a nonzero stride and the pp band
disjoint from the output band across the ranges the circuit uses, the cascade leaves the input value
XORed with the gated sum over `S < 2^a` of the pp wires. -/
theorem cascadeAction_target (tbl : Nat → Nat) (a W tOff ppBase posBase posStride : Nat)
    (f : Nat → Bool) (jOut : Nat) (hjW : jOut < W) (hstride : 0 < posStride)
    (hdisj : ∀ S' j', S' < 2 ^ a → j' < W → posBase + posStride * j' ≠ ppBase + S') :
    cascadeAction tbl a W tOff ppBase posBase posStride f (posBase + posStride * jOut)
      = gatedXor tbl tOff ppBase jOut f (List.range (2 ^ a))
          (f (posBase + posStride * jOut)) :=
  cascadeAction_target_aux tbl a W tOff ppBase posBase posStride jOut hjW hstride hdisj
    (List.range (2 ^ a)) (fun S hS => List.mem_range.mp hS) f

/-! ## §5. ★★★ THE JOIN — the circuit computes `LookupValue.cascadeSpec` -/

/-- `gatedXor` over a `List.range` is `cascadeSpec`'s `map`/`foldr` form, once the pp band carries
`ppAt`.  The two folds run in opposite directions; `xor` is associative and commutative, so they
agree. -/
private theorem gatedXor_eq_foldr (tbl : Nat → Nat) (tOff ppBase jOut : Nat) (f : Nat → Bool)
    (g : Nat → Bool) :
    ∀ (ks : List Nat), (∀ S ∈ ks, f (ppBase + S) = g S) → ∀ (b : Bool),
      gatedXor tbl tOff ppBase jOut f ks b
        = xor b ((ks.map (fun S => (tbl (tOff + S)).testBit jOut && g S)).foldr xor false) := by
  intro ks
  induction ks with
  | nil => intro _ b; simp [gatedXor]
  | cons S rest ih =>
      intro hf b
      have hrest : ∀ S' ∈ rest, f (ppBase + S') = g S' :=
        fun S' hS' => hf S' (List.mem_cons_of_mem _ hS')
      simp only [gatedXor, List.foldl_cons, List.map_cons, List.foldr_cons] at *
      by_cases hb : (tbl (tOff + S)).testBit jOut = true
      · rw [if_pos hb, ih hrest, hf S List.mem_cons_self]
        simp only [hb, Bool.true_and]
        cases b <;> cases g S <;>
          cases (rest.map (fun S => (tbl (tOff + S)).testBit jOut && g S)).foldr xor false <;> rfl
      · rw [if_neg hb, ih hrest]
        simp only [Bool.not_eq_true] at hb
        simp only [hb, Bool.false_and, Bool.false_xor]

/-- **★★★★★ THE JOIN.  The frozen cascade circuit computes `LookupValue.cascadeSpec`.**

Hypotheses, all of them real:
* `hpp` — the pp band carries the power products.  This is FACTOR 1's conclusion (`ppBody_value`,
  already proved ∀-width); it is assumed here, not re-derived, which is the repo's separation-of-
  obligation discipline.
* `hstride`/`hdisj` — the output band is strided and disjoint from the pp band.  §6 shows the
  conclusion is FALSE without disjointness.
* `hjW` — the circuit only emits output bits below `W`.

Everything else is universally quantified: width `a`, output count `W`, the table, the layout, the
input state, the gadget environment, and the ambient read environment. -/
theorem cascade_computes_cascadeSpec (tbl : Nat → Nat)
    (a W addrBase ppBase posBase posStride tOff : Nat)
    (genv : GadgetEnv) (m : Nat) (E : VarEnv) (f : Nat → Bool)
    (addr : Nat → Bool) (jOut : Nat)
    (hpp : ∀ S, S < 2 ^ a → f (ppBase + S) = ppAt a addr S)
    (hjW : jOut < W) (hstride : 0 < posStride)
    (hdisj : ∀ S' j', S' < 2 ^ a → j' < W → posBase + posStride * j' ≠ ppBase + S') :
    Circ.applyNat E
        (Circ.instantiate genv (lpArr tbl) (m + 4)
          (lpEnv a W addrBase ppBase posBase posStride tOff) cascadeCirc) f
        (posBase + posStride * jOut)
      = xor (f (posBase + posStride * jOut)) (cascadeSpec a tbl tOff addr jOut) := by
  rw [cascadeCirc_applyNat, cascadeAction_target tbl a W tOff ppBase posBase posStride f jOut
    hjW hstride hdisj, gatedXor_eq_foldr tbl tOff ppBase jOut f (ppAt a addr) _
      (fun S hS => hpp S (List.mem_range.mp hS))]
  rfl

/-- **★★★★★ THE HEADLINE.  The frozen cascade circuit READS TABLE `T` AT THE DECODED ADDRESS.**

The composition of this file's circuit arrow with `LookupValue`'s Möbius mathematics.  Output wire
`jOut` of the instantiated frozen cascade ends holding its input value XORed with bit `jOut` of
`T (addrNat a addr)` — i.e. the gadget does what `lookupPP`'s docstring says it does.

The four side conditions are the honest ones and each is used:
* `hanf` — the supplied table is the ANF/Möbius PRE-IMAGE of the logical table `T`.  This is a
  precondition on the caller's table DATA (`Gidney2025Direct.lean:628-631` says the array must hold
  the Möbius pre-image); `validate_lookuppp_anf.py` measured 7/8 addresses wrong when the raw table
  is supplied instead.
* `hpp` — the pp band carries the power products on entry.  FACTOR 1's conclusion, ASSUMED here.
* `hjW`, `hstride`, `hdisj` — layout.

Universally quantified: width `a`, output count `W`, the logical table, the ANF table, `tOff`, the
whole layout, the input state, the address, the gadget environment and the ambient read
environment.  Nothing is pinned. -/
theorem cascade_reads_table_at_decoded_address (T Tanf : Nat → Nat)
    (a W addrBase ppBase posBase posStride tOff : Nat)
    (genv : GadgetEnv) (m : Nat) (E : VarEnv) (f : Nat → Bool)
    (addr : Nat → Bool) (jOut : Nat)
    (hanf : isAnfRow a T Tanf tOff)
    (hpp : ∀ S, S < 2 ^ a → f (ppBase + S) = ppAt a addr S)
    (hjW : jOut < W) (hstride : 0 < posStride)
    (hdisj : ∀ S' j', S' < 2 ^ a → j' < W → posBase + posStride * j' ≠ ppBase + S') :
    Circ.applyNat E
        (Circ.instantiate genv (lpArr Tanf) (m + 4)
          (lpEnv a W addrBase ppBase posBase posStride tOff) cascadeCirc) f
        (posBase + posStride * jOut)
      = xor (f (posBase + posStride * jOut)) ((T (addrNat a addr)).testBit jOut) := by
  rw [cascade_computes_cascadeSpec Tanf a W addrBase ppBase posBase posStride tOff genv m E f
    addr jOut hpp hjW hstride hdisj, cascadeComputesTable_of_anfRow a T Tanf tOff hanf addr jOut]

/-! ## §5c. ★★★★★ THE TABLE PRECONDITION, DISCHARGED — `isAnfRow` at the frozen table's shape

`cascade_reads_table_at_decoded_address` takes `hanf : isAnfRow a T Tanf tOff` as a hypothesis on
the caller's table DATA.  This section discharges it for the shape the frozen program's `tableAt`
actually has (`Gidney2025Direct.lean:634-642`): entry `z` is the XOR of the logical table over every
sub-mask of `z`'s offset within its own `2^a`-aligned block.

The mathematics is ∀-width and knows nothing about Gidney-2025: it is Möbius inversion over GF(2),
and it reuses `LookupValue` §6's `Nat ↔ Finset` round trip wholesale — in particular
`cascadeIndexBridge_holds` does the entire re-indexing, so no new `Finset` combinatorics is written
here.

⚠ What is NOT discharged: that the frozen `addrWidthAt` really is constant `= a` across each block,
and that each block base is `2^a`-aligned.  Those are facts about `Gidney2025Direct`'s OFFSET
LAYOUT (`alignUp`, `offL3c`, `offL3a`, …), not about the transform; `isAnfRow_tableAt` below takes
them as explicit hypotheses and §6 shows the alignment one is load-bearing. -/

/-- `tableAt`'s transform, with the block width fixed and the logical table abstracted.  This is
    `Gidney2025Direct.tableAt`'s body verbatim, with `addrWidthAt … z` replaced by the parameter `a`
    and `logicalAt …` by `L`. -/
def moebiusBlock (a : Nat) (L : Nat → Nat) : Nat → Nat := fun z =>
  (List.range (2 ^ a)).foldl
    (fun acc S => if S &&& (z % 2 ^ a) == S then acc ^^^ L (z - z % 2 ^ a + S) else acc) 0

/-- `x &&& m = x` says exactly that every set bit of `x` is set in `m`. -/
private theorem and_eq_self_iff (x m : Nat) :
    x &&& m = x ↔ ∀ i, x.testBit i = true → m.testBit i = true := by
  constructor
  · intro h i hi
    have := congrArg (fun y => Nat.testBit y i) h
    simp only [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  · intro h
    refine Nat.eq_of_testBit_eq (fun i => ?_)
    rw [Nat.testBit_and]
    cases hx : x.testBit i with
    | false => simp
    | true => simp [h i hx]

/-- The indicator of a `Finset (Fin a)` decodes back to that `Finset`. -/
private theorem wireSubsetAt_indicatorOf {a : Nat} (s : Finset (Fin a)) :
    wireSubsetAt (fun j => j) a (indicatorOf s) = s := by
  classical
  ext k
  simp only [wireSubsetAt, Finset.mem_filter, Finset.mem_univ, true_and, indicatorOf]
  rw [dif_pos k.isLt]
  simp

/-- **The bitmask subset test IS `ppAt` at the mask's own indicator.**  Below `2^a` the two encodings
of "S is a sub-mask" agree. -/
private theorem and_natAddr_iff_ppAt (a S : Nat) (hS : S < 2 ^ a) (mask : Finset (Fin a)) :
    (S &&& natAddr mask = S) ↔ ppAt a (indicatorOf mask) S = true := by
  rw [and_eq_self_iff, ppAt_iff_subset, wireSubsetAt_indicatorOf]
  constructor
  · intro h k hk
    simp only [maskFinset, wireSubsetAt, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have := h k.val hk
    rw [testBit_natAddr a mask k.val k.isLt] at this
    simpa using this
  · intro h i hi
    by_cases hia : i < a
    · have hmem : (⟨i, hia⟩ : Fin a) ∈ maskFinset a S := by
        simp only [maskFinset, wireSubsetAt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hi
      have := h hmem
      rw [testBit_natAddr a mask i hia]
      simpa using this
    · exact absurd hi (by
        rw [Nat.testBit_eq_false_of_lt
          (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp)

/-- `Nat.testBit` distributes through a gated `^^^` fold. -/
private theorem testBit_foldl_xor_if (P : Nat → Bool) (g : Nat → Nat) (j : Nat) :
    ∀ (l : List Nat) (b : Nat),
      (l.foldl (fun acc S => if P S then acc ^^^ g S else acc) b).testBit j
        = l.foldl (fun acc S => if P S then xor acc ((g S).testBit j) else acc) (b.testBit j) := by
  intro l
  induction l with
  | nil => intro b; rfl
  | cons x xs ih =>
      intro b
      rw [List.foldl_cons, List.foldl_cons, ih]
      by_cases hp : P x = true
      · rw [if_pos hp, if_pos hp, Nat.testBit_xor]
      · rw [if_neg hp, if_neg hp]

/-- A gated `xor` fold is the `map`/`foldr` form the spec side uses. -/
private theorem foldl_gated_xor (P : Nat → Bool) (h : Nat → Bool) :
    ∀ (l : List Nat) (b : Bool),
      l.foldl (fun acc S => if P S then xor acc (h S) else acc) b
        = xor b ((l.map (fun S => h S && P S)).foldr xor false) := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons x xs ih =>
      intro b
      rw [List.foldl_cons, ih, List.map_cons, List.foldr_cons]
      by_cases hp : P x = true
      · rw [if_pos hp]
        simp only [hp, Bool.and_true]
        cases b <;> cases h x <;>
          cases (xs.map (fun S => h S && P S)).foldr xor false <;> rfl
      · rw [if_neg hp]
        simp only [Bool.not_eq_true] at hp
        simp only [hp, Bool.and_false, Bool.false_xor]

/-- **★★★★★ THE TABLE PRECONDITION, PROVED.**  A `2^a`-aligned block of the Möbius transform
satisfies `isAnfRow` — so the caller's obligation about the table DATA is discharged by the shape of
the transform itself, not assumed.

∀ width `a`, ∀ logical table `L`, ∀ block base `tOff` that is `2^a`-aligned.  The alignment is the
`alignUp` condition `Gidney2025Direct.lean:383-386` states the transform requires, and §6 shows the
conclusion is FALSE without it. -/
theorem isAnfRow_moebiusBlock (a : Nat) (L : Nat → Nat) (tOff : Nat)
    (halign : tOff % 2 ^ a = 0) :
    isAnfRow a (fun x => L (tOff + x)) (moebiusBlock a L) tOff := by
  intro mask j
  have hlt : natAddr mask < 2 ^ a := natAddr_lt mask
  have hmod : (tOff + natAddr mask) % 2 ^ a = natAddr mask := by
    simp [Nat.add_mod, halign, Nat.mod_eq_of_lt hlt]
  have hgate : ∀ S ∈ List.range (2 ^ a),
      ((S &&& natAddr mask) == S) = ppAt a (indicatorOf mask) S := by
    intro S hS
    rw [Bool.eq_iff_iff, beq_iff_eq]
    exact and_natAddr_iff_ppAt a S (List.mem_range.mp hS) mask
  show (moebiusBlock a L (tOff + natAddr mask)).testBit j = _
  simp only [moebiusBlock, hmod, Nat.add_sub_cancel]
  rw [testBit_foldl_xor_if,
    foldl_congr_mem _
      (fun acc S => if ppAt a (indicatorOf mask) S
        then xor acc ((L (tOff + S)).testBit j) else acc)
      (List.range (2 ^ a)) (fun S hS x => by rw [hgate S hS]) (Nat.testBit 0 j),
    foldl_gated_xor]
  simp only [Nat.zero_testBit, Bool.false_xor]
  have hbridge := cascadeIndexBridge_holds a L tOff (indicatorOf mask) j
  simp only [cascadeSpec] at hbridge
  rw [hbridge, wireSubsetAt_indicatorOf]

/-- **THE ANCHOR for §5c.**  The frozen `tableAt` IS `moebiusBlock` at the width its own
`addrWidthAt` reports.  `rfl`-adjacent: the only content is substituting that width. -/
theorem tableAt_eq_moebiusBlock (nP mx w1 w3 w4 W1 W3a W3b W4 D ell fp trunc : Nat) (a z : Nat)
    (hw : FormalRV.Shor.Program.Gidney2025Direct.addrWidthAt w1 w3 w4 W1 W3a W3b W4 z = a) :
    FormalRV.Shor.Program.Gidney2025Direct.tableAt nP mx w1 w3 w4 W1 W3a W3b W4 D ell fp trunc z
      = moebiusBlock a
          (FormalRV.Shor.Program.Gidney2025Direct.logicalAt nP mx w1 w3 w4 W1 W3a W3b W4 D ell fp
            trunc) z := by
  simp only [FormalRV.Shor.Program.Gidney2025Direct.tableAt, moebiusBlock, hw]

/-- **★★★★★ `isAnfRow` AT THE FROZEN TABLE.**  The table precondition of
`cascade_reads_table_at_decoded_address`, discharged for `Gidney2025Direct.tableAt` itself.

The two hypotheses are facts about the frozen OFFSET LAYOUT, stated explicitly rather than assumed
away: within the block starting at `tOff`, the reported address width is constantly `a`, and `tOff`
is a multiple of that block's own size.  `Gidney2025Direct.lean:383-386` says `alignUp` exists
precisely to make the second true.  §6 exhibits a witness where both hold and a control where the
alignment fails. -/
theorem isAnfRow_tableAt (nP mx w1 w3 w4 W1 W3a W3b W4 D ell fp trunc : Nat) (a tOff : Nat)
    (halign : tOff % 2 ^ a = 0)
    (hw : ∀ m, m < 2 ^ a →
      FormalRV.Shor.Program.Gidney2025Direct.addrWidthAt w1 w3 w4 W1 W3a W3b W4 (tOff + m) = a) :
    isAnfRow a
      (fun x => FormalRV.Shor.Program.Gidney2025Direct.logicalAt nP mx w1 w3 w4 W1 W3a W3b W4 D ell
        fp trunc (tOff + x))
      (FormalRV.Shor.Program.Gidney2025Direct.tableAt nP mx w1 w3 w4 W1 W3a W3b W4 D ell fp trunc)
      tOff := by
  intro mask j
  rw [tableAt_eq_moebiusBlock nP mx w1 w3 w4 W1 W3a W3b W4 D ell fp trunc a
    (tOff + natAddr mask) (hw _ (natAddr_lt mask))]
  exact isAnfRow_moebiusBlock a _ tOff halign mask j

/-! ## §5d. ★★★★★ THE CASCADE, WITH THE TABLE PRECONDITION DISCHARGED -/

/-- **★★★★★ THE FROZEN CASCADE READS THE LOGICAL TABLE — with `hanf` no longer a hypothesis.**

`cascade_reads_table_at_decoded_address` with the table obligation replaced by its proof
(§5c).  The table supplied to `instantiate` is `moebiusBlock a L`, the transform the frozen
`tableAt` computes, and the value delivered is `L` at the decoded address.

Remaining hypotheses, all genuinely used: block alignment, the pp-band invariant (FACTOR 1), and
the layout conditions. -/
theorem cascade_reads_logical_table (L : Nat → Nat)
    (a W addrBase ppBase posBase posStride tOff : Nat)
    (genv : GadgetEnv) (m : Nat) (E : VarEnv) (fst : Nat → Bool)
    (addr : Nat → Bool) (jOut : Nat)
    (halign : tOff % 2 ^ a = 0)
    (hpp : ∀ S, S < 2 ^ a → fst (ppBase + S) = ppAt a addr S)
    (hjW : jOut < W) (hstride : 0 < posStride)
    (hdisj : ∀ S' j', S' < 2 ^ a → j' < W → posBase + posStride * j' ≠ ppBase + S') :
    Circ.applyNat E
        (Circ.instantiate genv (lpArr (moebiusBlock a L)) (m + 4)
          (lpEnv a W addrBase ppBase posBase posStride tOff) cascadeCirc) fst
        (posBase + posStride * jOut)
      = xor (fst (posBase + posStride * jOut)) ((L (tOff + addrNat a addr)).testBit jOut) :=
  cascade_reads_table_at_decoded_address (fun x => L (tOff + x)) (moebiusBlock a L)
    a W addrBase ppBase posBase posStride tOff genv m E fst addr jOut
    (isAnfRow_moebiusBlock a L tOff halign) hpp hjW hstride hdisj

/-! ## §5e. FACTOR 1 — `powerProduct`, transported to the instantiated program

`ppBody_value` (`GE2021/Unlookup/Value.lean:449`) is a ∀-width value theorem about the PARAMETRIC
body.  `CircGround.applyNat_instantiate_eq` transports it across `instantiate`; nothing about power
products is re-proved here. -/

/-- `envD` resolves `powerProduct` to GE2021's gadget, with its parameter list and body pinned.
Rests on `Inline.envD_powerProduct_is_gidney` and `Bodies.ppBody_is_library`, both `rfl`. -/
theorem envD_powerProduct_spec :
    ∃ g, envD.find "powerProduct" = some g
      ∧ g.params = ["k", "addrBase", "ppBase"]
      ∧ g.body = ppBody (.var "k") (.var "addrBase") (.var "ppBase") :=
  ⟨_, rfl, rfl, rfl⟩

theorem depth_ppBody (kE aE pE : GExpr) : depth (ppBody kE aE pE) = 5 := rfl

theorem basisDefined_ppBody (kE aE pE : GExpr) : (ppBody kE aE pE).basisDefined = true := rfl

theorem arrSyms_ppBody (k ab pb : Nat) :
    (ppBody (.lit k) (.lit ab) (.lit pb)).arrSyms = [] := rfl

/-- **★★★★ FACTOR 1 SURVIVES INSTANTIATION.**  Running the instantiated `powerProduct` call is
running the parametric body at the evaluated arguments. -/
theorem applyNat_instantiate_powerProduct (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (kE aE pE : GExpr) (f : Nat → Bool) (hfuel : 5 < fuel) :
    Circ.applyNat env (Circ.instantiate envD aenv (fuel + 1) env
        (Circ.call "powerProduct" [kE, aE, pE] MapExpr.idM)) f
      = Circ.applyNat env (ppBody (.lit (kE.eval env aenv)) (.lit (aE.eval env aenv))
          (.lit (pE.eval env aenv))) f := by
  obtain ⟨g, hg, hp, hb⟩ := envD_powerProduct_spec
  rw [FormalRV.Contract.CircIR.instantiate_call envD aenv fuel env _ _ g hg, hp, hb]
  show Circ.applyNat env (Circ.instantiate envD aenv fuel env
    (ppBody (.lit (kE.eval env aenv)) (.lit (aE.eval env aenv)) (.lit (pE.eval env aenv)))) f = _
  exact applyNat_instantiate_eq envD aenv fuel _ (basisDefined_ppBody _ _ _)
    (arrSyms_ppBody _ _ _) (by rw [depth_ppBody]; omega) env f

/-- **★★★★★ `hpp`, DISCHARGED.**  After the instantiated `powerProduct` call, the pp band carries
the power products of the address — which is exactly `cascade_computes_cascadeSpec`'s hypothesis.

Inherited wholesale from `ppBody_value`; `ppAt_eq_ppSpec` is `rfl`. -/
theorem hpp_after_powerProduct (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (kE aE pE : GExpr) (f : Nat → Bool) (hfuel : 5 < fuel)
    (hk : 1 ≤ kE.eval env aenv)
    (hband : aE.eval env aenv + kE.eval env aenv ≤ pE.eval env aenv)
    (hclean : ∀ S, S < 2 ^ kE.eval env aenv → f (pE.eval env aenv + S) = false) :
    ∀ S, S < 2 ^ kE.eval env aenv →
      Circ.applyNat env (Circ.instantiate envD aenv (fuel + 1) env
          (Circ.call "powerProduct" [kE, aE, pE] MapExpr.idM)) f (pE.eval env aenv + S)
        = ppAt (kE.eval env aenv) (fun j => f (aE.eval env aenv + j)) S := by
  intro S hS
  rw [applyNat_instantiate_powerProduct aenv fuel env kE aE pE f hfuel]
  exact ppBody_value env _ _ _ hk hband f hclean S hS

/-! ## §5f. FACTOR 3 — `powerProductRelease`, as a FRAME

⚠⚠ **`Circ.applyNat` IS NOT A FAITHFUL SEMANTICS FOR FACTOR 3.**  Its release cell is
`H ⨾ measure ⨾ cif (CZ ⨾ X)` (`Bodies.lean:51-57`), and `applyNat` sends `H`, `measure` and `cif`
to the identity (`GateLang.lean:243-246`).  So NOTHING below is a claim about what the measured
release does; the density-rail content is `Direct/Release.lean`'s job.

What IS claimed, and is all the lift needs: on the bit-value rail the release TOUCHES ONLY THE PP
BAND.  Its two `applyNat`-visible parts are the singleton-clearing `CX`s into `ppBase + 2^i` and the
closing `X ppBase`; neither can disturb an output wire.  That is a frame, not a value. -/

private theorem foldl_id {A : Type} (g : A → Nat → A) (h : ∀ x k, g x k = x) :
    ∀ (l : List Nat) (x : A), l.foldl g x = x := by
  intro l
  induction l with
  | nil => intro x; rfl
  | cons y ys ih => intro x; rw [List.foldl_cons, h x y]; exact ih x

theorem envD_powerProductRelease_spec :
    ∃ g, envD.find "powerProductRelease" = some g
      ∧ g.params = ["k", "addrBase", "ppBase"]
      ∧ g.body = relBody (.var "k") (.var "addrBase") (.var "ppBase") :=
  ⟨_, rfl, rfl, rfl⟩

private theorem foldl_frame (g : (Nat → Bool) → Nat → (Nat → Bool)) (w : Nat) :
    ∀ (l : List Nat), (∀ k ∈ l, ∀ x, g x k w = x w) →
      ∀ (x : Nat → Bool), (l.foldl g x) w = x w := by
  intro l
  induction l with
  | nil => intro _ x; rfl
  | cons y ys ih =>
      intro h x
      rw [List.foldl_cons, ih (fun k hk => h k (List.mem_cons_of_mem _ hk)),
        h y List.mem_cons_self x]

/-- The measured half of the release is INERT: `H`, `measure` and `cif` are all the identity on bit
values, and `CircGround.inert` recognises that syntactically — by `rfl`, at symbolic arguments.
This is the precise statement of `applyNat`'s blindness at this gadget, and the reason §5f is a
frame and not a value. -/
theorem relOuter_is_inert (kE aE pE : GExpr) :
    FormalRV.Shor.ProgramAdapters.CircGround.inert (relOuter kE aE pE) = true := rfl

/-- The whole measured half of the release is the identity on the bit-value rail, at EVERY fuel. -/
theorem applyNat_instantiate_relOuter_id (aenv : ArrEnv) (fuel : Nat) (E env : VarEnv)
    (kE aE pE : GExpr) (f : Nat → Bool) :
    Circ.applyNat E (Circ.instantiate envD aenv fuel env (relOuter kE aE pE)) f = f :=
  FormalRV.Shor.ProgramAdapters.CircGround.applyNat_instantiate_inert envD aenv fuel _
    (relOuter_is_inert kE aE pE) env E f

/-- **★★★★ THE RELEASE FRAME.**  On the bit-value rail the instantiated release preserves every
wire that is neither `ppBase` nor a singleton slot `ppBase + 2^i`.

Stated at LITERAL arguments — which is exactly what `Circ.instantiate`'s `.call` arm substitutes
into a gadget body, so this is the shape the lift meets.  With symbolic `ppBase` the loop binder
`i` could capture it and the frame would be false. -/
theorem applyNat_instantiate_release_frame (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (k ab pb : Nat) (f : Nat → Bool) (w : Nat)
    (hw0 : w ≠ pb) (hwi : ∀ i, i < k → w ≠ pb + 2 ^ i) :
    Circ.applyNat env (Circ.instantiate envD aenv (fuel + 4) env
      (relBody (.lit k) (.lit ab) (.lit pb))) f w = f w := by
  show Circ.applyNat env (Circ.instantiate envD aenv (fuel + 4) env
    (Circ.seq (relOuter (.lit k) (.lit ab) (.lit pb))
      (Circ.seq (relCopies (.lit k) (.lit ab) (.lit pb)) (Circ.X (.lit pb))))) f w = f w
  rw [FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_instantiate_seq,
    FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_instantiate_seq,
    applyNat_instantiate_relOuter_id]
  show (setBit (Circ.applyNat env
      (Circ.instantiate envD aenv (fuel + 2) env (relCopies (.lit k) (.lit ab) (.lit pb))) f)
      pb _) w = f w
  simp only [setBit]
  rw [if_neg hw0]
  show Circ.applyNat env (Circ.instantiate envD aenv (fuel + 2) env
    (Circ.forRange "i" (.lit 0) (.lit k)
      (Circ.CX (.add (.lit ab) (.var "i")) (.add (.lit pb) (.pow (.lit 2) (.var "i")))))) f w = f w
  rw [applyNat_instantiate_forRange]
  refine foldl_frame _ w _ (fun i hi x => ?_) f
  show setBit x (pb + 2 ^ (0 + i)) _ w = x w
  simp only [setBit]
  exact if_neg (hwi (0 + i) (by simpa using List.mem_range.mp hi))

/-! ## §5f-bis. FACTOR 1's FRAME, TWO-SIDED

`GE2021UnlookupValue.ppBody_frame_below` (`Value.lean:230`) preserves wires BELOW `ppBase`, built on
the repo's `WritesAbove` theory.  There is no `WritesBelow` counterpart, so quoting it would force
the output band to sit under the pp band — a band-ordering constraint the frozen layout need not
respect, and exactly the kind of hypothesis that makes a theorem unquotable at its call sites.

This proves the two-sided statement directly on `applyNat`: `powerProduct` writes only inside its own
block `[ppBase, ppBase + 2^k)`.  The consequence is that the SAME bounded `hdisj` the cascade already
carries discharges FACTOR 1's frame too, at either band ordering. -/

/-- **★★★★ `powerProduct` WRITES ONLY INSIDE ITS OWN BLOCK.**  Every gate of `ppBody` drives a wire
`ppBase + S` with `S < 2^k`: the leading `X` at `S = 0`, the free `CX`s at `S = 1` and `S = 2^i`, and
the AND loop at `S' + 2^i < 2^(i+1) ≤ 2^k`. -/
theorem ppBody_frame_within (env : VarEnv) (k ab pb : Nat) (hk : 1 ≤ k)
    (f : Nat → Bool) (w : Nat) (hw : ∀ S, S < 2 ^ k → w ≠ pb + S) :
    Circ.applyNat env (ppBody (.lit k) (.lit ab) (.lit pb)) f w = f w := by
  have hz : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
  have h1 : (1 : Nat) < 2 ^ k := by
    calc (1 : Nat) < 2 ^ 1 := by omega
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hw0 : w ≠ pb := by have := hw 0 hz; omega
  have hw1 : w ≠ pb + 1 := hw 1 h1
  -- ONE ROUND of the outer loop preserves `w`
  have hround : ∀ (m : Nat), m ∈ List.range (k - 1) → ∀ (y : Nat → Bool),
      (Circ.applyNat (("i", 1 + m) :: env) (ppOuterBody (.lit ab) (.lit pb)) y) w = y w := by
    intro m hm y
    have hik : 1 + m < k := by have := List.mem_range.mp hm; omega
    have hpow : (2 : Nat) ^ (1 + m) < 2 ^ k := Nat.pow_lt_pow_right (by omega) hik
    have hcx : (Circ.applyNat (("i", 1 + m) :: env)
        (Circ.CX (.add (.lit ab) (.var "i")) (.add (.lit pb) (.pow (.lit 2) (.var "i")))) y) w
        = y w := by
      show setBit y (pb + 2 ^ (1 + m)) _ w = y w
      simp only [setBit]
      exact if_neg (hw (2 ^ (1 + m)) hpow)
    have hinner : ∀ (z : Nat → Bool),
        (Circ.applyNat (("i", 1 + m) :: env) (ppInner (.lit ab) (.lit pb)) z) w = z w := by
      intro z
      show ((List.range (2 ^ (1 + m) - 1)).foldl
        (fun acc m' => Circ.applyNat (("S", 1 + m') :: ("i", 1 + m) :: env)
          (Circ.CCX (.add (.lit pb) (.var "S")) (.add (.lit ab) (.var "i"))
            (.add (.add (.lit pb) (.var "S")) (.pow (.lit 2) (.var "i")))) acc) z) w = z w
      refine foldl_frame _ w _ (fun m' hm' u => ?_) z
      have hp : (0 : Nat) < 2 ^ (1 + m) := Nat.two_pow_pos _
      have hm'lt : 1 + m' < 2 ^ (1 + m) := by have := List.mem_range.mp hm'; omega
      have hsum : 1 + m' + 2 ^ (1 + m) < 2 ^ k := by
        have hstep : (2 : Nat) ^ (1 + m) + 2 ^ (1 + m) = 2 ^ (1 + m + 1) := by ring
        have hle : (2 : Nat) ^ (1 + m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      show setBit u (pb + (1 + m') + 2 ^ (1 + m)) _ w = u w
      simp only [setBit]
      exact if_neg (by have := hw (1 + m' + 2 ^ (1 + m)) hsum; omega)
    show Circ.applyNat (("i", 1 + m) :: env) (ppInner (.lit ab) (.lit pb))
      (Circ.applyNat (("i", 1 + m) :: env)
        (Circ.CX (.add (.lit ab) (.var "i")) (.add (.lit pb) (.pow (.lit 2) (.var "i")))) y) w = y w
    rw [hinner _, hcx]
  -- the two leading gates miss `w`, and the loop preserves it
  show ((List.range (k - 1)).foldl
    (fun acc m => Circ.applyNat (("i", 1 + m) :: env) (ppOuterBody (.lit ab) (.lit pb)) acc)
    (Circ.applyNat env (Circ.CX (.lit ab) (.add (.lit pb) (.lit 1)))
      (Circ.applyNat env (Circ.X (.lit pb)) f))) w = f w
  rw [foldl_frame _ w _ hround _]
  show setBit (setBit f pb _) (pb + 1) _ w = f w
  simp only [setBit]
  rw [if_neg hw1, if_neg hw0]

/-! ## §5g. ★★★★★★ THE LIFT — the WHOLE frozen `lookupPP` gadget

All three factors, composed: FACTOR 1 establishes the pp band (§5e), FACTOR 2 reads the table into
the output band (§3–§5d), FACTOR 3 leaves the output band alone (§5f).

⚠ Two honest limits, both structural and both stated rather than hidden:
* This is the `Circ.applyNat` rail.  FACTOR 3 is a MEASURED release and `applyNat` is blind to it;
  §5f is a FRAME, not a value.  The whole gadget is therefore NOT `applyNatDefined`, and
  `CircGround.ground_denote_eq_applyNat` does NOT apply to it — only to its factor-2 prefix.
* `hclean` is a hypothesis on the input state (the pp band starts clean), inherited verbatim from
  `ppBody_value`. -/

/-- **★★★★★★ THE FROZEN `lookupPP` GADGET READS THE LOGICAL TABLE AT THE DECODED ADDRESS.**

The statement is about `Circ.instantiate envD … LookupValue.lookupPPBody` — the gadget as the frozen
environment ships it, anchored by `cascadeCirc_is_the_frozen_middle_factor` (`rfl`, axioms `[]`) —
not about any transcription.

∀ address width `a ≥ 1`, ∀ output count `W`, ∀ logical table, ∀ block base, ∀ layout satisfying the
band conditions, ∀ input state with a clean pp band, ∀ output bit `jOut < W`. -/
theorem lookupPPBody_reads_logical_table (L : Nat → Nat)
    (a W addrBase ppBase posBase posStride tOff : Nat)
    (m : Nat) (fst : Nat → Bool) (jOut : Nat)
    (hk : 1 ≤ a) (halign : tOff % 2 ^ a = 0)
    (hband : addrBase + a ≤ ppBase)
    (hclean : ∀ S, S < 2 ^ a → fst (ppBase + S) = false)
    (hjW : jOut < W) (hstride : 0 < posStride)
    (hdisj : ∀ S' j', S' < 2 ^ a → j' < W → posBase + posStride * j' ≠ ppBase + S') :
    Circ.applyNat (lpEnv a W addrBase ppBase posBase posStride tOff)
        (Circ.instantiate envD (lpArr (moebiusBlock a L)) (m + 8)
          (lpEnv a W addrBase ppBase posBase posStride tOff) lookupPPBody) fst
        (posBase + posStride * jOut)
      = xor (fst (posBase + posStride * jOut))
          ((L (tOff + addrNat a (fun j => fst (addrBase + j)))).testBit jOut) := by
  set env := lpEnv a W addrBase ppBase posBase posStride tOff with henv
  set aenv := lpArr (moebiusBlock a L) with haenv
  set w := posBase + posStride * jOut with hw
  have hzero : (0 : Nat) < 2 ^ a := Nat.two_pow_pos a
  have hw0 : w ≠ ppBase := by
    have := hdisj 0 jOut hzero hjW; simpa using this
  have hwi : ∀ i, i < a → w ≠ ppBase + 2 ^ i := fun i hi =>
    hdisj (2 ^ i) jOut (Nat.pow_lt_pow_right (by omega) hi) hjW
  -- FACTOR 1 : the pp band carries the power products, and the output band is untouched
  have hpp : ∀ S, S < 2 ^ a →
      Circ.applyNat env (Circ.instantiate envD aenv (m + 6 + 1) env
        (Circ.call "powerProduct" [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] MapExpr.idM)) fst
          (ppBase + S) = ppAt a (fun j => fst (addrBase + j)) S :=
    hpp_after_powerProduct aenv (m + 6) env (.var "a") (.var "addrBase") (.var "ppBase")
      fst (by omega) hk hband hclean
  have hF : Circ.applyNat env (Circ.instantiate envD aenv (m + 6 + 1) env
      (Circ.call "powerProduct" [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] MapExpr.idM)) fst w
      = fst w := by
    rw [applyNat_instantiate_powerProduct aenv (m + 6) env (.var "a") (.var "addrBase")
      (.var "ppBase") fst (by omega)]
    exact ppBody_frame_within env a addrBase ppBase hk fst w
      (fun S hS => hdisj S jOut hS hjW)
  -- decompose the three factors
  show Circ.applyNat env (Circ.instantiate envD aenv (m + 8) env
    (Circ.seq (Circ.call "powerProduct" [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] MapExpr.idM)
      (Circ.seq cascadeCirc
        (Circ.call "powerProductRelease"
          [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] MapExpr.idM)))) fst w = _
  rw [FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_instantiate_seq,
    FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_instantiate_seq]
  -- FACTOR 3 : the release does not touch the output band
  rw [show Circ.instantiate envD aenv (m + 6) env
        (Circ.call "powerProductRelease" [GExpr.var "a", GExpr.var "addrBase", GExpr.var "ppBase"] MapExpr.idM)
      = Circ.instantiate envD aenv (m + 5) env
        (relBody (.lit a) (.lit addrBase) (.lit ppBase)) from by
      obtain ⟨g, hg, hp, hb⟩ := envD_powerProductRelease_spec
      rw [FormalRV.Contract.CircIR.instantiate_call envD aenv (m + 5) env _ _ g hg, hp, hb]
      rfl,
    applyNat_instantiate_release_frame aenv (m + 1) env a addrBase ppBase _ w hw0 hwi]
  -- FACTOR 2 : the cascade reads the table
  rw [cascade_reads_logical_table L a W addrBase ppBase posBase posStride tOff envD (m + 2) env _
    (fun j => fst (addrBase + j)) jOut halign hpp hjW hstride hdisj, hF]

/-! ## §5h. ★★★★★★ THE CALL SITE — `Circ.call "lookupPP" […]`, as the frozen program writes it

§5g is about the gadget's BODY.  The frozen program never mentions the body: `gLoop1`,
`gLoop3Step`, `gLoop3`, `gLoop4Step` and `gUnloop3Step` all emit `Circ.call "lookupPP" […]`, and
`Circ.instantiate`'s `.call` arm hands the callee its body with LITERAL arguments substituted in.
This section restates the whole chain at that shape, so the result is quotable where the program
actually is.

The `.var`-pinned versions above are kept: they are what anchors `cascadeCirc` to the frozen
gadget (`cascadeCirc_is_the_frozen_middle_factor`, `rfl`, axioms `[]`), and
`cascadeCirc_is_cascadeCircE` (`rfl`) carries that anchor across. -/

/-- §5's join, at the call-site shape and an arbitrary environment. -/
theorem cascadeL_computes_cascadeSpec (tbl : Nat → Nat)
    (a W ppBase posBase posStride tOff : Nat)
    (genv : GadgetEnv) (m : Nat) (E env : VarEnv) (f : Nat → Bool)
    (addr : Nat → Bool) (jOut : Nat)
    (hpp : ∀ S, S < 2 ^ a → f (ppBase + S) = ppAt a addr S)
    (hjW : jOut < W) (hstride : 0 < posStride)
    (hdisj : ∀ S' j', S' < 2 ^ a → j' < W → posBase + posStride * j' ≠ ppBase + S') :
    Circ.applyNat E
        (Circ.instantiate genv (lpArr tbl) (m + 4) env
          (cascadeCircE (.lit a) (.lit W) (.lit ppBase) (.lit posBase) (.lit posStride)
            (.lit tOff))) f (posBase + posStride * jOut)
      = xor (f (posBase + posStride * jOut)) (cascadeSpec a tbl tOff addr jOut) := by
  rw [cascadeCircL_applyNat, cascadeAction_target tbl a W tOff ppBase posBase posStride f jOut
    hjW hstride hdisj, gatedXor_eq_foldr tbl tOff ppBase jOut f (ppAt a addr) _
      (fun S hS => hpp S (List.mem_range.mp hS))]
  rfl

/-- §5d's headline, at the call-site shape. -/
theorem cascadeL_reads_logical_table (L : Nat → Nat)
    (a W ppBase posBase posStride tOff : Nat)
    (genv : GadgetEnv) (m : Nat) (E env : VarEnv) (fst : Nat → Bool)
    (addr : Nat → Bool) (jOut : Nat)
    (halign : tOff % 2 ^ a = 0)
    (hpp : ∀ S, S < 2 ^ a → fst (ppBase + S) = ppAt a addr S)
    (hjW : jOut < W) (hstride : 0 < posStride)
    (hdisj : ∀ S' j', S' < 2 ^ a → j' < W → posBase + posStride * j' ≠ ppBase + S') :
    Circ.applyNat E
        (Circ.instantiate genv (lpArr (moebiusBlock a L)) (m + 4) env
          (cascadeCircE (.lit a) (.lit W) (.lit ppBase) (.lit posBase) (.lit posStride)
            (.lit tOff))) fst (posBase + posStride * jOut)
      = xor (fst (posBase + posStride * jOut)) ((L (tOff + addrNat a addr)).testBit jOut) := by
  rw [cascadeL_computes_cascadeSpec (moebiusBlock a L) a W ppBase posBase posStride tOff genv m E
    env fst addr jOut hpp hjW hstride hdisj,
    cascadeComputesTable_of_anfRow a (fun x => L (tOff + x)) (moebiusBlock a L) tOff
      (isAnfRow_moebiusBlock a L tOff halign) addr jOut]

/-- **★★★★★★ THE FROZEN PROGRAM'S OWN `lookupPP` CALL READS THE LOGICAL TABLE.**

This is `lookupPPBody_reads_logical_table` moved onto `Circ.call "lookupPP" […]` — the node the
frozen program actually contains.  Nothing is pinned: ∀ address width `a ≥ 1`, ∀ output count `W`,
∀ logical table, ∀ block base, ∀ layout meeting the band conditions, ∀ input state with a clean pp
band, ∀ output bit `jOut < W`, ∀ ambient environment `env`.

⚠ Unchanged scope: this is the `Circ.applyNat` rail, and FACTOR 3's measured release is handled by
a FRAME (§5f), not a value — `applyNat` is blind to it. -/
theorem lookupPP_call_reads_logical_table (L : Nat → Nat)
    (a W addrBase ppBase posBase posStride tOff : Nat)
    (aE WE addrBaseE ppBaseE posBaseE posStrideE tOffE : GExpr)
    (m : Nat) (env : VarEnv) (fst : Nat → Bool) (jOut : Nat)
    (haE : aE.eval env (lpArr (moebiusBlock a L)) = a)
    (hWE : WE.eval env (lpArr (moebiusBlock a L)) = W)
    (haddrE : addrBaseE.eval env (lpArr (moebiusBlock a L)) = addrBase)
    (hppE : ppBaseE.eval env (lpArr (moebiusBlock a L)) = ppBase)
    (hposE : posBaseE.eval env (lpArr (moebiusBlock a L)) = posBase)
    (hstrE : posStrideE.eval env (lpArr (moebiusBlock a L)) = posStride)
    (htoffE : tOffE.eval env (lpArr (moebiusBlock a L)) = tOff)
    (hk : 1 ≤ a) (halign : tOff % 2 ^ a = 0)
    (hband : addrBase + a ≤ ppBase)
    (hclean : ∀ S, S < 2 ^ a → fst (ppBase + S) = false)
    (hjW : jOut < W) (hstride : 0 < posStride)
    (hdisj : ∀ S' j', S' < 2 ^ a → j' < W → posBase + posStride * j' ≠ ppBase + S') :
    Circ.applyNat env
        (Circ.instantiate envD (lpArr (moebiusBlock a L)) (m + 9) env
          (Circ.call "lookupPP"
            [aE, WE, addrBaseE, ppBaseE, posBaseE, posStrideE, tOffE] MapExpr.idM)) fst
        (posBase + posStride * jOut)
      = xor (fst (posBase + posStride * jOut))
          ((L (tOff + addrNat a (fun j => fst (addrBase + j)))).testBit jOut) := by
  set aenv := lpArr (moebiusBlock a L) with haenv
  set w := posBase + posStride * jOut with hw
  have hzero : (0 : Nat) < 2 ^ a := Nat.two_pow_pos a
  have hw0 : w ≠ ppBase := by have := hdisj 0 jOut hzero hjW; simpa using this
  have hwi : ∀ i, i < a → w ≠ ppBase + 2 ^ i := fun i hi =>
    hdisj (2 ^ i) jOut (Nat.pow_lt_pow_right (by omega) hi) hjW
  -- FACTOR 1
  have hpp : ∀ S, S < 2 ^ a →
      Circ.applyNat env (Circ.instantiate envD aenv (m + 6 + 1) env
        (Circ.call "powerProduct" [GExpr.lit a, .lit addrBase, .lit ppBase] MapExpr.idM)) fst
          (ppBase + S) = ppAt a (fun j => fst (addrBase + j)) S :=
    hpp_after_powerProduct aenv (m + 6) env (.lit a) (.lit addrBase) (.lit ppBase)
      fst (by omega) hk hband hclean
  have hF : Circ.applyNat env (Circ.instantiate envD aenv (m + 6 + 1) env
      (Circ.call "powerProduct" [GExpr.lit a, .lit addrBase, .lit ppBase] MapExpr.idM)) fst w = fst w := by
    rw [applyNat_instantiate_powerProduct aenv (m + 6) env (.lit a) (.lit addrBase)
      (.lit ppBase) fst (by omega)]
    exact ppBody_frame_within env a addrBase ppBase hk fst w (fun S hS => hdisj S jOut hS hjW)
  -- the call node hands the body its LITERAL arguments
  obtain ⟨g, hg, hp, hb⟩ : ∃ g, envD.find "lookupPP" = some g
      ∧ g.params = ["a", "W", "addrBase", "ppBase", "posBase", "posStride", "tOff"]
      ∧ g.body = lookupPPBody := ⟨_, rfl, rfl, rfl⟩
  rw [FormalRV.Contract.CircIR.instantiate_call envD aenv (m + 8) env _ _ g hg, hp, hb]
  simp only [List.map_cons, List.map_nil, haE, hWE, haddrE, hppE, hposE, hstrE, htoffE]
  rw [lookupPPBody_substE_literals,
    FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_instantiate_seq,
    FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_instantiate_seq]
  -- FACTOR 3
  rw [show Circ.instantiate envD aenv (m + 6) env
        (Circ.call "powerProductRelease" [GExpr.lit a, .lit addrBase, .lit ppBase] MapExpr.idM)
      = Circ.instantiate envD aenv (m + 5) env
        (relBody (.lit a) (.lit addrBase) (.lit ppBase)) from by
      obtain ⟨g', hg', hp', hb'⟩ := envD_powerProductRelease_spec
      rw [FormalRV.Contract.CircIR.instantiate_call envD aenv (m + 5) env _ _ g' hg', hp', hb']
      rfl,
    applyNat_instantiate_release_frame aenv (m + 1) env a addrBase ppBase _ w hw0 hwi]
  -- FACTOR 2
  rw [cascadeL_reads_logical_table L a W ppBase posBase posStride tOff envD (m + 2) env env _
    (fun j => fst (addrBase + j)) jOut halign hpp hjW hstride hdisj, hF]

/-! ## §5i. ★★★★★★ A REAL CONSUMER — `gLoop1`'s own `lookupPP` call

`l6-discharged-theorems-have-no-consumers` is the standing warning that a discharged theorem which
nothing quotes is not progress.  This section quotes §5h at the argument list `gLoop1` actually
writes — including its COMPOUND row index `tOff + j·2^w1`, which is why §5h had to be stated at
arbitrary `GExpr` arguments rather than literals. -/

/-- ★★★ **THE CALL-SITE ANCHOR.**  `gLoop1`'s frozen body, quoted.  `rfl`, so if the transcription
changes the corollary below fails rather than silently describing a different call.

★ IT DID ITS JOB: this anchor broke when `gLoop1`'s address copy was narrowed to py:123's
TRUNCATED slice, `min w1 (m − j·w1)` — written `w1 − (w1 − (m − j·w1))` because `GExpr` has no
`min` and `.sub` is truncated `Nat` subtraction.  Both cascades carry the narrowed width; the
`lookupPP` address width stays `w1` (the high address wires are clean scratch). -/
theorem gLoop1_body_is_frozen :
    ((envD.filter (·.name == "gLoop1")).map (·.body)).headD Circ.skip
      = Circ.forRange "j" (.lit 0) (.var "W1")
          (Circ.seq
            (Circ.call "cxCascade" [.sub (.var "w1") (.sub (.var "w1") (.sub (.var "m") (.mul (.var "j") (.var "w1")))), .lit 1,
              .add (.var "expBase") (.mul (.var "j") (.var "w1")), .lit 1, .var "addrBase"] MapExpr.idM)
            (Circ.seq
              (Circ.call "lookupPP"
                [.var "w1", .var "D", .var "addrBase", .var "ppBase", .var "dlogBase", .lit 3,
                 .add (.var "tOff") (.mul (.var "j") (.pow (.lit 2) (.var "w1")))] MapExpr.idM)
              (Circ.seq
                (Circ.embed (.var "dlogBase") (Circ.call "gidneyAddNoCarry" [.var "D", .var "cb"] MapExpr.idM))
                (Circ.seq
                  (Circ.call "mxDescending" [.var "D", .var "dlogBase", .lit 3] MapExpr.idM)
                  (Circ.call "cxCascade" [.sub (.var "w1") (.sub (.var "w1") (.sub (.var "m") (.mul (.var "j") (.var "w1")))), .lit 1,
                    .add (.var "expBase") (.mul (.var "j") (.var "w1")), .lit 1,
                    .var "addrBase"] MapExpr.idM))))) := rfl

/-- `gLoop1`'s variable environment, at the names its own body reads. -/
def gLoop1Env (w1 D addrBase ppBase dlogBase tOff j : Nat) : VarEnv :=
  [("w1", w1), ("D", D), ("addrBase", addrBase), ("ppBase", ppBase), ("dlogBase", dlogBase),
   ("tOff", tOff), ("j", j)]

/-- **★★★★★★ `gLoop1`'s WINDOW-`j` LOOKUP READS `lookup1` AT THE DECODED EXPONENT WINDOW.**

The call node is `gLoop1_body_is_frozen`'s second factor, verbatim — compound row index and all.
Output wire `dlogBase + 3·jOut` ends holding its input XORed with bit `jOut` of the logical table at
row `tOff + j·2^w1 + <decoded address>`, which is exactly the row the paper's `lookup1[i,j]` means.

`halign` is discharged from the block alignment `alignUp` provides: adding `j·2^w1` to an aligned
base keeps it aligned. -/
theorem gLoop1_lookupPP_reads_logical_table (L : Nat → Nat)
    (w1 D addrBase ppBase dlogBase tOff j : Nat)
    (m : Nat) (fst : Nat → Bool) (jOut : Nat)
    (hk : 1 ≤ w1) (halign : tOff % 2 ^ w1 = 0)
    (hband : addrBase + w1 ≤ ppBase)
    (hclean : ∀ S, S < 2 ^ w1 → fst (ppBase + S) = false)
    (hjW : jOut < D)
    (hdisj : ∀ S' j', S' < 2 ^ w1 → j' < D → dlogBase + 3 * j' ≠ ppBase + S') :
    Circ.applyNat (gLoop1Env w1 D addrBase ppBase dlogBase tOff j)
        (Circ.instantiate envD (lpArr (moebiusBlock w1 L)) (m + 9)
          (gLoop1Env w1 D addrBase ppBase dlogBase tOff j)
          (Circ.call "lookupPP"
            [.var "w1", .var "D", .var "addrBase", .var "ppBase", .var "dlogBase", .lit 3,
             .add (.var "tOff") (.mul (.var "j") (.pow (.lit 2) (.var "w1")))] MapExpr.idM)) fst
        (dlogBase + 3 * jOut)
      = xor (fst (dlogBase + 3 * jOut))
          ((L (tOff + j * 2 ^ w1 + addrNat w1 (fun i => fst (addrBase + i)))).testBit jOut) :=
  lookupPP_call_reads_logical_table L w1 D addrBase ppBase dlogBase 3 (tOff + j * 2 ^ w1)
    (.var "w1") (.var "D") (.var "addrBase") (.var "ppBase") (.var "dlogBase") (.lit 3)
    (.add (.var "tOff") (.mul (.var "j") (.pow (.lit 2) (.var "w1"))))
    m (gLoop1Env w1 D addrBase ppBase dlogBase tOff j) fst jOut
    rfl rfl rfl rfl rfl rfl rfl
    hk (by rw [Nat.add_mul_mod_self_right]; exact halign)
    hband hclean hjW (by omega) hdisj

/-! ## §5j. THE OTHER CALL SITES

`gLoop1_body_is_frozen` anchors by quoting a whole body, which does not scale to eight sites.  This
section anchors by CENSUS instead: `lookupPPCalls` collects every `lookupPP` argument list a body
contains, so a `rfl` pins exactly the datum the corollaries depend on — and the total-count theorem
is a tripwire that fails if a site is added or removed. -/

/-- Every `lookupPP` argument list a body contains, in order. -/
def lookupPPCalls : Circ → List (List GExpr)
  | .call n args _ => if n == "lookupPP" then [args] else []
  | .seq a b => lookupPPCalls a ++ lookupPPCalls b
  | .ite _ a b => lookupPPCalls a ++ lookupPPCalls b
  | .cif _ b => lookupPPCalls b
  | .ctrl _ b => lookupPPCalls b
  | .embed _ b => lookupPPCalls b
  | .inv b => lookupPPCalls b
  | .forRange _ _ _ b => lookupPPCalls b
  | .forRangeH _ _ _ b => lookupPPCalls b
  | .forRangeDown _ _ b => lookupPPCalls b
  | _ => []

/-- The frozen body of a named gadget. -/
def bodyOf (n : String) : Circ := ((envD.filter (·.name == n)).map (·.body)).headD Circ.skip

/-! ★ **THE COUNT, RESOLVED.**  A `grep` for `gc "lookupPP"` in `Gidney2025Direct.lean` finds
EIGHT occurrences, and the corresponding `= 8` census is NOT a definitional equality — the kernel
rejected it.  The discrepancy is real and worth recording: the occurrence at
`Gidney2025Direct.lean:2313-2317` is inside a `let startup : Circ := …` in a **validation harness**,
not inside any gadget body.  So `envD` holds SEVEN call sites (`gLoop1` 1, `gLoop3Step` 1, `gLoop3`
1, `gLoop4Step` 2, `gUnloop3Step` 2), and the harness is the eighth.

⇒ a textual grep over the frozen file is not a census of the gadget environment. -/

set_option maxRecDepth 8000 in
/-- **★★★ THE COMPLETENESS TRIPWIRE.**  Exactly seven `lookupPP` call sites live in `envD` gadget
bodies.  Non-zero (the corollaries are not about a call that does not occur) and exact (a new site
breaks this `rfl` rather than silently escaping the census below). -/
theorem lookupPP_call_site_count : (envD.map (fun d => (lookupPPCalls d.body).length)).sum = 7 :=
  rfl

theorem gLoop1_lookupPP_args :
    lookupPPCalls (bodyOf "gLoop1")
      = [[.var "w1", .var "D", .var "addrBase", .var "ppBase", .var "dlogBase", .lit 3,
          .add (.var "tOff") (.mul (.var "j") (.pow (.lit 2) (.var "w1")))]] := rfl

theorem gLoop3Step_lookupPP_args :
    lookupPPCalls (bodyOf "gLoop3Step")
      = [[.mul (.lit 2) (.var "w3"), .add (.var "ell") (.lit 1), .var "addrBase", .var "ppBase",
          .var "helpBase", .lit 3, .var "tOff"]] := rfl

/-- `gLoop3Step`'s environment, at the names its `lookupPP` call reads. -/
def gLoop3StepEnv (w3 ell addrBase ppBase helpBase tOff : Nat) : VarEnv :=
  [("w3", w3), ("ell", ell), ("addrBase", addrBase), ("ppBase", ppBase),
   ("helpBase", helpBase), ("tOff", tOff)]

/-- **★★★★★ `gLoop3Step`'s lookup reads the logical table at the decoded address.**  Address width
`2·w3`, output count `ell+1`, output band `helpBase + 3·jOut`. -/
theorem gLoop3Step_lookupPP_reads_logical_table (L : Nat → Nat)
    (w3 ell addrBase ppBase helpBase tOff : Nat)
    (m : Nat) (fst : Nat → Bool) (jOut : Nat)
    (hk : 1 ≤ 2 * w3) (halign : tOff % 2 ^ (2 * w3) = 0)
    (hband : addrBase + 2 * w3 ≤ ppBase)
    (hclean : ∀ S, S < 2 ^ (2 * w3) → fst (ppBase + S) = false)
    (hjW : jOut < ell + 1)
    (hdisj : ∀ S' j', S' < 2 ^ (2 * w3) → j' < ell + 1 → helpBase + 3 * j' ≠ ppBase + S') :
    Circ.applyNat (gLoop3StepEnv w3 ell addrBase ppBase helpBase tOff)
        (Circ.instantiate envD (lpArr (moebiusBlock (2 * w3) L)) (m + 9)
          (gLoop3StepEnv w3 ell addrBase ppBase helpBase tOff)
          (Circ.call "lookupPP"
            [.mul (.lit 2) (.var "w3"), .add (.var "ell") (.lit 1), .var "addrBase", .var "ppBase",
             .var "helpBase", .lit 3, .var "tOff"] MapExpr.idM)) fst (helpBase + 3 * jOut)
      = xor (fst (helpBase + 3 * jOut))
          ((L (tOff + addrNat (2 * w3) (fun i => fst (addrBase + i)))).testBit jOut) :=
  lookupPP_call_reads_logical_table L (2 * w3) (ell + 1) addrBase ppBase helpBase 3 tOff
    (.mul (.lit 2) (.var "w3")) (.add (.var "ell") (.lit 1)) (.var "addrBase") (.var "ppBase")
    (.var "helpBase") (.lit 3) (.var "tOff")
    m (gLoop3StepEnv w3 ell addrBase ppBase helpBase tOff) fst jOut
    rfl rfl rfl rfl rfl rfl rfl hk halign hband hclean hjW (by omega) hdisj

theorem gLoop3_lookupPP_args :
    lookupPPCalls (bodyOf "gLoop3")
      = [[.mul (.lit 2) (.var "w3"), .add (.var "ell") (.lit 1), .var "addrBase", .var "ppBase",
          .add (.var "resBase") (.lit 1), .lit 3, .var "tOff"]] := rfl

/-- `gLoop3`'s environment, at the names its startup `lookupPP` call reads. -/
def gLoop3Env (w3 ell addrBase ppBase resBase tOff : Nat) : VarEnv :=
  [("w3", w3), ("ell", ell), ("addrBase", addrBase), ("ppBase", ppBase),
   ("resBase", resBase), ("tOff", tOff)]

/-- **★★★★★ `gLoop3`'s STARTUP lookup reads the logical table at the decoded address.**  Note the
output band is `resBase + 1 + 3·jOut` — `Q_result`'s VALUE wires, the offset the frozen source
flags at `Gidney2025Direct.lean:920`. -/
theorem gLoop3_lookupPP_reads_logical_table (L : Nat → Nat)
    (w3 ell addrBase ppBase resBase tOff : Nat)
    (m : Nat) (fst : Nat → Bool) (jOut : Nat)
    (hk : 1 ≤ 2 * w3) (halign : tOff % 2 ^ (2 * w3) = 0)
    (hband : addrBase + 2 * w3 ≤ ppBase)
    (hclean : ∀ S, S < 2 ^ (2 * w3) → fst (ppBase + S) = false)
    (hjW : jOut < ell + 1)
    (hdisj : ∀ S' j', S' < 2 ^ (2 * w3) → j' < ell + 1 →
      resBase + 1 + 3 * j' ≠ ppBase + S') :
    Circ.applyNat (gLoop3Env w3 ell addrBase ppBase resBase tOff)
        (Circ.instantiate envD (lpArr (moebiusBlock (2 * w3) L)) (m + 9)
          (gLoop3Env w3 ell addrBase ppBase resBase tOff)
          (Circ.call "lookupPP"
            [.mul (.lit 2) (.var "w3"), .add (.var "ell") (.lit 1), .var "addrBase", .var "ppBase",
             .add (.var "resBase") (.lit 1), .lit 3, .var "tOff"] MapExpr.idM)) fst (resBase + 1 + 3 * jOut)
      = xor (fst (resBase + 1 + 3 * jOut))
          ((L (tOff + addrNat (2 * w3) (fun i => fst (addrBase + i)))).testBit jOut) :=
  lookupPP_call_reads_logical_table L (2 * w3) (ell + 1) addrBase ppBase (resBase + 1) 3 tOff
    (.mul (.lit 2) (.var "w3")) (.add (.var "ell") (.lit 1)) (.var "addrBase") (.var "ppBase")
    (.add (.var "resBase") (.lit 1)) (.lit 3) (.var "tOff")
    m (gLoop3Env w3 ell addrBase ppBase resBase tOff) fst jOut
    rfl rfl rfl rfl rfl rfl rfl hk halign hband hclean hjW (by omega) hdisj

/-- ⚠ **`gLoop4Step` HAS TWO SITES, AND THE SECOND IS INSIDE A `Circ.cif`.**  The census records
that; a corollary for it is NOT written here, because a `cif` body's meaning depends on a CLASSICAL
slot and `Circ.applyNat` sends `cif` to the identity (`GateLang.lean:246`).  Applying §5h under the
`cif` would be claiming a value for a branch this rail cannot see. -/
theorem gLoop4Step_lookupPP_args :
    lookupPPCalls (bodyOf "gLoop4Step")
      = [[.var "w4", .add (.var "f") (.lit 1), .var "addrBase", .var "ppBase", .var "accBase",
          .lit 3, .var "tOff"],
         [.var "w4", .add (.var "f") (.lit 1), .var "addrBase", .var "ppBase", .var "accBase",
          .lit 3, .add (.var "tOff") (.pow (.lit 2) (.var "w4"))]] := rfl

/-- `gLoop4Step`'s environment, at the names its unconditional `lookupPP` call reads. -/
def gLoop4StepEnv (w4 fw addrBase ppBase accBase tOff : Nat) : VarEnv :=
  [("w4", w4), ("f", fw), ("addrBase", addrBase), ("ppBase", ppBase),
   ("accBase", accBase), ("tOff", tOff)]

/-- **★★★★★ `gLoop4Step`'s UNCONDITIONAL lookup reads the logical table at the decoded address.**
Address width `w4`, output count `f+1`, output band `accBase + 3·jOut`.

⚠ This is the FIRST of `gLoop4Step`'s two sites.  The second is inside a `Circ.cif` and is
deliberately not consumed — see `gLoop4Step_lookupPP_args`. -/
theorem gLoop4Step_lookupPP_reads_logical_table (L : Nat → Nat)
    (w4 fw addrBase ppBase accBase tOff : Nat)
    (m : Nat) (fst : Nat → Bool) (jOut : Nat)
    (hk : 1 ≤ w4) (halign : tOff % 2 ^ w4 = 0)
    (hband : addrBase + w4 ≤ ppBase)
    (hclean : ∀ S, S < 2 ^ w4 → fst (ppBase + S) = false)
    (hjW : jOut < fw + 1)
    (hdisj : ∀ S' j', S' < 2 ^ w4 → j' < fw + 1 → accBase + 3 * j' ≠ ppBase + S') :
    Circ.applyNat (gLoop4StepEnv w4 fw addrBase ppBase accBase tOff)
        (Circ.instantiate envD (lpArr (moebiusBlock w4 L)) (m + 9)
          (gLoop4StepEnv w4 fw addrBase ppBase accBase tOff)
          (Circ.call "lookupPP"
            [.var "w4", .add (.var "f") (.lit 1), .var "addrBase", .var "ppBase", .var "accBase",
             .lit 3, .var "tOff"] MapExpr.idM)) fst (accBase + 3 * jOut)
      = xor (fst (accBase + 3 * jOut))
          ((L (tOff + addrNat w4 (fun i => fst (addrBase + i)))).testBit jOut) :=
  lookupPP_call_reads_logical_table L w4 (fw + 1) addrBase ppBase accBase 3 tOff
    (.var "w4") (.add (.var "f") (.lit 1)) (.var "addrBase") (.var "ppBase") (.var "accBase")
    (.lit 3) (.var "tOff")
    m (gLoop4StepEnv w4 fw addrBase ppBase accBase tOff) fst jOut
    rfl rfl rfl rfl rfl rfl rfl hk halign hband hclean hjW (by omega) hdisj

/-- **★ `gUnloop3Step`'s FIRST site is ARGUMENT-IDENTICAL to `gLoop3Step`'s.**  So
`gLoop3Step_lookupPP_reads_logical_table` — which is stated about the CALL NODE, not about the
enclosing gadget — already covers it verbatim; no second corollary is needed, and stating one
would be duplication.  The second site is inside a `Circ.cif`, like `gLoop4Step`'s. -/
theorem gUnloop3Step_lookupPP_args :
    lookupPPCalls (bodyOf "gUnloop3Step")
      = [[.mul (.lit 2) (.var "w3"), .add (.var "ell") (.lit 1), .var "addrBase", .var "ppBase",
          .var "helpBase", .lit 3, .var "tOff"],
         [.mul (.lit 2) (.var "w3"), .add (.var "ell") (.lit 1), .var "addrBase", .var "ppBase",
          .var "helpBase", .lit 3,
          .add (.var "tOff") (.pow (.lit 2) (.mul (.lit 2) (.var "w3")))]] := rfl

/-- ...and that identity is machine-checked, not asserted: the two argument lists are equal. -/
theorem gUnloop3Step_first_site_is_gLoop3Step_site :
    (lookupPPCalls (bodyOf "gUnloop3Step")).head? = (lookupPPCalls (bodyOf "gLoop3Step")).head? :=
  rfl

/-! ## §5k. `cxCascade` AT THE CALL-SITE SHAPE — the address load

`gLoop1`'s window-`j` step is `cxCascade ⨾ lookupPP ⨾ cxCascade`: the leading cascade COPIES
exponent window `j` into the address band, and the trailing one uncopies it.  §5i's corollaries say
the table is read at `addrNat` of the ADDRESS BAND; connecting that to the exponent window needs
the cascade's own value and frame at the shape `instantiate` delivers.

★ Measured first (`.recycle_design/validate_gloop1_window_read.py`, 300/300): the sandwich reads
`T[tOff + j·2^w1 + window_j]`, the leading copy is load-bearing (36/60 trials differ without it),
and the trailing copy restores the address band.  ⚠ That experiment also showed the output band and
the ADDRESS band need NO disjointness — so no such hypothesis appears below.

★ Reuse: `Inline.cxCascadeBodyG` (`:2413`) and `cxCascadeBodyG_applyNat` (`:2426`) already
generalise the body over its five `GExpr`s — the same lesson `substE-instantiate-commutation-is-false`
records for the cascade, learned here first.  Nothing about CX cascades is re-proved. -/

/-- **THE `substE` BRIDGE for `cxCascade`.**  Substituting literal arguments (what
`Circ.instantiate`'s `.call` arm does) and running at ANY environment is running the shipped body at
its own literal parameter environment.  Both sides go through `Inline.cxCascadeBodyG_applyNat` to the
same verified `Gate` cascade. -/
theorem applyNat_substE_cxCascade (E : VarEnv) (n cS cB tS tB : Nat) (f : Nat → Bool) :
    Circ.applyNat E (FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody.substE
        (["n", "cStride", "cBase", "tStride", "tBase"].zip
          [GExpr.lit n, .lit cS, .lit cB, .lit tS, .lit tB])) f
      = Circ.applyNat [("n", n), ("cStride", cS), ("cBase", cB), ("tStride", tS), ("tBase", tB)]
          FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody f := by
  rw [FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_applyNat' n cS cB tS tB f]
  exact FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBodyG_applyNat E
    (.lit n) (.lit cB) (.lit cS) (.lit tB) (.lit tS) n cB cS tB tS f rfl (fun _ => rfl)
    (fun _ => rfl)

theorem envD_cxCascade_spec :
    ∃ g, envD.find "cxCascade" = some g
      ∧ g.params = ["n", "cStride", "cBase", "tStride", "tBase"]
      ∧ g.body = FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody :=
  ⟨_, rfl, rfl, rfl⟩

theorem depth_cxCascadeBody :
    depth FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody = 1 := rfl

/-- **★★★★ THE INSTANTIATED `cxCascade` CALL, REDUCED.**  At the call-site shape and any ambient
environment, running the instantiated call is running the shipped body at its literal parameters —
so `Inline.cxCascadeBody_target_value` and `_frame` apply to it unchanged. -/
theorem applyNat_instantiate_cxCascade (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (nE cSE cBE tSE tBE : GExpr) (f : Nat → Bool) (hfuel : 1 < fuel) :
    Circ.applyNat env (Circ.instantiate envD aenv (fuel + 1) env
        (Circ.call "cxCascade" [nE, cSE, cBE, tSE, tBE] MapExpr.idM)) f
      = Circ.applyNat
          [("n", nE.eval env aenv), ("cStride", cSE.eval env aenv), ("cBase", cBE.eval env aenv),
           ("tStride", tSE.eval env aenv), ("tBase", tBE.eval env aenv)]
          FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody f := by
  obtain ⟨g, hg, hp, hb⟩ := envD_cxCascade_spec
  rw [FormalRV.Contract.CircIR.instantiate_call envD aenv fuel env _ _ g hg, hp, hb]
  rw [applyNat_instantiate_eq envD aenv fuel _ rfl rfl
    (by rw [depth_substE, depth_cxCascadeBody]; omega) env f]
  exact applyNat_substE_cxCascade env _ _ _ _ _ f

/-- **★★★★ THE ADDRESS LOAD.**  After `gLoop1`'s leading cascade, address wire `addrBase + i` holds
its input XORed with exponent wire `expBase + j·w1 + i`.  With a CLEAN address band that is exactly
the exponent window's bit `i` — which is what makes the row index the window. -/
theorem gLoop1_cxCascade_loads_window (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (w1 expBase addrBase j : Nat) (f : Nat → Bool) (hfuel : 1 < fuel)
    (hdisj : ∀ p q, p < w1 → q < w1 → expBase + j * w1 + 1 * p ≠ addrBase + 1 * q)
    (i : Nat) (hi : i < w1) :
    Circ.applyNat env (Circ.instantiate envD aenv (fuel + 1) env
        (Circ.call "cxCascade"
          [.lit w1, .lit 1, .lit (expBase + j * w1), .lit 1, .lit addrBase] MapExpr.idM)) f (addrBase + 1 * i)
      = xor (f (addrBase + 1 * i)) (f (expBase + j * w1 + 1 * i)) := by
  rw [applyNat_instantiate_cxCascade aenv fuel env _ _ _ _ _ f hfuel]
  exact FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_target_value
    w1 1 (expBase + j * w1) 1 addrBase f (fun p q _ _ hpq => by omega) hdisj i hi

/-- **★★★★ THE ADDRESS BAND IS RESTORED.**  The trailing cascade is the same gadget, so a wire
outside the address band is untouched by either copy — the frame that lets windows compose. -/
theorem gLoop1_cxCascade_frame (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (w1 expBase addrBase j : Nat) (f : Nat → Bool) (hfuel : 1 < fuel)
    (p : Nat) (hp : ∀ i, i < w1 → p ≠ addrBase + 1 * i) :
    Circ.applyNat env (Circ.instantiate envD aenv (fuel + 1) env
        (Circ.call "cxCascade"
          [.lit w1, .lit 1, .lit (expBase + j * w1), .lit 1, .lit addrBase] MapExpr.idM)) f p = f p := by
  rw [applyNat_instantiate_cxCascade aenv fuel env _ _ _ _ _ f hfuel]
  exact FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.cxCascadeBody_frame
    w1 1 (expBase + j * w1) 1 addrBase f p hp

/-! ## §5l. ★★★★★ THE ADDRESS IS THE EXPONENT WINDOW

The last link in `gLoop1`'s sandwich: §5i says the table is read at `addrNat` of the ADDRESS band;
this says that after the leading cascade, that `addrNat` IS `WindowedArith.window w1 e j`.

★ REUSE, not re-derivation.  This is the idiom `GidneyRunwayMul.lean:217-225` already established
for the runway multiplier's own address decode — `window_testBit` to identify the bits, then
`decodeReg_eq_mod_of_testBit` + `Nat.mod_eq_of_lt (window_lt …)` to identify the value.  Nothing
about windowed decoding is proved here.

★ Measured first (`.recycle_design/validate_addr_decode_window.py`): (A) 2000/2000, (B) 2000/2000.
The experiment also fixed the hypothesis set:
  * a DIRTY address band gives `window XOR dirt` (400/400) — so `hclean` is load-bearing, and the
    failure is attributable to exactly the junk it forbids (the cascade XORs, it does not overwrite);
  * ⚠ NO upper bound on the exponent is needed (600/600 with a deliberately oversized `e`) —
    `window` already truncates, so no `e < 2^…` hypothesis appears below. -/

/-- **(A) The address band carries the window's bits.** -/
theorem gLoop1_addr_bits_are_window (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (w1 expBase addrBase j e : Nat) (f : Nat → Bool) (hfuel : 1 < fuel)
    (hexp : ∀ k, k < w1 * (j + 1) → f (expBase + k) = e.testBit k)
    (hclean : ∀ i, i < w1 → f (addrBase + 1 * i) = false)
    (hdisj : ∀ p q, p < w1 → q < w1 → expBase + j * w1 + 1 * p ≠ addrBase + 1 * q)
    (i : Nat) (hi : i < w1) :
    Circ.applyNat env (Circ.instantiate envD aenv (fuel + 1) env
        (Circ.call "cxCascade"
          [.lit w1, .lit 1, .lit (expBase + j * w1), .lit 1, .lit addrBase] MapExpr.idM)) f (addrBase + 1 * i)
      = (FormalRV.Shor.WindowedArith.window w1 e j).testBit i := by
  rw [gLoop1_cxCascade_loads_window aenv fuel env w1 expBase addrBase j f hfuel hdisj i hi,
    hclean i hi, Bool.false_xor,
    show expBase + j * w1 + 1 * i = expBase + (j * w1 + i) by ring,
    hexp (j * w1 + i) (by have h : w1 * (j + 1) = j * w1 + w1 := by ring
                          omega),
    FormalRV.Shor.WindowedCircuit.window_testBit w1 e j i hi]

/-- **★★★★★ (B) THE DECODED ADDRESS IS THE EXPONENT WINDOW.**  Composed with §5i's
`gLoop1_lookupPP_reads_logical_table`, this is the statement `lookup1[i,j]` is supposed to have:
the row read is `tOff + j·2^w1 + window w1 e j`. -/
theorem gLoop1_addr_decodes_to_window (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (w1 expBase addrBase j e : Nat) (f : Nat → Bool) (hfuel : 1 < fuel)
    (hexp : ∀ k, k < w1 * (j + 1) → f (expBase + k) = e.testBit k)
    (hclean : ∀ i, i < w1 → f (addrBase + 1 * i) = false)
    (hdisj : ∀ p q, p < w1 → q < w1 → expBase + j * w1 + 1 * p ≠ addrBase + 1 * q) :
    addrNat w1 (fun i =>
        Circ.applyNat env (Circ.instantiate envD aenv (fuel + 1) env
          (Circ.call "cxCascade"
            [.lit w1, .lit 1, .lit (expBase + j * w1), .lit 1, .lit addrBase] MapExpr.idM)) f
          (addrBase + 1 * i))
      = FormalRV.Shor.WindowedArith.window w1 e j := by
  show FormalRV.BQAlgo.decodeReg (fun i => i) w1 _ = _
  rw [FormalRV.BQAlgo.BabbushQROM.decodeReg_eq_mod_of_testBit (fun i => i) w1
      (FormalRV.Shor.WindowedArith.window w1 e j) _
      (fun i hi => gLoop1_addr_bits_are_window aenv fuel env w1 expBase addrBase j e f hfuel
        hexp hclean hdisj i hi),
    Nat.mod_eq_of_lt (FormalRV.Shor.WindowedArith.window_lt w1 e j)]

/-! ## §5m. THE `cxCascade ⨾ lookupPP` PREFIX — address load then table read

⚠⚠⚠ **READ THE SCOPE BEFORE QUOTING.**  An adversarial audit of this section returned OVERSTATED on
two of three lenses.  The Lean below is true and non-vacuous; an earlier version of this header
called it "`gLoop1`'s window-`j` read", and that was **wrong**.  The corrected scope:

* **This is TWO of `gLoop1`'s FIVE body factors, and the missing three HIT THE CLAIMED WIRE.**
  The frozen body (`gLoop1_body_is_frozen`) is
  `forRange "j" 0 W1 (cxCascade ⨾ lookupPP ⨾ embed dlogBase (gidneyAddNoCarry …) ⨾ mxDescending …
   ⨾ cxCascade)`.  Factor 3 is VISIBLE to `applyNat` and writes the dlog band
  (`gidneyFirst`'s `CX 2 3`, `gidneyInterior`'s `CX (3i+2) (3(i+1))`).  Factor 4,
  `mxDescending [D, dlogBase, 3]`, MEASURES AND CLEARS every `dlogBase + 3·k` for `k < D` — and
  `hjW : jOut < D` puts the wire below squarely inside it.  So the wire does **not** "end holding"
  this value after `gLoop1`'s step; it holds it only after the PREFIX.
* **It is not a subterm of the frozen body.**  `seq A B` is not a subterm of
  `seq A (seq B (seq C …))`, and the statement is at `.lit` arguments outside the `forRange`.
  `gLoop1_body_is_frozen` and `gLoop1_lookupPP_reads_logical_table` are not quoted by it.
* **`applyNat` rail only.**  The instantiated term is NOT `applyNatDefined` (`lookupPP` inlines
  through `powerProductRelease`'s `H ⨾ measure ⨾ cif (CZ ⨾ X)`), so it does not transport to
  `Circ.denote`, and the release's `CZ` phase kickback is unmodelled.
* **`L` and `tOff` are ARBITRARY.**  Nothing here says `L` is `logicalAt` or that the row is the
  paper's `lookup1[i,j]`; the round index `i` does not appear.  The table supplied is
  `moebiusBlock w1 L` — a UNIFORM-width transform — whereas `Gidney2025Direct.tableAt` recomputes
  `addrWidthAt` per entry; they agree only inside a block (`tableAt_eq_moebiusBlock`).
* `hexp` constrains windows `0..j`, not just window `j`.

⚠ `hdlogAddr` is needed HERE but NOT for the full three-factor sandwich: the trailing `cxCascade`
restores the address band, which is why `.recycle_design/validate_gloop1_window_read.py` E4 found
the dlog/address overlap harmless end-to-end. -/

/-- **★★★★ THE PREFIX'S TABLE READ.**  On the `applyNat` rail, after the instantiated
`cxCascade ⨾ lookupPP` prefix at literal arguments, wire `dlogBase + 3·jOut` carries its input XORed
with bit `jOut` of `L` at row `tOff + j·2^w1 + window w1 e j`.

∀ window width `w1 ≥ 1`, ∀ output count `D`, ∀ table `L`, ∀ exponent `e`, ∀ window index `j`,
∀ layout meeting the band conditions.  ⚠ See §5m's header for what this is NOT. -/
theorem cxCascade_lookupPP_prefix_reads_exponent_window (L : Nat → Nat)
    (w1 D expBase addrBase ppBase dlogBase tOff j e : Nat)
    (m : Nat) (env : VarEnv) (fst : Nat → Bool) (jOut : Nat)
    (hk : 1 ≤ w1) (halign : tOff % 2 ^ w1 = 0)
    (hband : addrBase + w1 ≤ ppBase)
    (hexp : ∀ k, k < w1 * (j + 1) → fst (expBase + k) = e.testBit k)
    (haddrClean : ∀ i, i < w1 → fst (addrBase + 1 * i) = false)
    (hppClean : ∀ S, S < 2 ^ w1 → fst (ppBase + S) = false)
    (hjW : jOut < D)
    (hdisj : ∀ S' j', S' < 2 ^ w1 → j' < D → dlogBase + 3 * j' ≠ ppBase + S')
    (hexpAddr : ∀ p q, p < w1 → q < w1 → expBase + j * w1 + 1 * p ≠ addrBase + 1 * q)
    (hdlogAddr : ∀ i, i < w1 → dlogBase + 3 * jOut ≠ addrBase + 1 * i) :
    Circ.applyNat env (Circ.instantiate envD (lpArr (moebiusBlock w1 L)) (m + 10) env
        (Circ.seq
          (Circ.call "cxCascade"
            [.lit w1, .lit 1, .lit (expBase + j * w1), .lit 1, .lit addrBase] MapExpr.idM)
          (Circ.call "lookupPP"
            [.lit w1, .lit D, .lit addrBase, .lit ppBase, .lit dlogBase, .lit 3,
             .lit (tOff + j * 2 ^ w1)] MapExpr.idM))) fst (dlogBase + 3 * jOut)
      = xor (fst (dlogBase + 3 * jOut))
          ((L (tOff + j * 2 ^ w1 + FormalRV.Shor.WindowedArith.window w1 e j)).testBit jOut) := by
  set aenv := lpArr (moebiusBlock w1 L) with haenv
  rw [FormalRV.Shor.ProgramAdapters.Gidney2025.Inline.applyNat_instantiate_seq]
  set f1 := Circ.applyNat env (Circ.instantiate envD aenv (m + 9) env
    (Circ.call "cxCascade"
      [GExpr.lit w1, .lit 1, .lit (expBase + j * w1), .lit 1, .lit addrBase] MapExpr.idM)) fst with hf1
  -- the address load leaves the pp band clean …
  have hppClean1 : ∀ S, S < 2 ^ w1 → f1 (ppBase + S) = false := by
    intro S hS
    rw [hf1, gLoop1_cxCascade_frame aenv (m + 8) env w1 expBase addrBase j fst (by omega)
      (ppBase + S) (fun i hi => by omega)]
    exact hppClean S hS
  -- … and the output wire untouched …
  have hdlog1 : f1 (dlogBase + 3 * jOut) = fst (dlogBase + 3 * jOut) := by
    rw [hf1]
    exact gLoop1_cxCascade_frame aenv (m + 8) env w1 expBase addrBase j fst (by omega)
      (dlogBase + 3 * jOut) hdlogAddr
  -- … and puts the exponent window on the address band
  have haddr1 : addrNat w1 (fun i => f1 (addrBase + i))
      = FormalRV.Shor.WindowedArith.window w1 e j := by
    have h := gLoop1_addr_decodes_to_window aenv (m + 8) env w1 expBase addrBase j e fst
      (by omega) hexp haddrClean hexpAddr
    simpa [Nat.one_mul] using h
  rw [lookupPP_call_reads_logical_table L w1 D addrBase ppBase dlogBase 3 (tOff + j * 2 ^ w1)
    (.lit w1) (.lit D) (.lit addrBase) (.lit ppBase) (.lit dlogBase) (.lit 3)
    (.lit (tOff + j * 2 ^ w1)) m env f1 jOut rfl rfl rfl rfl rfl rfl rfl hk
    (by rw [Nat.add_mul_mod_self_right]; exact halign) hband hppClean1 hjW (by omega) hdisj,
    haddr1, hdlog1]

/-! ## §5n. ★★★★★ THE `denote` RAIL'S FIRST CONSUMER — `mxDescending` CLEARS ITS BAND

`CircGround.denote_instantiate_eq` opened the rail; a rail with no consumer is not progress
(`l6-discharged-theorems-have-no-consumers`).  This is its first use, on the simplest
measurement-bearing gadget in the environment.

★ The contrast is the point.  On the `applyNat` rail `mxDescending` is the IDENTITY
(`CircGround.inert`, `mxDescending_is_off_the_applyNat_rail`) — it does not clear anything, because
`applyNat` cannot see a measurement.  On the `denote` rail it provably drives every wire of its band
to `false`.  That gap is exactly the 27-gadget boundary `Inline.lean:892-905` measured.

⚠⚠ **SCOPE.**  `Circ.denote` is blind to `H` as well (`ArrEnvIrrelevance.denote_congr`'s `H` arm is
`rfl`).  So this is the MEASURE-AND-RESET half of `mx_rz`, on a basis state — NOT its X-basis
character, and not a statement about a superposed input.  The X-basis content lives on the density
rail (`Direct/Release.lean`'s `mxChan_kraus`). -/

theorem mxDescending_body_is_frozen :
    bodyOf "mxDescending"
      = Circ.forRange "k" (.lit 0) (.var "W")
          (Circ.seq
            (Circ.H (.add (.var "base")
              (.mul (.var "stride") (.sub (.sub (.var "W") (.lit 1)) (.var "k")))))
            (Circ.mz (.add (.var "base")
              (.mul (.var "stride") (.sub (.sub (.var "W") (.lit 1)) (.var "k")))))) := rfl

theorem mxDescending_noCall : (bodyOf "mxDescending").noCall = true := rfl

theorem depth_mxDescending : depth (bodyOf "mxDescending") = 4 := rfl

/-- One release cell drives its own wire to `false` and leaves every other wire alone. -/
private theorem mx_cell_denote (env : VarEnv) (aenv : ArrEnv) (w p : Nat)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv (Circ.seq (Circ.H (.lit w)) (Circ.mz (.lit w))) s).1 p
      = if p = w then false else s.1 p := by
  show (Circ.denote env aenv (Circ.mz (.lit w)) (Circ.denote env aenv (Circ.H (.lit w)) s)).1 p = _
  rw [show Circ.denote env aenv (Circ.H (.lit w)) s = s from rfl,
    FormalRV.Shor.ProgramAdapters.CircEGateBridge.denote_mz env aenv (.lit w) s]
  simp [Function.update_apply, GExpr.eval]

/-- **★★★★★ THE RELEASE CLEARS ITS WIRE — the `denote` rail's first consumer.**

At `W = 1` the gadget is one cell, and this is the statement `applyNat` provably CANNOT make:
`mxDescending_is_off_the_applyNat_rail` plus `CircGround.applyNat_instantiate_inert` say the same
circuit is the IDENTITY on that rail.  Same term, same instantiation, two rails, opposite answers —
which is the whole reason the 27 measurement-bearing gadgets need `denote`.

⚠ Stated at `W = 1` only.  The ∀-`W` band version needs a reusable "fold of clearing cells" lemma
(each cell clears its own wire; later cells miss it, by injectivity of `k ↦ base + stride*(W-1-k)`
for `stride > 0`).  That lemma does not exist yet and is NOT claimed here — see the note below. -/
theorem denote_instantiate_mxDescending_clears_one (aenv : ArrEnv) (fuel : Nat) (env : VarEnv)
    (base stride : Nat) (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv (Circ.instantiate envD aenv (fuel + 6) env
      (Circ.call "mxDescending" [.lit 1, .lit base, .lit stride] MapExpr.idM)) s).1 base = false := by
  obtain ⟨g, hg, hp, hb⟩ : ∃ g, envD.find "mxDescending" = some g
      ∧ g.params = ["W", "base", "stride"] ∧ g.body = bodyOf "mxDescending" := ⟨_, rfl, rfl, rfl⟩
  rw [FormalRV.Contract.CircIR.instantiate_call envD aenv (fuel + 5) env _ _ g hg, hp, hb,
    denote_instantiate_eq envD aenv (fuel + 5) _ rfl
      (by rw [depth_substE, depth_mxDescending]; omega) env s]
  show (Circ.denote (("k", 0 + 0) :: env) aenv
      (Circ.seq (Circ.H (.lit base)) (Circ.mz (.lit base))) s).1 base = false
  rw [mx_cell_denote (("k", 0 + 0) :: env) aenv base base s, if_pos rfl]

/-- ⚠ **THE ∀-`W` VERSION IS NOT PROVED.**  Named so the `W = 1` case above cannot be quoted as the
band statement.  It is true (`Release.lean`'s density column establishes the analogous fact for the
whole descending sweep), but the `denote`-rail proof needs a clearing-fold lemma this file does not
have. -/
def MxDescendingClearsBand : Prop :=
  ∀ (aenv : ArrEnv) (fuel : Nat) (env : VarEnv) (W base stride : Nat)
    (s : (Nat → Bool) × (Nat → Bool)), 0 < stride → ∀ t, t < W →
      (Circ.denote env aenv (Circ.instantiate envD aenv (fuel + 6) env
        (Circ.call "mxDescending" [.lit W, .lit base, .lit stride] MapExpr.idM)) s).1 (base + stride * t)
        = false


/-! ## §6. ANTI-VACUITY and ATTRIBUTABLE NEGATIVE CONTROLS -/

/-- **The instantiated cascade is ground**, so `CircGround.ground_denote_eq_applyNat` applies to it
and the `applyNat` reading above is the same as `Circ.denote`'s. -/
theorem cascadeCirc_instantiates_ground (tbl : Nat → Nat)
    (a W addrBase ppBase posBase posStride tOff : Nat) (genv : GadgetEnv) (m : Nat) :
    ground (Circ.instantiate genv (lpArr tbl) (m + 4)
      (lpEnv a W addrBase ppBase posBase posStride tOff) cascadeCirc) = true :=
  ground_instantiate genv (lpArr tbl) (m + 4) cascadeCirc rfl
    (by have h : depth cascadeCirc = 3 := rfl; omega) _

/-- **NON-VACUITY: the theorem's conclusion is not the identity.**  At `a = 1`, `W = 1`, the
all-ones table and an input state where only the pp wire `ppBase = 5` is set, output wire `10` is
FLIPPED — the table bit is set, so the XOR fires. -/
theorem cascade_is_not_the_identity :
    cascadeAction (fun _ => 1) 1 1 0 5 10 3 (fun w => w == 5) (10 + 3 * 0) = true := rfl

/-- ...and the SAME cascade leaves the output alone when the table bit is clear — so the table is
genuinely being read, not ignored.  The two controls differ ONLY in the table, which is what makes
the difference attributable to the table read. -/
theorem cascade_reads_the_table :
    cascadeAction (fun _ => 0) 1 1 0 5 10 3 (fun w => w == 5) (10 + 3 * 0) = false := rfl

/-- **★★★★★ THE HYPOTHESIS BUNDLE IS JOINTLY SATISFIABLE.**  Not a formality: an earlier draft of
this module stated `hdisj` UNBOUNDED, which `unbounded_disjointness_is_unsatisfiable` shows is
inconsistent with `hstride` — every theorem in §4/§5 would have been vacuous.  This exhibits a
concrete layout satisfying `hjW`, `hstride` and `hdisj` together, at `a = 2`, `W = 3`, pp band
`[16, 20)`, output band `0, 3, 6` — the pp band ABOVE the output band, which is the arrangement the
unbounded form could not have. -/
theorem hypotheses_are_jointly_satisfiable :
    (1 : Nat) ≤ 2                                        -- hk    : 1 ≤ a
      ∧ (0 : Nat) % 2 ^ 2 = 0                            -- halign
      ∧ (0 : Nat) + 2 ≤ 16                               -- hband : addrBase + a ≤ ppBase
      ∧ (0 : Nat) < 3                                    -- hstride
      ∧ (∀ S' j', S' < 2 ^ 2 → j' < 3 → (0 : Nat) + 3 * j' ≠ 16 + S') := by
  refine ⟨by omega, rfl, by omega, by omega, fun S' j' hS hj => by omega⟩

/-- **★★ …and it is ALSO satisfiable with the OUTPUT BAND ABOVE THE PP BAND** — address `[0,2)`,
pp band `[8,12)`, output band `16, 19, 22`.  This is what dropping `hbelow` bought:
`ppBody_frame_within` is two-sided, so the lift no longer forces the output register to sit under
the scratch block, and it is quotable at either ordering.  (Under the old `hbelow` this layout was
inadmissible.) -/
theorem hypotheses_satisfiable_with_output_above_pp :
    (1 : Nat) ≤ 2 ∧ (0 : Nat) % 2 ^ 2 = 0 ∧ (0 : Nat) + 2 ≤ 8
      ∧ (0 : Nat) < 3
      ∧ (∀ S' j', S' < 2 ^ 2 → j' < 3 → (16 : Nat) + 3 * j' ≠ 8 + S')
      ∧ ¬ ((16 : Nat) + 3 * 0 < 8) := by
  refine ⟨by omega, rfl, by omega, by omega, fun S' j' hS hj => by omega, by omega⟩

/-- **★★★★★ …and the UNBOUNDED form of `hdisj` is UNSATISFIABLE with `hstride`.**  With a nonzero
stride the output band is unbounded, so it always eventually meets `ppBase + S` for some `S`.  An
earlier draft of this module carried exactly that hypothesis; this control is the reason it does
not any more, and is the shape `bundle-inhabited-but-step-unsatisfiable` warns about. -/
theorem unbounded_disjointness_is_unsatisfiable :
    ¬ ∃ (posBase ppBase posStride : Nat), 0 < posStride
        ∧ ∀ S j, posBase + posStride * j ≠ ppBase + S := by
  rintro ⟨posBase, ppBase, posStride, hs, h⟩
  have hle : ppBase ≤ posStride * ppBase := Nat.le_mul_of_pos_left ppBase hs
  exact h (posBase + posStride * ppBase - ppBase) ppBase (by omega)

/-- **★★★ THE ATTRIBUTABLE NEGATIVE CONTROL for `hdisj`.**  Point the output band AT the pp band
(`posBase = ppBase = 0`, `posStride = 1`) at `a = 2`, `W = 3`, table `≡ 7`.  Then the cascade's own
writes feed its later reads, and §4's closed form FAILS: the circuit leaves `false` on wire `1`
where `gatedXor` predicts `true`.  So `hdisj` is load-bearing, and the failure is attributable to
exactly the aliasing it forbids.  Both sides are computed, not merely asserted unequal. -/
theorem hdisj_is_load_bearing :
    cascadeAction (fun _ => 7) 2 3 0 0 0 1 (fun _ => true) 1 = false
      ∧ gatedXor (fun _ => 7) 0 0 1 (fun _ => true) (List.range (2 ^ 2)) true = true :=
  ⟨rfl, rfl⟩

/-- ...and the layout that control uses is exactly the one `hdisj` rejects — at the SAME bounded
form the theorems now carry (`a = 2`, `W = 3`), so the refutation is attributable to the live
hypothesis and not to a stronger one. -/
theorem the_excluded_layout :
    ¬ (∀ S' j', S' < 2 ^ 2 → j' < 3 → (0 : Nat) + 1 * j' ≠ 0 + S') := by
  intro h; exact h 0 0 (by omega) (by omega) rfl

/-- **★★★ THE ATTRIBUTABLE NEGATIVE CONTROL for `halign` (§5c).**  Take the all-ones logical table,
`a = 1`, and the mask `{0}` (address value `1`).  The `isAnfRow` right-hand side is
`xor (L _).testBit 0 (L _).testBit 0 = false` for BOTH block bases.  At the aligned base `tOff = 0`
the transform agrees (`false`); at the UNALIGNED base `tOff = 1` it returns `true`, because
`moebiusBlock` recovers the cube base as `z - z % 2^a` and at `z = 2` that is `2`, not `1` — so the
transform inverts against the wrong cube, exactly as `Gidney2025Direct.lean:383-386` warns.  Both
sides are computed, not asserted unequal. -/
theorem halign_is_load_bearing :
    (1 : Nat) % 2 ^ 1 = 1
      ∧ (moebiusBlock 1 (fun _ => 1) (0 + 1)).testBit 0 = false
      ∧ (moebiusBlock 1 (fun _ => 1) (1 + 1)).testBit 0 = true := ⟨rfl, rfl, rfl⟩

/-- ...and the aligned base the control compares against really does satisfy `halign`. -/
theorem the_aligned_base : (0 : Nat) % 2 ^ 1 = 0 := rfl

/-- **★★★★★ `isAnfRow_tableAt`'s TWO LAYOUT HYPOTHESES ARE SATISFIED BY THE FROZEN LAYOUT.**

Without this the theorem could have been unquotable — hypotheses about `addrWidthAt` and block
alignment that no real configuration meets.  At `w1=w3=w4=1, W1=W3a=W3b=W4=2` the frozen offsets
give `offL3c = 4` and `primeStride = 96`, so loop-1's band is `[0,4)` at address width `1`, holding
two `2`-aligned cubes at `0` and `2`.  Both cubes satisfy both hypotheses, by computation. -/
theorem isAnfRow_tableAt_hypotheses_hold_at_the_frozen_layout :
    (0 : Nat) % 2 ^ 1 = 0
      ∧ (∀ m, m < 2 ^ 1 →
          FormalRV.Shor.Program.Gidney2025Direct.addrWidthAt 1 1 1 2 2 2 2 (0 + m) = 1)
      ∧ (2 : Nat) % 2 ^ 1 = 0
      ∧ (∀ m, m < 2 ^ 1 →
          FormalRV.Shor.Program.Gidney2025Direct.addrWidthAt 1 1 1 2 2 2 2 (2 + m) = 1) := by
  refine ⟨rfl, fun m hm => ?_, rfl, fun m hm => ?_⟩ <;>
    (have h2 : m < 2 := by simpa using hm
     interval_cases m <;> rfl)

/-- **★★★★★ …so `isAnfRow` HOLDS UNCONDITIONALLY at the frozen table**, for loop-1's first cube.
No hypotheses at all: the table precondition of `cascade_reads_table_at_decoded_address` is a
THEOREM about `Gidney2025Direct.tableAt`, not an assumption, at this configuration. -/
theorem isAnfRow_tableAt_loop1_cube0 (nP mx D ell fp trunc : Nat) :
    isAnfRow 1
      (fun x => FormalRV.Shor.Program.Gidney2025Direct.logicalAt nP mx 1 1 1 2 2 2 2 D ell fp
        trunc (0 + x))
      (FormalRV.Shor.Program.Gidney2025Direct.tableAt nP mx 1 1 1 2 2 2 2 D ell fp trunc) 0 :=
  isAnfRow_tableAt nP mx 1 1 1 2 2 2 2 D ell fp trunc 1 0 rfl
    (fun m hm => by
      have h2 : m < 2 := by simpa using hm
      interval_cases m <;> rfl)

/-- **★★★ THE ATTRIBUTABLE CONTROL: the width hypothesis is a REAL constraint, not decoration.**
One entry past loop-1's band the reported address width is `2·w3 = 2`, not `1` — so
`isAnfRow_tableAt` genuinely does not apply across a block boundary, and a cube straddling one would
invert the Möbius transform against the wrong address width. -/
theorem addrWidth_changes_at_the_band_boundary :
    FormalRV.Shor.Program.Gidney2025Direct.addrWidthAt 1 1 1 2 2 2 2 3 = 1
      ∧ FormalRV.Shor.Program.Gidney2025Direct.addrWidthAt 1 1 1 2 2 2 2 4 = 2 := ⟨rfl, rfl⟩

/-- ...and an UNALIGNED base inside the same band fails the alignment hypothesis. -/
theorem unaligned_base_in_the_same_band : (1 : Nat) % 2 ^ 1 = 1 := rfl

/-! ### ★★★★★ THE GUARD ON §5m — why the prefix theorem is NOT a `gLoop1` theorem

An audit found the §5m header claiming the prefix's output wire "ends holding" the table value
after `gLoop1`'s step.  It does not: `gLoop1`'s FOURTH factor is
`Circ.call "mxDescending" [.var "D", .var "dlogBase", .lit 3]` (`gLoop1_body_is_frozen`), the
X-basis release of the lookup's READ register — and that register is exactly the band §5m writes.
These are the machine-checked forms of that objection, so the overclaim cannot come back. -/

/-- **The release band and the prefix's output band are THE SAME SET.**  `mxDescending [W, base,
stride]` releases `base + stride*(W-1-k)` for `k < W`; at `gLoop1`'s arguments that is
`dlogBase + 3*(D-1-k)`, and every `dlogBase + 3*jOut` with `jOut < D` is one of them. -/
theorem gLoop1_release_covers_the_prefix_output (D dlogBase jOut : Nat) (hjW : jOut < D) :
    ∃ k, k < D ∧ dlogBase + 3 * jOut = dlogBase + 3 * (D - 1 - k) :=
  ⟨D - 1 - jOut, by omega, by omega⟩

/-- **…and it really is a WRITE, machine-checked.**  At `D = 3`, `dlogBase = 100`, the instantiated
release's write set contains `100`, `103`, `106` — precisely the wires §5m's conclusion is about.
(`Circ.writeWires` names the MEASURED qubit, which is what disturbs a classical readout.) -/
theorem gLoop1_release_writes_the_prefix_output :
    ((Circ.instantiate envD [] 6 []
        (Circ.call "mxDescending" [.lit 3, .lit 100, .lit 3] MapExpr.idM)).writeWires [] []).contains 100 = true
      ∧ ((Circ.instantiate envD [] 6 []
          (Circ.call "mxDescending" [.lit 3, .lit 100, .lit 3] MapExpr.idM)).writeWires [] []).contains 103
            = true
      ∧ ((Circ.instantiate envD [] 6 []
          (Circ.call "mxDescending" [.lit 3, .lit 100, .lit 3] MapExpr.idM)).writeWires [] []).contains 106
            = true := ⟨rfl, rfl, rfl⟩

/-- **The paper's ACCUMULATOR lives on a DIFFERENT wire.**  On the stride-3 Gidney frame the read
register is `dlogBase + 3k` and the value register is `dlogBase + 3k + 1`.  §5m speaks only about
the former, so it says nothing about `Q_dlog`'s value — which is what `gLoop1` exists to update. -/
theorem prefix_output_is_not_the_accumulator (dlogBase jOut k : Nat) :
    dlogBase + 3 * jOut ≠ dlogBase + 3 * k + 1 := by omega

/-- **★★★★★ WHY THE `applyNat` RAIL STOPS HERE.**  Extending §5m past the prefix means factor 3,
`gidneyAddNoCarry` — and it is not `basisDefined`, so `applyNat` is blind to its content by
construction, exactly as `Inline.lean:892-905` measured for 27 of the 41 reachable gadgets.  Its
`classicalFree` is false too: it is a MEASURED adder, and the measurement is the mechanism.

⇒ the accumulator value is not reachable on this rail at any effort.  The next increment must be on
`Circ.denote` (two registers), which sees `measure`/`cif`, not on `Circ.applyNat`.

⚠⚠ **AND ITS `classicalFree` IS `true` — WHICH IS A FALSE REASSURANCE.**  I first asserted
`classicalFree = false` here and the kernel refused it.  The reason is the hazard
`GateLang.lean:686-689` documents: `classicalFree` (like `classicalOK`) is BLIND TO `call`, and
`gidneyAddNoCarry`'s body is a sequence of calls — every measurement sits in a callee
(`gidneyMeasInteriorRev`, `gidneyMeasFirstRev`).  So `classicalFree = true` on an un-inlined body
certifies NOTHING.  Run it on the INSTANTIATED program or not at all. -/
theorem gidneyAddNoCarry_is_off_the_applyNat_rail :
    (bodyOf "gidneyAddNoCarry").basisDefined = false
      ∧ (bodyOf "gidneyAddNoCarry").classicalFree = true := ⟨rfl, rfl⟩

/-- …and so is the release, for the same reason — `mxDescending` is `H ⨾ mz`. -/
theorem mxDescending_is_off_the_applyNat_rail :
    (bodyOf "mxDescending").basisDefined = false
      ∧ (bodyOf "mxDescending").classicalFree = false := ⟨rfl, rfl⟩

/-- A concrete state for §5m's witness: only the exponent's bit 0 is set. -/
def gLoop1WitnessState : Nat → Bool := fun k => k == 0

/-- **★★★★★ §5m's HYPOTHESIS BUNDLE IS JOINTLY SATISFIABLE — layout AND state together.**

Required by this file's own discipline, and not a formality: `unbounded_disjointness_is_unsatisfiable`
records that an earlier bundle here was inconsistent and made everything under it vacuous.  The
state conditions matter as much as the layout ones — `hexp` forces a wire TRUE while `haddrClean`
and `hppClean` force wires FALSE, so they are only jointly satisfiable because the bands are
disjoint.  Witness: `w1=1, D=1, j=0, jOut=0, tOff=0, e=1`, exp band at `0`, address at `10`,
pp at `20`, dlog at `30`. -/
theorem gLoop1_window_read_hypotheses_are_satisfiable :
    (1 : Nat) ≤ 1 ∧ (0 : Nat) % 2 ^ 1 = 0 ∧ (10 : Nat) + 1 ≤ 20 ∧ (0 : Nat) < 1
      ∧ (∀ S' j', S' < 2 ^ 1 → j' < 1 → (30 : Nat) + 3 * j' ≠ 20 + S')
      ∧ (∀ p q, p < 1 → q < 1 → (0 : Nat) + 0 * 1 + 1 * p ≠ 10 + 1 * q)
      ∧ (∀ i, i < 1 → (30 : Nat) + 3 * 0 ≠ 10 + 1 * i)
      ∧ (∀ k, k < 1 * (0 + 1) → gLoop1WitnessState (0 + k) = (1 : Nat).testBit k)
      ∧ (∀ i, i < 1 → gLoop1WitnessState (10 + 1 * i) = false)
      ∧ (∀ S, S < 2 ^ 1 → gLoop1WitnessState (20 + S) = false) := by
  refine ⟨by omega, rfl, by omega, by omega, fun S' j' h1 h2 => by omega,
    fun p q h1 h2 => by omega, fun i hi => by omega, ?_, ?_, ?_⟩
  · intro k hk
    have : k < 1 := by simpa using hk
    interval_cases k <;> rfl
  · intro i hi; interval_cases i <;> rfl
  · intro S hS
    have : S < 2 := by simpa using hS
    interval_cases S <;> rfl

/-- **NON-VACUITY for §5c**: `moebiusBlock` is not a constant — it genuinely XORs a cube. -/
theorem moebiusBlock_is_not_constant :
    moebiusBlock 1 (fun z => z) 0 = 0 ∧ moebiusBlock 1 (fun z => z) 1 = 1 := ⟨rfl, rfl⟩

/-- **The un-instantiated cascade is still the identity** — restated here at the frozen object, so
the reason §3 has to speak about `Circ.instantiate` is visible in this file too. -/
theorem uninstantiated_cascadeCirc_is_identity (f : Nat → Bool) :
    Circ.applyNat (lpEnv 2 3 0 5 10 3 0) cascadeCirc f = f := rfl

end FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue

#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascadeCirc_is_the_frozen_middle_factor
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascadeCirc_applyNat
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascadeCirc_is_cascadeCircE
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascadeCircL_applyNat
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.lookupPPBody_substE_literals
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascadeAction_preserves_off_band
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascadeAction_target
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascade_computes_cascadeSpec
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascade_reads_table_at_decoded_address
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.isAnfRow_moebiusBlock
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.tableAt_eq_moebiusBlock
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.isAnfRow_tableAt
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascade_reads_logical_table
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.halign_is_load_bearing
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.the_aligned_base
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.moebiusBlock_is_not_constant
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascadeCirc_instantiates_ground
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascade_is_not_the_identity
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascade_reads_the_table
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.hdisj_is_load_bearing
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.the_excluded_layout
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.hypotheses_are_jointly_satisfiable
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.unbounded_disjointness_is_unsatisfiable
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.envD_powerProduct_spec
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.applyNat_instantiate_powerProduct
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.hpp_after_powerProduct
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.envD_powerProductRelease_spec
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.relOuter_is_inert
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.applyNat_instantiate_relOuter_id
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.applyNat_instantiate_release_frame
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.lookupPPBody_reads_logical_table
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascadeL_computes_cascadeSpec
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cascadeL_reads_logical_table
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.lookupPP_call_reads_logical_table
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop1_body_is_frozen
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop1_lookupPP_reads_logical_table
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop1_lookupPP_args
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop3Step_lookupPP_args
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop3Step_lookupPP_reads_logical_table
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop3_lookupPP_args
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop3_lookupPP_reads_logical_table
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop4Step_lookupPP_args
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.lookupPP_call_site_count
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop4Step_lookupPP_reads_logical_table
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gUnloop3Step_lookupPP_args
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gUnloop3Step_first_site_is_gLoop3Step_site
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.applyNat_substE_cxCascade
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.envD_cxCascade_spec
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.depth_cxCascadeBody
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.applyNat_instantiate_cxCascade
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop1_cxCascade_loads_window
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop1_cxCascade_frame
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop1_addr_bits_are_window
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop1_addr_decodes_to_window
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.cxCascade_lookupPP_prefix_reads_exponent_window
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop1_window_read_hypotheses_are_satisfiable
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop1_release_covers_the_prefix_output
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gLoop1_release_writes_the_prefix_output
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.prefix_output_is_not_the_accumulator
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.gidneyAddNoCarry_is_off_the_applyNat_rail
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.mxDescending_is_off_the_applyNat_rail
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.mxDescending_body_is_frozen
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.mxDescending_noCall
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.depth_mxDescending
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.denote_instantiate_mxDescending_clears_one
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.ppBody_frame_within
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.isAnfRow_tableAt_hypotheses_hold_at_the_frozen_layout
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.isAnfRow_tableAt_loop1_cube0
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.addrWidth_changes_at_the_band_boundary
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.unaligned_base_in_the_same_band
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.hypotheses_satisfiable_with_output_above_pp
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.CascadeCircuitValue.uninstantiated_cascadeCirc_is_identity
