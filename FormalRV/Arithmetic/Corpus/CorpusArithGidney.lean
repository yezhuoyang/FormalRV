/-
  FormalRV.QParamSpec.CorpusArithGidney — ★★★★★ **`FormalRV/Arithmetic/Adder/gidney.prog`,
  BOUND TO LEAN.**

  ★ The Gidney ripple-carry family sits on the STRIDE-3 layout (`read_idx`/`target_idx`/`carry_idx`,
  `RippleCarryAdderDef.lean:40,43,46`), not Cuccaro's stride-2.  `CorpusArithCuccaro` is the
  companion file; between them they are the whole `Adder/` directory.

  ★★ SAME ONE PROOF PATH, NO SECOND RAIL.  Every row here is `BasisRail` §12c
  `specTriple_of_gate_transplant` over §10 `toBaseCom_unrollAsc`, and quotes
  `FormalRV/Arithmetic/`'s theorems rather than re-deriving them:

      gidFinalCxCascade   `gidney_final_cx_cascade_applyNat`     (PropagationReverse/ApplyNatBridge.lean:91)
                          `_target_action` / `_preserves_read`   (DecideWitnesses/FinalCXLayer.lean:75,45)
                          `_wellTyped`                           (UncomputeCascade/WellTypedBackbone.lean:128)

  ⚠⚠ **A FINDING, RECORDED BECAUSE IT SHAPES EVERY REMAINING GIDNEY ROW.**  `gidney_final_cx_cascade`
  has the UNIFORM recursion `| 0 => I | n+1 => seq (cascade n) (cell n)`, which is exactly the fold
  §10's `toBaseCom_unrollAsc` produces — so the shape bridge below is an induction whose step is
  `rfl`.  The three CASCADES of `RippleCarryAdderDef.lean` do **not**: `forward_with_propagation` is
  `| 0 => I | 1 => first | n+2 => seq (prop (n+1)) (interior (n+1))`, and that special case at `1`
  costs exactly one `Gate.I` against the uniform fold.  `gateCom dim Gate.I = Com.cskip` and
  `Com.useq Com.cskip x` is NOT `x` as a term, so those cascades need an `applyNat`-level bridge
  (where the `I` vanishes) and cannot be pinned by a `gateCom` equality alone.  That is why this
  file closes the cascade with the uniform recursion FIRST and leaves the other three to the row
  that needs them.

  ⚠⚠ REBUILD MARKER TOUCHED 2026-08-23b — `gidney.prog`'s `gidLast`/`gidLastRev` GAINED A GUARD
  and two cascades were re-shaped to the `ascGate` form.  See `Arithmetic/PROGS.md`.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean, and `touch` does not either
  (lake hashes content).  After editing `gidney.prog`, change THIS file or the constants below
  silently keep the OLD parse.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithCuccaro
import FormalRV.Arithmetic.RippleCarryAdder.DecideWitnesses.FinalCXLayer
import FormalRV.Arithmetic.RippleCarryAdder.PropagationReverse.ApplyNatBridge
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedBackbone
-- for `gidney_target_val_testBit`: the BITWISE form the corpus's `ensures` cells need.
-- ⚠ `gidney_adder_correct_full`'s target conjunct is a VALUE (`gidney_target_val … = (a+b)%2^n`);
--   a row reads CELLS, so the value theorem alone is not enough.
import FormalRV.Arithmetic.Adder.Gidney
open FormalRV.QParamSpec.BasisCostAlgebra

namespace FormalRV.QParamSpec.CorpusArithGidney

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.BQAlgo

/-! ## §1 THE FILE, AS A PARSE -/

prog_env gidGadgets from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"
qparmspec_defs gidDefs from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"

qparmspec_def gidFinalCxReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidFinalCxCascade"
qparmspec_def gidAdderReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidAdder"

/-! ### §1b THE FOUR CASCADE ROWS, BOUND (2026-08-24)

★ These four gadgets carried a `spec` but no binding, so their obligations could not be STATED —
the survey counts a spec, the ledger counts a `qparmspec_def`, and only the second is an
obligation.  Binding them first turns "text that parses" into "a `Prop` a proof can target".

★★ THE LOWERINGS FOR ALL FOUR ALREADY EXIST in §6–§9 (`gidForwardProp_lower_G`,
`gidForwardFull_lower_G`, `gidPropRevPatched_lower_G`, `gidForwardFullRevPatched_lower_G`), as do
their `applyNat` bridges to the legacy cascades and their `WellTyped` facts.  So the CIRCUIT half
of every one of these rows is already discharged; what each still owes is the SPEC half. -/

qparmspec_def gidFwdPropReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidForwardProp"
qparmspec_def gidFwdFullReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidForwardFull"
qparmspec_def gidPropRevPReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidPropRevPatched"
qparmspec_def gidFullRevPReq from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidForwardFullRevPatched"

theorem gidFwdPropReq_present :
    (gidFwdPropReq.assumes.isSome && gidFwdPropReq.ensures.isSome) = true := rfl
theorem gidFwdFullReq_present :
    (gidFwdFullReq.assumes.isSome && gidFwdFullReq.ensures.isSome) = true := rfl
theorem gidPropRevPReq_present :
    (gidPropRevPReq.assumes.isSome && gidPropRevPReq.ensures.isSome) = true := rfl
theorem gidFullRevPReq_present :
    (gidFullRevPReq.assumes.isSome && gidFullRevPReq.ensures.isSome) = true := rfl

/-- ★ the five new `define`s reached Lean.  ⚠ Without this the `ensures` would name functions the
    `DefEnv` does not carry, and every value lemma below would be about `0` — the same vacuity the
    `prog-defines-never-reach-lean` note records. -/
theorem gid_defs_carry_the_carry_chain :
    (gidDefs.map Prod.fst) = ["bit", "xorN", "andN", "maj3", "gCarry",
                              "gAWord", "gBWord", "gCWord", "gRevC"] := rfl

/-- the file declares the SAME `define bit` / `define xorN` as `50_Shor.prog`, so the generalised
    value chain serves it unchanged — no `gidDefs` copy is written.
    ⚠ MOVED ABOVE §1c on 2026-08-24: `gCarry_value_is_satisfiable` instantiates the `bit` lookup,
    so it has to be in scope before the carry chain, not after it. -/
theorem gid_bit_lookup : gidDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem gid_xorN_lookup : gidDefs.find? (fun p => p.1 == "xorN")
    = some ("xorN", { params := ["k","x","y"], body := xorNBody }) := rfl

/-! ## §1c ★★★★★★ THE CARRY CHAIN AS A VALUE — `gCarry` ⟶ the legacy `Adder.carry`

★★ **THIS IS THE ONE PIECE THE FOUR CASCADE ROWS COULD NOT PROCEED WITHOUT.**  Their `ensures`
name `gCarry`/`gAWord`/`gBWord`/`gCWord`, which are `.prog` `define`s; every legacy invariant
(`Gidney.post_last_bit_invariant`, `Gidney.propagation_step_invariant`) is stated in
`Adder.carry false j a.testBit b.testBit`.  Without a bridge the two halves of a row are about
different functions and no assembly is possible.

★ **STATED `DefEnv`-GENERAL, IN THE SHAPE `Rail.lean` §8a′ USES FOR `xorN`.**  It is housed here
rather than on the Rail because `gCarry`/`maj3` are declared by `gidney.prog` alone; the moment a
SECOND corpus row wants them, move this section to `Corpus/Rail.lean` unchanged — the hypotheses
are already the two `find?` lookups, so nothing about it is gidney-specific. -/

/-! ### ⚠⚠ NO NEW NAT MODEL IS DEFINED HERE, AND THE FIRST DRAFT OF THIS SECTION DEFINED THREE.

I wrote `maj3N`, a Bool-case lemma and a `carryN` before checking, and all three already existed
in `Audit/Vanilla/Proof.lean` §N.5:
  * `maj3N` (:1411) — CHARACTER-IDENTICAL to what I had written;
  * `maj3N_eq_majority` (:1445) — the same eight-case Bool lemma;
  * `carryAtN` (:1453) — and `carryAtN k a b 0` IS the `.prog`'s `gCarry k a b`, because
    `carryAt(k+1,u,v,cin) = maj3(carryAt(k,…), bit(v,k), bit(u,k))` is `gCarry`'s recursion with
    `cin` threaded instead of pinned to `0`.
A second `maj3N` in the tree is a second rail for one function.  This section now DEFINES NOTHING
at the `Nat` level and reuses those three.

★ `gCarry` STILL NEEDS ITS OWN PARSE-SIDE CHAIN — the `.prog` define is 3-ary where cuccaro's
`carryAt` is 4-ary, so the body, lookup, unfold and value lemma below are genuinely new.  What is
shared is the MEANING they land on, which is the point.

⚠ RAIL MATERIAL, AND THE SECOND CONSUMER HAS NOW ARRIVED.  `maj3N`/`carryAtN`/`maj3N_eq_majority`
are `Nat`-level and `DefEnv`-free — general meta-theory sitting in one lane's proof file, which is
exactly what §8a/§8a′ of `Corpus/Rail.lean` say should move to the Rail once a second corpus wants
it.  This file is that second corpus.  The move is OWED; it is deferred only because `Rail.lean` is
imported by every lane and the rebuild cascades.  Nothing below depends on where they live. -/

/-! ★★★★★★ **THE `.prog`'s CARRY CHAIN IS GIDNEY'S LEGACY CARRY.**  `carryAtN k a b 0` — which is
what `gCarry` evaluates to — is the 0/1 encoding of `Adder.carry false k a.testBit b.testBit`, the
function every `Gidney.*_invariant` is written in.

⚠ THIS IS THE NEW BRIDGE, AND IT IS NOT THE EXISTING ONE.  `carryAtN_eq_cuccaro_carry`
(`Shor/Proof.lean` §N.5) sends the same `carryAtN` to **`cuccaro_carry`**; the Gidney cascades are
stated in **`Adder.carry`**.  Two legacy adders, two carry functions, one shared `Nat` model — so
the corpus owes one bridge per legacy layer and this is the second.
★ It is exactly the reason a cascade row can be an ASSEMBLY rather than new arithmetic. -/
/-- ★ `Boolean.majority` (an `||` of three conjunctions) and `Adder.carry`'s step (an `xor` of
    three conjunctions) are the same function on `Bool`.  Eight cases; `decide`.
    ⚠ NOT `rfl` — the corpus's majority reaches the shared `Nat` model through
    `maj3N_eq_majority`, and Gidney's legacy carry is written in the `xor` form, so SOME step has
    to reconcile the two spellings.  Naming it keeps that visible instead of burying it. -/
theorem gid_majority_is_the_carry_step (aa bb cc : Bool) :
    Boolean.majority cc bb aa = xor (xor (aa && bb) (bb && cc)) (aa && cc) := by
  cases aa <;> cases bb <;> cases cc <;> rfl

theorem carryAtN_eq_adder_carry (a b : Nat) : ∀ k : Nat,
    carryAtN k a b 0 = if Adder.carry false k (Nat.testBit a) (Nat.testBit b) then 1 else 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
      show maj3N (carryAtN m a b 0) (bitN b m) (bitN a m) = _
      rw [ih]
      show maj3N (if Adder.carry false m (Nat.testBit a) (Nat.testBit b) then 1 else 0)
             (if Nat.testBit b m then 1 else 0) (if Nat.testBit a m then 1 else 0) = _
      -- ⚠ `Boolean.majority` is `(a&&b) || (a&&c) || (b&&c)` while `Adder.carry`'s step is
      --   `xor (xor (a&&b) (b&&c)) (a&&c)`.  The two are the same FUNCTION and not the same TERM,
      --   so `rfl` does not close the gap — eight cases do, and stating that as its own step is
      --   what keeps the induction readable.
      rw [maj3N_eq_majority, gid_majority_is_the_carry_step]
      rfl

abbrev maj3Body : SExpr :=
  SExpr.xor (.var "w")
    (SExpr.mul (SExpr.xor (.var "u") (.var "w")) (SExpr.xor (.var "v") (.var "w")))

abbrev gCarryBody : SExpr :=
  SExpr.iteCmp CmpOp.eq (.var "k") (.lit 0) (.lit 0)
    (SExpr.app "maj3"
      [SExpr.app "gCarry" [SExpr.sub (.var "k") (.lit 1), .var "a", .var "b"],
       SExpr.app "bit" [.var "b", SExpr.sub (.var "k") (.lit 1)],
       SExpr.app "bit" [.var "a", SExpr.sub (.var "k") (.lit 1)]])

/-- ★ the two `define`s ARE these, in the corpus's own `DefEnv`.  `rfl`, so it is the parse. -/
theorem gid_maj3_lookup : gidDefs.find? (fun p => p.1 == "maj3")
    = some ("maj3", { params := ["u","v","w"], body := maj3Body }) := rfl

theorem gid_gCarry_lookup : gidDefs.find? (fun p => p.1 == "gCarry")
    = some ("gCarry", { params := ["k","a","b"], body := gCarryBody }) := rfl

theorem maj3_unfold_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "maj3")
      = some ("maj3", { params := ["u","v","w"], body := maj3Body }))
    (F : Nat) (c : Ctx) (U V W : SExpr) :
    SExpr.evalF de (F+1) c (SExpr.app "maj3" [U, V, W])
      = SExpr.evalF de F
          { c with vars := [("u", SExpr.evalF de F c U), ("v", SExpr.evalF de F c V),
                            ("w", SExpr.evalF de F c W)] ++ c.vars } maj3Body := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

theorem gCarry_unfold_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "gCarry")
      = some ("gCarry", { params := ["k","a","b"], body := gCarryBody }))
    (F : Nat) (c : Ctx) (K A B : SExpr) :
    SExpr.evalF de (F+1) c (SExpr.app "gCarry" [K, A, B])
      = SExpr.evalF de F
          { c with vars := [("k", SExpr.evalF de F c K), ("a", SExpr.evalF de F c A),
                            ("b", SExpr.evalF de F c B)] ++ c.vars } gCarryBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

theorem maj3_value_gen (de : DefEnv)
    (hlk : de.find? (fun p => p.1 == "maj3")
      = some ("maj3", { params := ["u","v","w"], body := maj3Body }))
    (u v w : Nat) (F : Nat) (c : Ctx) (U V W : SExpr)
    (hU : SExpr.evalF de F c U = (u : ℂ))
    (hV : SExpr.evalF de F c V = (v : ℂ))
    (hW : SExpr.evalF de F c W = (w : ℂ)) :
    SExpr.evalF de (F+1) c (SExpr.app "maj3" [U, V, W]) = ((maj3N u v w : Nat) : ℂ) := by
  rw [maj3_unfold_gen de hlk F c U V W, hU, hV, hW]
  set c' : Ctx := { c with vars := [("u", (u:ℂ)), ("v", (v:ℂ)), ("w", (w:ℂ))] ++ c.vars } with hc'
  show SExpr.evalF de F c' (SExpr.xor _ _) = _
  refine valN_xor de F c' _ _ w ((Nat.xor u w) * (Nat.xor v w))
    (valN_var _ _ _ _ _ rfl) ?_
  exact valN_mul de F c' _ _ (Nat.xor u w) (Nat.xor v w)
    (valN_xor de F c' _ _ u w (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
    (valN_xor de F c' _ _ v w (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))

/-- ★★★★★★ **`gCarry` AS A VALUE — the fuel-bounded chain.**

⚠⚠ **THE FUEL GROWS BY *TWO* PER LEVEL, NOT ONE.**  `xorN`'s recursive call sits directly in its
body, so entering costs 1 and its bound is `F + (k+1)`.  `gCarry`'s recursive call sits INSIDE A
`maj3` ARGUMENT, so a level costs one unit to enter `gCarry` and a second to enter `maj3` before
the recursion is reached — the shape `vCas` pays.  The bound is `F + 2*k + 1`, and at level `k`
the inner call lands at exactly `F + 2*(k-1) + 1`, which IS the induction hypothesis.
⚠ Getting this wrong is silent: one unit short and the recursion bottoms out at the `k = 0` arm,
so the whole chain would read `0` and every row built on it would be a well-typed false claim. -/
theorem gCarry_value_gen (de : DefEnv)
    (hlkG : de.find? (fun p => p.1 == "gCarry")
      = some ("gCarry", { params := ["k","a","b"], body := gCarryBody }))
    (hlkM : de.find? (fun p => p.1 == "maj3")
      = some ("maj3", { params := ["u","v","w"], body := maj3Body }))
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (a b : Nat) :
    ∀ (k F : Nat) (c : Ctx) (Ke Ae Be : SExpr),
      (∀ f, SExpr.evalF de f c Ke = (k : ℂ)) →
      (∀ f, SExpr.evalF de f c Ae = (a : ℂ)) →
      (∀ f, SExpr.evalF de f c Be = (b : ℂ)) →
      SExpr.evalF de (F + 2*k + 1) c (SExpr.app "gCarry" [Ke, Ae, Be])
        = ((carryAtN k a b 0 : Nat) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro F c Ke Ae Be hK hA hB
      have hf : F + 2*0 + 1 = F + 1 := by omega
      rw [hf, gCarry_unfold_gen de hlkG F c Ke Ae Be, hK F, hA F, hB F]
      set c' : Ctx := { c with vars := [("k", ((0:Nat):ℂ)), ("a", ((a:Nat):ℂ)),
                                        ("b", ((b:Nat):ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq de F c' _ _ _ _ 0 0 (carryAtN 0 a b 0)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) (fun _ => ?_) (fun h => absurd rfl h)
      show SExpr.evalF de F c' (SExpr.lit 0) = _
      rw [valN_lit]; rfl
  | succ m ih =>
      intro F c Ke Ae Be hK hA hB
      have hf : F + 2*(m+1) + 1 = (F + 2*m + 2) + 1 := by omega
      rw [hf, gCarry_unfold_gen de hlkG (F + 2*m + 2) c Ke Ae Be,
          hK (F + 2*m + 2), hA (F + 2*m + 2), hB (F + 2*m + 2)]
      set c' : Ctx := { c with vars := [("k", (((m+1):Nat):ℂ)), ("a", ((a:Nat):ℂ)),
                                        ("b", ((b:Nat):ℂ))] ++ c.vars } with hc'
      refine valN_iteCmp_eq de (F + 2*m + 2) c' _ _ _ _ (m+1) 0 (carryAtN (m+1) a b 0)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) (fun h => absurd h (by omega)) (fun _ => ?_)
      have hfm : F + 2*m + 2 = (F + 2*m + 1) + 1 := by omega
      rw [hfm]
      show SExpr.evalF de ((F + 2*m + 1) + 1) c' (SExpr.app "maj3" [_, _, _]) = _
      have hsub : ∀ f, SExpr.evalF de f c' (SExpr.sub (.var "k") (.lit 1)) = ((m : Nat) : ℂ) := by
        intro f
        have := valN_sub de f c' (.var "k") (.lit 1) (m+1) 1
          (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _)
        simpa using this
      refine maj3_value_gen de hlkM (carryAtN m a b 0) (bitN b m) (bitN a m)
        (F + 2*m + 1) c' _ _ _ ?_ ?_ ?_
      · exact ih F c' (SExpr.sub (.var "k") (.lit 1)) (.var "a") (.var "b")
          hsub (fun f => valN_var _ _ _ _ _ rfl) (fun f => valN_var _ _ _ _ _ rfl)
      · have h1 : F + 2*m + 1 = (F + 2*m) + 1 := by omega
        rw [h1]
        exact bit_value_gen de hlkB (F + 2*m) c' (.var "b") _ b m
          (valN_var _ _ _ _ _ rfl) (hsub _)
      · have h1 : F + 2*m + 1 = (F + 2*m) + 1 := by omega
        rw [h1]
        exact bit_value_gen de hlkB (F + 2*m) c' (.var "a") _ a m
          (valN_var _ _ _ _ _ rfl) (hsub _)

/-- ⚠⚠ **ANTI-VACUITY — the chain is REACHABLE over the corpus's own `DefEnv`.**  All three
    lookups instantiate at `gidDefs`, and `k = 3` really enters the `maj3` nesting three times.
    A value lemma whose hypotheses no instance can meet proves nothing. -/
theorem gCarry_value_is_satisfiable (F : Nat) (c : Ctx) :
    SExpr.evalF gidDefs (F + 2*3 + 1) c (SExpr.app "gCarry" [.lit 3, .lit 5, .lit 3])
      = ((carryAtN 3 5 3 0 : Nat) : ℂ) :=
  gCarry_value_gen gidDefs gid_gCarry_lookup gid_maj3_lookup gid_bit_lookup 5 3
    3 F c _ _ _ (fun _ => valN_lit _ _ _ _) (fun _ => valN_lit _ _ _ _)
    (fun _ => valN_lit _ _ _ _)

/-- ★ and the value it lands on is the LEGACY carry, not a number of my own devising. -/
theorem carryAtN_matches_gidney_legacy_at_3 :
    carryAtN 3 5 3 0 = (if Adder.carry false 3 (Nat.testBit 5) (Nat.testBit 3) then 1 else 0) :=
  carryAtN_eq_adder_carry 5 3 3

#print axioms carryAtN_eq_adder_carry
#print axioms gCarry_value_gen
#print axioms gCarry_value_is_satisfiable

theorem gidGadgets_count : gidGadgets.length = 15 := rfl

theorem gidFinalCxReq_present :
    (gidFinalCxReq.assumes.isSome && gidFinalCxReq.ensures.isSome) = true := rfl

/-! ## §2 THE STRIDE-3 BANDS

★ `wires_strided_q` is the one band reader; these are its three instances at the Gidney layout.
They take the `DefEnv` and the fuel as ARGUMENTS, so every later row quotes them rather than
re-deriving a band. -/

theorem wires_gid_read (de : DefEnv) (F : Nat) (c : Ctx) (N : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.lit 0) (SExpr.mul (SExpr.lit 3) (SExpr.var "n"))
          (SExpr.lit 3))
      = strideWires 0 3 N := by
  rw [wires_strided_q de F c _ _ _ 0 (3*N) 3 (valN_lit _ _ _ _)
        (valN_mul _ _ _ _ _ 3 N (valN_lit _ _ _ _) hn) (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_gid_target (de : DefEnv) (F : Nat) (c : Ctx) (N : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.lit 1)
          (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 1)) (SExpr.lit 3))
      = strideWires 1 3 N := by
  rw [wires_strided_q de F c _ _ _ 1 (3*N+1) 3 (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ (3*N) 1 (valN_mul _ _ _ _ _ 3 N (valN_lit _ _ _ _) hn)
          (valN_lit _ _ _ _)) (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

/-! ## §3 THE CIRCUIT — obligation 1, over `gidGadgets`

★ The cell is a BARE `CX` at two index expressions, so its lowering is `rfl` once the `0 + k` the
unroller emits is normalised.  ⚠ `Nat.add 0 k` does not reduce at symbolic `k`; the pin must be
STATED at `0 + k`. -/

abbrev fcBody : Circ :=
  Circ.CX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
    (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))

theorem fcCell_lower (dim k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
        fcBody).toBaseCom [] dim venv 0
      = some (gateCom dim (Gate.CX (read_idx k) (target_idx k))) := by
  rw [Nat.zero_add]
  show some (Com.embedU (BaseUCom.CNOT (0 + 3*k) (0 + (3*k + 1)))) = _
  simp only [Nat.zero_add]
  show _ = some (gateCom dim (Gate.CX (3*k) (3*k+1)))
  rfl

/-! ## §2b ★★★★★★ **`seq` ASSOCIATION — THE SYSTEMATIC MISMATCH BETWEEN THE LEGACY IR AND A PARSE**

⚠⚠ A `.prog` body parses RIGHT-nested (`s₁ ⨾ (s₂ ⨾ s₃)`), and the two legacy families disagree
about which way they associate:

    cuccaro_MAJ  = seq (CX c b) (seq (CX c a) (CCX a b c))            RIGHT-nested  ✓ matches
    gidney_adder_bit_step_faithful_first
                 = seq (seq (CCX …) (CX …)) (CX …)                    LEFT-nested   ✗ does not

That single fact is why `ccMAJ`/`ccAdder` pinned to their parse by `rfl` and why the Gidney bit
steps cannot: `gateCom` is a STRUCTURAL map, so a differently-associated `Gate` is a different
`BaseCom` TERM, and §12c pins a `gateCom` equality.

★ What rescues it is that `Gate.applyNat` is DEFINITIONALLY blind to the association — both sides
reduce to `applyNat c (applyNat b (applyNat a f))`.  So a row may take the RIGHT-nested gate that
matches its parse and still quote a legacy theorem stated over the LEFT-nested one.
⚠ This is NOT a licence to ignore association: it is invisible to `applyNat` and VISIBLE to
`gateCom`.  Use it only to bridge an `applyNat` fact, never to claim two circuits are the same
term. -/

theorem applyNat_seq_assoc (a b c : Gate) (f : BasisFn) :
    Gate.applyNat (Gate.seq (Gate.seq a b) c) f
      = Gate.applyNat (Gate.seq a (Gate.seq b c)) f := rfl

/-- ★★★★★ `gidney_final_cx_cascade` **IS** `BasisRail` §12b′'s `ascGate` at the CX cell.
    ⚠ Its recursion is the UNIFORM `| 0 => I | n+1 => seq (cascade n) (cell n)`, which is exactly
    `ascGate`'s, so the step is `rfl` — contrast the three cascades of `RippleCarryAdderDef.lean`,
    whose special case at `1` breaks it.

    ★ THIS REPLACES A HAND-ROLLED INDUCTION.  The first version of this file proved
    `foldl … = gateCom …` directly, which was the THIRD copy of that induction in the tree
    (`pcFold_eq_gateCom`, `prefixFold_eq_gateCom` were the other two).  §12b′'s
    `toBaseCom_unrollAsc_gate` is now the one lemma and this is a two-line identification. -/
theorem gidney_final_cx_eq_ascGate : ∀ n : Nat,
    gidney_final_cx_cascade n = ascGate (fun k => Gate.CX (read_idx k) (target_idx k)) n :=
  -- ★ §12b‴ — the uniform recursion IS `ascGate`, so both hypotheses are `rfl`.
  ascGate_of_recursion rfl (fun _ => rfl)

/-- ★★★★★★ **THE PARSE OF `gidFinalCxCascade` IS `gidney_final_cx_cascade`.** -/
theorem gidFinalCx_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
        (Circ.call "gidFinalCxCascade" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidney_final_cx_cascade N)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
            fcBody) N).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_unrollAsc_gate [] venv 0 _ (fun k => Gate.CX (read_idx k) (target_idx k))
        (fun k => fcCell_lower dim k F env venv) N, ← gidney_final_cx_eq_ascGate]

theorem gidFinalCx_lower (dim N : Nat) :
    (FormalRV.QParam.elabAt gidGadgets [] 8 [("n", N)]
        (Circ.call "gidFinalCxCascade" [GExpr.var "n"] MapExpr.idM)).toBaseCom
          [] dim [("n", N)] 0
      = some (gateCom dim (gidney_final_cx_cascade N)) :=
  gidFinalCx_lower_G dim N 0 _ _

/-! ## §4 THE OBLIGATION, pinned by `rfl` -/

theorem gidFinalCx_binders : gidFinalCxReq.binders
    = [("a", some (SExpr.pow (.lit 2) (.var "n"))), ("b", some (SExpr.pow (.lit 2) (.var "n")))] :=
  rfl

theorem gidFinalCx_assumes : gidFinalCxReq.assumes
    = some { ket := .w (Writer.tensor
        (Writer.ketE (.var "a")
          (Band.strided Space.q (.lit 0) (SExpr.mul (.lit 3) (.var "n")) (.lit 3)))
        (Writer.ketE (.var "b")
          (Band.strided Space.q (.lit 1)
            (SExpr.add (SExpr.mul (.lit 3) (.var "n")) (.lit 1)) (.lit 3)))) } := rfl

theorem gidFinalCx_ensures : gidFinalCxReq.ensures
    = some { ket := .w (Writer.tensor
        (Writer.ketE (.var "a")
          (Band.strided Space.q (.lit 0) (SExpr.mul (.lit 3) (.var "n")) (.lit 3)))
        (Writer.ketE (SExpr.app "xorN" [.var "n", .var "a", .var "b"])
          (Band.strided Space.q (.lit 1)
            (SExpr.add (SExpr.mul (.lit 3) (.var "n")) (.lit 1)) (.lit 3)))) } := rfl

/-! ## §5 ★★★★★★ THE ROW — the cascade stamps the sum bit, and NO arithmetic is proved here

★ Obligation (B) is three quotes and nothing else:
    `gidney_final_cx_cascade_applyNat`   turns the `Gate` into the legacy post-state;
    `_target_action` / `_preserves_read` read that post-state per band;
    `testBit_xorNN`                      is the `define` side, already `DefEnv`-general. -/

set_option maxHeartbeats 4000000 in
theorem gidFinalCx_correct (F : Nat) (c : Ctx) (dim N : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hdim : 3*N + 2 ≤ dim) :
    specTriple gidFinalCxReq gidDefs (F + (N+1)) c dim
      (gateCom dim (gidney_final_cx_cascade N)) := by
  have hwt : Gate.WellTyped dim (gidney_final_cx_cascade N) :=
    gate_wellTyped_mono (gidney_final_cx_cascade_wellTyped N N (le_refl N))
      (by unfold adder_n_qubits; omega)
  refine specTriple_of_gate_transplant gidFinalCxReq gidDefs (F + (N+1)) c dim
    (gidney_final_cx_cascade N) _ _
    (fun c' => writeBits (strideWires 1 3 N)
        (toN (SExpr.evalF gidDefs (F + (N+1)) c' (.var "b")))
        (writeBits (strideWires 0 3 N)
          (toN (SExpr.evalF gidDefs (F + (N+1)) c' (.var "a"))) (fun _ => false)))
    gidFinalCx_assumes gidFinalCx_ensures rfl rfl hwt ?_
  rw [gidFinalCx_binders]
  intro ja hja jb hjb
  set cc := (c.withVar "a" ((ja : Nat) : ℂ)).withVar "b" ((jb : Nat) : ℂ) with hcc
  have hn : ∀ f, SExpr.evalF gidDefs f cc (SExpr.var "n") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have ha : ∀ f, SExpr.evalF gidDefs f cc (SExpr.var "a") = ((ja : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hb : ∀ f, SExpr.evalF gidDefs f cc (SExpr.var "b") = ((jb : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hXN : toN (SExpr.evalF gidDefs (F + (N+1)) cc
      (SExpr.app "xorN" [.var "n", .var "a", .var "b"])) = xorNN N ja jb :=
    valN_toN (xorN_value_gen gidDefs gid_xorN_lookup gid_bit_lookup ja jb N F cc _ _ _ hn ha hb)
  -- ★ the encoding, normalised ONCE.  ⚠ §12c hands the goal over with `enc` still an
  --   UNREDUCED beta-redex, so `rw` finds nothing; `simp only` beta-reduces first.
  set g := writeBits (strideWires 1 3 N) jb
            (writeBits (strideWires 0 3 N) ja (fun _ => false)) with hg
  have henc : writeBits (strideWires 1 3 N)
      (toN (SExpr.evalF gidDefs (F + (N+1)) cc (.var "b")))
      (writeBits (strideWires 0 3 N)
        (toN (SExpr.evalF gidDefs (F + (N+1)) cc (.var "a"))) (fun _ => false)) = g := by
    rw [hg, valN_toN (ha _), valN_toN (hb _)]
  -- the two bands, read off the encoding
  have hgr : ∀ j, j < N → g (read_idx j) = Nat.testBit ja j := by
    intro j hj
    show g (3*j) = _
    rw [hg, writeBits_stride_off 1 3 jb N _ (3*j) (by intro i hi; omega)]
    simpa using writeBits_stride_at 0 3 ja (by omega) N (fun _ => false) j hj
  have hgt : ∀ j, j < N → g (target_idx j) = Nat.testBit jb j := by
    intro j hj
    show g (3*j + 1) = _
    rw [hg, show 3*j + 1 = 1 + 3*j by omega]
    exact writeBits_stride_at 1 3 jb (by omega) N _ j hj
  refine ⟨?_, ?_⟩
  · -- (A) the ENCODING BRIDGE — `basisOf (.tensor l r) = basisOf r ∘ basisOf l`, so the two
    --     `writeBits` compose in exactly this order.
    simp only [basisOf, wires_gid_read gidDefs (F + (N+1)) cc N (hn _),
               wires_gid_target gidDefs (F + (N+1)) cc N (hn _), henc]
  · -- (B) the OLD THEOREM, per cell — three quotes, no arithmetic.
    intro p hp
    simp only [writerCells, wires_gid_read gidDefs (F + (N+1)) cc N (hn _),
               wires_gid_target gidDefs (F + (N+1)) cc N (hn _), hXN,
               valN_toN (ha _), List.mem_append, List.mem_map] at hp
    simp only [henc]
    rcases hp with hp | hp
    · -- the READ band — untouched by the cascade
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, gidney_final_cx_cascade_applyNat, Nat.zero_add]
      show gidney_final_cx_cascade_post_state N g (read_idx q.2) = _
      rw [gidney_final_cx_cascade_preserves_read N q.2 g]
      exact hgr q.2 hlt
    · -- the TARGET band — XOR'd with the read bit
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 1 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, gidney_final_cx_cascade_applyNat]
      rw [show 1 + 3 * q.2 = target_idx q.2 by unfold target_idx; omega,
          gidney_final_cx_cascade_target_action N q.2 hlt g, hgt q.2 hlt, hgr q.2 hlt,
          testBit_xorNN ja jb N q.2 hlt]
      exact Bool.xor_comm _ _

theorem gidFinalCx_meets_its_spec (F : Nat) (c : Ctx) (dim N : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hdim : 3*N + 2 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt gidGadgets [] 8 [("n", N)]
            (Circ.call "gidFinalCxCascade" [GExpr.var "n"] MapExpr.idM)).toBaseCom
              [] dim [("n", N)] 0 = some C) :
    specTriple gidFinalCxReq gidDefs (F + (N+1)) c dim C := by
  rw [gidFinalCx_lower] at hC
  cases hC
  exact gidFinalCx_correct F c dim N hnc hdim

/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering. -/
theorem gidFinalCx_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) :
    specTriple gidFinalCxReq gidDefs (F + (2+1)) c 8
      (gateCom 8 (gidney_final_cx_cascade 2)) :=
  gidFinalCx_meets_its_spec F c 8 2 hnc (by omega) _ (gidFinalCx_lower 8 2)

/-! ## §5b ★★★★★★ **THE RESOURCE COLUMN** — the corpus's FIRST, and the template for the rest

⚠⚠ **EVERY PROVED ROW IN `FormalRV/Arithmetic/` UNTIL NOW DISCHARGED `specTriple` ONLY.**  That is
the STATE half.  The `resource` block sitting three lines below the `ensures` in every one of the
115 `.prog` gadgets was an unproved CLAIM, and `specSat` — the definition that conjoins state and
cost — has zero theorem uses repo-wide.  This section closes the cost half for one row.

★ WHY THIS IS CHEAP, AND WHY IT GENERALISES.  `Circ.cost?` walks the elaborated `Circ` directly:
no `toBaseCom`, no `Gate`, no basis action, no transplant.  The resource column is therefore
INDEPENDENT of the state column and reachable for every gadget in the corpus, including the ones
whose state column is still open.

⚠ AND WHAT IT DOES **NOT** COVER.  `specCostOK` matches five keys — `toffoli`, `t`, `clifford`,
`rot`, `meas`.  `ops` and `qubits` fall to `True` (see the two `trivial`s below).  They are
DECORATION in every row of this corpus, not claims.  "The resource column is discharged" means
five keys, and the arms are written out one per line so that is visible rather than buried. -/

/-- §5b.1 the parsed block, pinned.  ⚠ ANTI-DRIFT: edit the `.prog` and this `rfl` breaks. -/
theorem gidFinalCx_resource_is_the_parse :
    gidFinalCxReq.resource
      = [(ResKey.toffoli, SExpr.lit 0), (ResKey.t, SExpr.lit 0),
         (ResKey.clifford, SExpr.var "n"), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.var "n"),
         (ResKey.qubits, SExpr.mul (SExpr.lit 2) (SExpr.var "n"))] := rfl

/-- §5b.2 ⚠⚠ THE ANTI-VACUITY PIN.  `specCostOK` is `∀ (k,v) ∈ b.resource, …`, so an EMPTY
    `resource` list holds of EVERY cost — including a wrong one.  Without this the column below
    would be green and dead. -/
theorem gidFinalCx_resource_is_not_empty : gidFinalCxReq.resource ≠ [] := by
  rw [gidFinalCx_resource_is_the_parse]; simp

/-- §5b.3 ★★★★★ **THE PRICED PARSE.**  One `cost_unrollAsc_const` at the CX cell — no induction
    here; the loop walk is `Core.Ledger.unrollAsc`, derived once. -/
theorem gidFinalCx_cost (N F : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
        (Circ.call "gidFinalCxCascade" [GExpr.lit N] MapExpr.idM))
      = some { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
            fcBody) N).costN? 0 env [] = _
  rw [FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const env [] 0 { cliff := 1 } (fun _ => rfl) N]
  simp

/-- §5b.4 ★★★★★★ **THE COLUMN.**  The parsed `resource` block, met by the priced parse. -/
theorem gidFinalCx_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK gidFinalCxReq gidDefs F c { t := 0, toff := 0, cliff := N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gidFinalCx_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := N) (by rw [evalF_var_any]; exact hn)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key — it dispatches to `True`.
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key — it dispatches to `True`.

/-- §5b.5 ⚠⚠ **THE NEGATIVE CONTROL — the column can REFUSE.**
    Everything above shows the parsed block is SATISFIED by the priced cost; none of it shows the
    block is capable of REJECTING one.  With an empty `resource` list it would not have been.
    Stated at an ARBITRARY `Cost` whose `cliff` differs, so it is about the COLUMN and not about
    one unlucky number. -/
theorem gidFinalCx_resource_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ N) :
    ¬ specCostOK gidFinalCxReq gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.var "n") ∈ gidFinalCxReq.resource := by
    rw [gidFinalCx_resource_is_the_parse]; simp
  -- ⚠ the type ascription is what REDUCES `specCostOK`'s `match` on the literal `ResKey.clifford`;
  -- without it the hypothesis stays a stuck `match` and no cast lemma applies.
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.var "n")) := h _ _ hmem
  rw [evalF_var_any, hn, ← toI_of_natCast_eq (m := N) rfl] at h2
  exact hk (by exact_mod_cast h2)

/-- §5b.6 ⚠ AND THE CONTROL IS INHABITED: at `N = 2` the cost `{cliff := 5}` really is refused,
    so §5b.5 is not a statement about an empty family. -/
theorem gidFinalCx_refutes_five_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK gidFinalCxReq gidDefs F c { cliff := 5 } :=
  gidFinalCx_resource_refutes_a_wrong_clifford F c 2 hn { cliff := 5 } (by decide)



/-! ## §5c ★★★★★ **THE LEAF RESOURCE COLUMNS** — seven rows, the same six pieces

★ A LEAF's cost is `rfl`.  Its body is a fixed list of primitives, so `elabAt` produces a closed
term and `Circ.cost?` folds it to a numeral — no loop rule, no `cost_seq`, nothing to compose.

⚠ THE FUEL MUST BE A NUMERAL.  `elabAt … (F+4) …` does NOT reduce (`F+4` is not a literal), so
the `rfl` fails with a bare metavariable mismatch that reads like a wrong cost.  Every statement
below uses a literal fuel and quantifies `env` instead — which is the stronger claim anyway.

⚠ `gidLastRevPatched` IS STATED AT `i = m+1`, NOT AT SYMBOLIC `i`.  It calls `gidLastRev`, whose
body is guarded by `if i ≠ 0`, so its cost genuinely DIFFERS at `i = 0` — the guard drops a CX.
Its `spec` says `requires 1 ≤ i`, and this is that hypothesis in the only form `elabAt` can act
on.  A symbolic-`i` statement here would be FALSE, not merely unprovable. -/

qparmspec_def rFirst from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidFirst"

theorem gfirst_resource_is_the_parse :
    rFirst.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 3),
         (ResKey.qubits, SExpr.lit 5)] := rfl

theorem gfirst_resource_is_not_empty : rFirst.resource ≠ [] := by
  rw [gfirst_resource_is_the_parse]; simp

theorem gfirst_cost (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidFirst" [] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem gfirst_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rFirst gidDefs F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gfirst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem gfirst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK rFirst gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ rFirst.resource := by
    rw [gfirst_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rFirstRev from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidFirstRev"

theorem gfrev_resource_is_the_parse :
    rFirstRev.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 3),
         (ResKey.qubits, SExpr.lit 5)] := rfl

theorem gfrev_resource_is_not_empty : rFirstRev.resource ≠ [] := by
  rw [gfrev_resource_is_the_parse]; simp

theorem gfrev_cost (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidFirstRev" [] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem gfrev_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rFirstRev gidDefs F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gfrev_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem gfrev_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK rFirstRev gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ rFirstRev.resource := by
    rw [gfrev_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rInt from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidInterior"

theorem gint_resource_is_the_parse :
    rInt.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 3), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 4),
         (ResKey.qubits, SExpr.lit 6)] := rfl

theorem gint_resource_is_not_empty : rInt.resource ≠ [] := by
  rw [gint_resource_is_the_parse]; simp

theorem gint_cost (i : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidInterior" [GExpr.lit i] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

theorem gint_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rInt gidDefs F c { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gint_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem gint_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 3) :
    ¬ specCostOK rInt gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 3) ∈ rInt.resource := by
    rw [gint_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 3)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rIntRev from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidInteriorRev"

theorem gintrev_resource_is_the_parse :
    rIntRev.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 3), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 4),
         (ResKey.qubits, SExpr.lit 6)] := rfl

theorem gintrev_resource_is_not_empty : rIntRev.resource ≠ [] := by
  rw [gintrev_resource_is_the_parse]; simp

theorem gintrev_cost (i : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidInteriorRev" [GExpr.lit i] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

theorem gintrev_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rIntRev gidDefs F c { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gintrev_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem gintrev_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 3) :
    ¬ specCostOK rIntRev gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 3) ∈ rIntRev.resource := by
    rw [gintrev_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 3)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rFirstRevP from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidFirstRevPatched"

theorem gfrevp_resource_is_the_parse :
    rFirstRevP.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 3), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 4),
         (ResKey.qubits, SExpr.lit 5)] := rfl

theorem gfrevp_resource_is_not_empty : rFirstRevP.resource ≠ [] := by
  rw [gfrevp_resource_is_the_parse]; simp

theorem gfrevp_cost (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidFirstRevPatched" [] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := rfl

theorem gfrevp_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rFirstRevP gidDefs F c { t := 7, toff := 1, cliff := 3, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gfrevp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem gfrevp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 3) :
    ¬ specCostOK rFirstRevP gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 3) ∈ rFirstRevP.resource := by
    rw [gfrevp_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 3)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 3) (evalF_lit_any _ _ _ 3)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rIntRevP from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidInteriorRevPatched"

theorem gintrevp_resource_is_the_parse :
    rIntRevP.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 4), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 5),
         (ResKey.qubits, SExpr.lit 6)] := rfl

theorem gintrevp_resource_is_not_empty : rIntRevP.resource ≠ [] := by
  rw [gintrevp_resource_is_the_parse]; simp

theorem gintrevp_cost (i : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidInteriorRevPatched" [GExpr.lit i] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 4, rot := 0, meas := 0 } := rfl

theorem gintrevp_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rIntRevP gidDefs F c { t := 7, toff := 1, cliff := 4, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [gintrevp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 4) (evalF_lit_any _ _ _ 4)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem gintrevp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 4) :
    ¬ specCostOK rIntRevP gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 4) ∈ rIntRevP.resource := by
    rw [gintrevp_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 4)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 4) (evalF_lit_any _ _ _ 4)] at h2
  exact hk (by exact_mod_cast h2)

qparmspec_def rLastRevP from "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog" for "gidLastRevPatched"

theorem glastrevp_resource_is_the_parse :
    rLastRevP.resource
      = [(ResKey.toffoli, SExpr.lit 1), (ResKey.t, SExpr.lit 7),
         (ResKey.clifford, SExpr.lit 2), (ResKey.rot, SExpr.lit 0),
         (ResKey.meas, SExpr.lit 0), (ResKey.ops, SExpr.lit 3),
         (ResKey.qubits, SExpr.lit 4)] := rfl

theorem glastrevp_resource_is_not_empty : rLastRevP.resource ≠ [] := by
  rw [glastrevp_resource_is_the_parse]; simp

theorem glastrevp_cost (m : Nat) (env : List (String × Nat)) :
    Circ.cost? env [] (FormalRV.QParam.elabAt gidGadgets [] 12 env
        (Circ.call "gidLastRevPatched" [GExpr.lit (m+1)] MapExpr.idM)) = some { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := rfl

theorem glastrevp_specCostOK (F : Nat) (c : Ctx) :
    specCostOK rLastRevP gidDefs F c { t := 7, toff := 1, cliff := 2, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [glastrevp_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 1) (evalF_lit_any _ _ _ 1)
  · exact toI_of_natCast_eq (m := 7) (evalF_lit_any _ _ _ 7)
  · exact toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops` is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

/-- ⚠⚠ NEGATIVE CONTROL — the column can REFUSE a wrong `clifford`. -/
theorem glastrevp_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (k : Cost) (hk : k.cliff ≠ 2) :
    ¬ specCostOK rLastRevP gidDefs F c k := by
  intro h
  have hmem : (ResKey.clifford, SExpr.lit 2) ∈ rLastRevP.resource := by
    rw [glastrevp_resource_is_the_parse]; simp
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF gidDefs F c (SExpr.lit 2)) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := 2) (evalF_lit_any _ _ _ 2)] at h2
  exact hk (by exact_mod_cast h2)


/-! ## §6 ★★★★★★ THE PER-BIT CELLS, AS `Gate`s THAT MATCH THE PARSE

★ Each cell below is the RIGHT-nested gate the `.prog` body parses to.  The legacy
`gidney_adder_bit_step_faithful_*` are the same gates LEFT-nested (§2b), so the two are
interchangeable under `applyNat` and NOT under `gateCom` — which is exactly why the parse-side
gate is defined here rather than the legacy one being quoted directly.

⚠ `gidIntG i` uses `3*i - 1` where the legacy uses `carry_idx (i-1)`.  At `i ≥ 1` these are the
same wire.  At `i = 0` they are NOT: ℕ-monus sends the legacy to `carry_idx 0 = 2` and the parse to
`0`.  The cell family is therefore only claimed at `i ≥ 1`, which is where `gidForwardProp` calls
it — and it is the same `i = 0` truncation that made `gidLast` emit `CX(q,q)` before its guard. -/

def gidFirstG : Gate :=
  Gate.seq (Gate.CCX 0 1 2) (Gate.seq (Gate.CX 2 3) (Gate.CX 2 4))

def gidIntG (i : Nat) : Gate :=
  Gate.seq (Gate.CCX (3*i) (3*i+1) (3*i+2))
    (Gate.seq (Gate.CX (3*i-1) (3*i+2))
      (Gate.seq (Gate.CX (3*i+2) (3*i+3)) (Gate.CX (3*i+2) (3*i+4))))

/-- ★★★★★ the parse-side FIRST cell has the legacy's action — `rfl`, by §2b. -/
theorem gidFirstG_applyNat (f : BasisFn) :
    Gate.applyNat gidFirstG f = Gate.applyNat gidney_adder_bit_step_faithful_first f := rfl

/-- ★★★★★ …and so does the INTERIOR cell, at every `i ≥ 1`. -/
theorem gidIntG_applyNat (J : Nat) (f : BasisFn) :
    Gate.applyNat (gidIntG (J+1)) f
      = Gate.applyNat (gidney_adder_bit_step_faithful_interior (J+1)) f := by
  show Gate.applyNat (Gate.CX (3*(J+1)+2) (3*(J+1)+4))
        (Gate.applyNat (Gate.CX (3*(J+1)+2) (3*(J+1)+3))
          (Gate.applyNat (Gate.CX (3*(J+1)-1) (3*(J+1)+2))
            (Gate.applyNat (Gate.CCX (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2)) f))) = _
  have h : 3*(J+1) - 1 = 3*J + 2 := by omega
  rw [h]
  rfl

/-! ### the CELL of `gidForwardProp`, by cases on the trip

★ `if i ≠ 0` cannot be resolved at a symbolic `i`, but inside `unrollAsc` the index is a bound `k`,
so a single `cases k` makes both branches `rfl` — the `gidneyForwardProp_lower` recipe from
`Corpus/MeasAdder/Proof.lean` §10, reused unchanged. -/

def gidPropCellG : Nat → Gate
  | 0     => gidFirstG
  | J + 1 => gidIntG (J+1)

abbrev fpBody : Circ :=
  Circ.ite (GPred.nonzero (GExpr.var "i"))
    (Circ.call "gidInterior" [GExpr.var "i"] MapExpr.idM)
    (Circ.call "gidFirst" [] MapExpr.idM)

theorem gidPropCell_lower (dim k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
        fpBody).toBaseCom [] dim venv 0
      = some (gateCom dim (gidPropCellG k)) := by
  rw [Nat.zero_add]
  cases k with
  | zero => rfl
  | succ J =>
      -- ⚠ the elaborator emits every wire as `0 + e`, and `Nat.add 0 e` does NOT reduce at a
      --   symbolic `e`.  At `k = 0` the wires are literals so `rfl` closes it; at `J+1` they are
      --   not, and `Nat.zero_add` is the only non-`rfl` step — the same one `fcCell_lower` pays.
      show _ = some (gateCom dim (gidIntG (J+1)))
      simp only [gidIntG, Nat.zero_add]
      -- ⚠ `rfl` on the whole `Option` equality does NOT close it: the LHS is `toBaseCom (elabAt …)`,
      --   which the elaborator will not unfold against a goal whose RHS still carries `0 + e`.
      --   Pushing under `some` with `congrArg` lets `Nat.zero_add` fire on the payload first, and
      --   then the two `BaseCom`s ARE definitionally equal.
      exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-- ★★★★★★ **THE PARSE OF `gidForwardProp` IS `ascGate gidPropCellG`.** -/
theorem gidForwardProp_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
        (Circ.call "gidForwardProp" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate gidPropCellG N)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
            fpBody) N).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _ gidPropCellG
    (fun k => gidPropCell_lower dim k F env venv) N

/-- ★★★★★★ **THE ASCENDING TREE HAS THE LEGACY CASCADE'S ACTION.**

⚠ This is the bridge §2b exists for, and it is where the legacy's non-uniform base case is paid
for.  `gidney_adder_forward_with_propagation` is `| 0 => I | 1 => first | n+2 => seq (prop …) …`,
so at `n = 1` it is `first` while `ascGate` is `seq I first`.  They are DIFFERENT TERMS and the
same FUNCTION; `applyNat` cannot tell them apart and `gateCom` can. -/
theorem ascGate_prop_applyNat : ∀ (n : Nat) (f : BasisFn),
    Gate.applyNat (ascGate gidPropCellG n) f
      = Gate.applyNat (gidney_adder_forward_with_propagation n) f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ m ih =>
      intro f
      cases m with
      | zero =>
          show Gate.applyNat (gidPropCellG 0) (Gate.applyNat (ascGate gidPropCellG 0) f) = _
          exact gidFirstG_applyNat f
      | succ J =>
          show Gate.applyNat (gidPropCellG (J+1)) (Gate.applyNat (ascGate gidPropCellG (J+1)) f) = _
          rw [ih f]
          exact gidIntG_applyNat J _


/-! ## §7 THE LAST CELL AND THE FULL FORWARD CASCADE

★ `gidLast` is the cell that carried the `CX(q,q)` defect until its `if i ≠ 0` guard was added.
The guard is why `gidLastG` is defined BY CASES: at trip `0` the body is the bare `CCX`, and only
at `J+1` does the chain `CX` appear.  The legacy `gidney_adder_bit_step_faithful_last` has NO
guard and is therefore claimed here only at `i ≥ 1`. -/

def gidLastG : Nat → Gate
  -- ⚠ THE `Gate.I` IS NOT DECORATION.  At `i = 0` the guard's ELSE branch is `skip`, which lowers
  --   to `Com.cskip`, so the parse is `useq (CCX …) cskip` — NOT the bare `CCX`.  `gateCom dim
  --   Gate.I = Com.cskip` is what makes the two match; dropping the `I` here fails `rfl` at trip 0.
  | 0     => Gate.seq (Gate.CCX 0 1 2) Gate.I
  | J + 1 => Gate.seq (Gate.CCX (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2))
               (Gate.CX (3*(J+1)-1) (3*(J+1)+2))

/-- ★★★★★ the guarded parse-side LAST cell IS the legacy one, at every `i ≥ 1`. -/
theorem gidLastG_eq (J : Nat) :
    gidLastG (J+1) = gidney_adder_bit_step_faithful_last (J+1) := by
  show Gate.seq _ _ = Gate.seq _ _
  have h : 3*(J+1) - 1 = 3*J + 2 := by omega
  rw [h]
  rfl

abbrev lastBody : Circ :=
  Circ.seq (Circ.CCX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
              (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))
              (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 2)))
    (Circ.ite (GPred.nonzero (GExpr.var "i"))
      (Circ.CX (GExpr.sub (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))
               (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 2)))
      Circ.skip)

theorem gidLast_lower_G (dim i F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
        (Circ.call "gidLast" [GExpr.lit i] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidLastG i)) := by
  cases i with
  | zero => rfl
  | succ J =>
      show _ = some (gateCom dim (gidLastG (J+1)))
      simp only [gidLastG, Nat.zero_add]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-! ### the full forward cascade -/

def gidFullG (n : Nat) : Gate := Gate.seq (ascGate gidPropCellG (n-1)) (gidLastG (n-1))

/-- ★★★★★★ **THE PARSE OF `gidForwardFull` IS `gidFullG`.**  Two statements, so ONE
    `toBaseCom_seq` (§13) over the two halves already pinned. -/
theorem gidForwardFull_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+10) env
        (Circ.call "gidForwardFull" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidFullG N)) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
            (Circ.call "gidForwardProp" [GExpr.lit (N-1)] MapExpr.idM))
          (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
            (Circ.call "gidLast" [GExpr.lit (N-1)] MapExpr.idM))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (gidForwardProp_lower_G dim (N-1) F env venv) (gidLast_lower_G dim (N-1) F env venv)

/-- ★★★★★ **THE FULL CASCADE HAS THE LEGACY'S ACTION**, at every width `≥ 2`.
    ⚠ Stated at `m+2` because `gidney_adder_forward_faithful_full` is `Gate.I` at `n ≤ 1` — the
    same non-uniform base case `ascGate_prop_applyNat` pays for one level down. -/
theorem gidFullG_applyNat (m : Nat) (f : BasisFn) :
    Gate.applyNat (gidFullG (m+2)) f
      = Gate.applyNat (gidney_adder_forward_faithful_full (m+2)) f := by
  show Gate.applyNat (gidLastG (m+1)) (Gate.applyNat (ascGate gidPropCellG (m+1)) f) = _
  rw [gidLastG_eq m, ascGate_prop_applyNat (m+1) f]
  rfl


/-! ## §8 ★★★★★★ THE PATCHED REVERSE CASCADE — a DESCENDING loop, so `downGate`

⚠ `gidPropRevPatched` writes `for n > j ≥ 0`, which parses to `unrollDown`/`downFrom` and lowers by
§12b's `toBaseCom_downFrom_gate` to a `downGate` — the THIRD loop shape, and the one that changes
the SEED rather than the tail.

★ The legacy `..._reverse_patched` cascade PREPENDS (`| n+2 => seq (int (n+1)) (prop (n+1))`) while
`downGate` accumulates left with a seed.  Those are different TERMS applying the same cells in the
same TIME ORDER, so the bridge is again at `applyNat`, not at `gateCom`. -/

/-- ★★★★★ the SEED comes out front.  This is what makes a `downGate` induction possible at all:
    the recursion changes the seed, so the seed has to be generalised before it can be peeled. -/
theorem applyNat_downGate_seed (gt : Nat → Gate) : ∀ (n : Nat) (seed : Gate) (f : BasisFn),
    Gate.applyNat (downGate gt seed n) f
      = Gate.applyNat (downGate gt Gate.I n) (Gate.applyNat seed f) := by
  intro n
  induction n with
  | zero => intro seed f; rfl
  | succ m ih =>
      intro seed f
      -- ⚠ BOTH sides carry a `downGate _ _ (m+1)`; the `show` peels BOTH before either `ih`
      --   fires, otherwise the second rewrite has nothing to match on the right.
      show Gate.applyNat (downGate gt (Gate.seq seed (gt m)) m) f
         = Gate.applyNat (downGate gt (Gate.seq Gate.I (gt m)) m) (Gate.applyNat seed f)
      rw [ih (Gate.seq seed (gt m)) f, ih (Gate.seq Gate.I (gt m)) (Gate.applyNat seed f)]
      rfl

/-! ### the reverse cells, parse-side -/

def gidFirstRevG : Gate :=
  Gate.seq (Gate.CX 2 4) (Gate.seq (Gate.CX 2 3) (Gate.CCX 0 1 2))

def gidIntRevG (i : Nat) : Gate :=
  Gate.seq (Gate.CX (3*i+2) (3*i+4))
    (Gate.seq (Gate.CX (3*i+2) (3*i+3))
      (Gate.seq (Gate.CX (3*i-1) (3*i+2)) (Gate.CCX (3*i) (3*i+1) (3*i+2))))

def gidFirstRevPG : Gate := Gate.seq gidFirstRevG (Gate.CX 0 2)

def gidIntRevPG (i : Nat) : Gate := Gate.seq (gidIntRevG i) (Gate.CX (3*i) (3*i+2))

/-- the cell of `gidPropRevPatched`, by cases on the trip — `first` at 0, `interior` above. -/
def gidPropRevCellG : Nat → Gate
  | 0     => gidFirstRevPG
  | J + 1 => gidIntRevPG (J+1)

theorem gidFirstRevPG_applyNat (f : BasisFn) :
    Gate.applyNat gidFirstRevPG f
      = Gate.applyNat gidney_adder_bit_step_faithful_first_reverse_patched f := rfl

theorem gidIntRevPG_applyNat (J : Nat) (f : BasisFn) :
    Gate.applyNat (gidIntRevPG (J+1)) f
      = Gate.applyNat (gidney_adder_bit_step_faithful_interior_reverse_patched (J+1)) f := by
  show Gate.applyNat (Gate.CX (3*(J+1)) (3*(J+1)+2))
        (Gate.applyNat (gidIntRevG (J+1)) f) = _
  have h : 3*(J+1) - 1 = 3*J + 2 := by omega
  show Gate.applyNat (Gate.CX (3*(J+1)) (3*(J+1)+2))
        (Gate.applyNat (Gate.CCX (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2))
          (Gate.applyNat (Gate.CX (3*(J+1)-1) (3*(J+1)+2))
            (Gate.applyNat (Gate.CX (3*(J+1)+2) (3*(J+1)+3))
              (Gate.applyNat (Gate.CX (3*(J+1)+2) (3*(J+1)+4)) f)))) = _
  rw [h]
  rfl

/-- ★★★★★★ **THE DESCENDING TREE HAS THE LEGACY REVERSE CASCADE'S ACTION.** -/
theorem downGate_propRev_applyNat : ∀ (n : Nat) (f : BasisFn),
    Gate.applyNat (downGate gidPropRevCellG Gate.I n) f
      = Gate.applyNat (gidney_adder_forward_with_propagation_reverse_patched n) f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ m ih =>
      intro f
      cases m with
      | zero =>
          show Gate.applyNat (downGate gidPropRevCellG (Gate.seq Gate.I (gidPropRevCellG 0)) 0) f = _
          exact gidFirstRevPG_applyNat f
      | succ J =>
          show Gate.applyNat
                (downGate gidPropRevCellG (Gate.seq Gate.I (gidPropRevCellG (J+1))) (J+1)) f = _
          rw [applyNat_downGate_seed gidPropRevCellG (J+1) (Gate.seq Gate.I (gidPropRevCellG (J+1))) f,
              ih (Gate.applyNat (Gate.seq Gate.I (gidPropRevCellG (J+1))) f)]
          show _ = Gate.applyNat (gidney_adder_forward_with_propagation_reverse_patched (J+1))
                    (Gate.applyNat
                      (gidney_adder_bit_step_faithful_interior_reverse_patched (J+1)) f)
          rw [← gidIntRevPG_applyNat J f]
          rfl


/-! ## §9 ★★★★★★ THE REVERSE LOWERINGS, AND `gidAdder` — the parse, end to end -/

abbrev fprBody : Circ :=
  Circ.ite (GPred.nonzero (GExpr.var "j"))
    (Circ.call "gidInteriorRevPatched" [GExpr.var "j"] MapExpr.idM)
    (Circ.call "gidFirstRevPatched" [] MapExpr.idM)

theorem gidPropRevCell_lower (dim k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+8) (("j", k) :: env)
        fprBody).toBaseCom [] dim venv 0
      = some (gateCom dim (gidPropRevCellG k)) := by
  cases k with
  | zero => rfl
  | succ J =>
      show _ = some (gateCom dim (gidIntRevPG (J+1)))
      simp only [gidIntRevPG, gidIntRevG, Nat.zero_add]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)

/-- ★★★★★★ **THE PARSE OF `gidPropRevPatched` IS `downGate gidPropRevCellG Gate.I`.**
    ⚠ A descending loop is `downFrom … Circ.skip`, and its seed lowers to `Com.cskip = gateCom I`. -/
theorem gidPropRevPatched_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+10) env
        (Circ.call "gidPropRevPatched" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (downGate gidPropRevCellG Gate.I N)) := by
  show (FormalRV.QParam.downFrom
          (fun k => FormalRV.QParam.elabAt gidGadgets [] (F+8) (("j", k) :: env) fprBody)
          Circ.skip N).toBaseCom [] dim venv 0 = _
  exact toBaseCom_downFrom_gate [] venv 0 _ gidPropRevCellG
    (fun k => gidPropRevCell_lower dim k F env venv) N Circ.skip Gate.I rfl

def gidLastRevPG : Nat → Gate
  -- ⚠ the guard comes FIRST in `gidLastRev`, so at trip 0 the parse is `seq skip (CCX)` —
  --   the `Gate.I` is on the LEFT.  It is on the RIGHT in `gidLastG`, where the guard is last.
  | 0     => Gate.seq (Gate.seq Gate.I (Gate.CCX 0 1 2)) (Gate.CX 0 2)
  | J + 1 => Gate.seq (Gate.seq (Gate.CX (3*(J+1)-1) (3*(J+1)+2))
                        (Gate.CCX (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2)))
               (Gate.CX (3*(J+1)) (3*(J+1)+2))

theorem gidLastRevPG_applyNat (J : Nat) (f : BasisFn) :
    Gate.applyNat (gidLastRevPG (J+1)) f
      = Gate.applyNat (gidney_adder_bit_step_faithful_last_reverse_patched (J+1)) f := by
  show Gate.applyNat (Gate.CX (3*(J+1)) (3*(J+1)+2))
        (Gate.applyNat (Gate.CCX (3*(J+1)) (3*(J+1)+1) (3*(J+1)+2))
          (Gate.applyNat (Gate.CX (3*(J+1)-1) (3*(J+1)+2)) f)) = _
  have h : 3*(J+1) - 1 = 3*J + 2 := by omega
  rw [h]
  rfl

theorem gidLastRevP_lower_G (dim i F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+12) env
        (Circ.call "gidLastRevPatched" [GExpr.lit i] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidLastRevPG i)) := by
  cases i with
  | zero => rfl
  | succ J =>
      show _ = some (gateCom dim (gidLastRevPG (J+1)))
      simp only [gidLastRevPG, Nat.zero_add]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)

def gidFullRevPG (n : Nat) : Gate :=
  Gate.seq (gidLastRevPG (n-1)) (downGate gidPropRevCellG Gate.I (n-1))

theorem gidForwardFullRevPatched_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+14) env
        (Circ.call "gidForwardFullRevPatched" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidFullRevPG N)) := by
  show (Circ.seq
          (FormalRV.QParam.elabAt gidGadgets [] (F+12) env
            (Circ.call "gidLastRevPatched" [GExpr.lit (N-1)] MapExpr.idM))
          (FormalRV.QParam.elabAt gidGadgets [] (F+12) env
            (Circ.call "gidPropRevPatched" [GExpr.lit (N-1)] MapExpr.idM))).toBaseCom
              [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (gidLastRevP_lower_G dim (N-1) F env venv)
    (gidPropRevPatched_lower_G dim (N-1) (F+2) env venv)

theorem gidFullRevPG_applyNat (m : Nat) (f : BasisFn) :
    Gate.applyNat (gidFullRevPG (m+2)) f
      = Gate.applyNat (gidney_adder_forward_faithful_full_reverse_patched (m+2)) f := by
  show Gate.applyNat (downGate gidPropRevCellG Gate.I (m+1))
        (Gate.applyNat (gidLastRevPG (m+1)) f) = _
  rw [gidLastRevPG_applyNat m f, downGate_propRev_applyNat (m+1) _]
  rfl

/-! ### ★★★★★★ `gidAdder` — three statements, two `toBaseCom_seq`s -/

def gidAdderG (n : Nat) : Gate :=
  Gate.seq (gidFullG n) (Gate.seq (gateOfCascade n) (gidFullRevPG n))
where gateOfCascade (n : Nat) : Gate := gidney_final_cx_cascade n

set_option maxHeartbeats 1000000 in
theorem gidAdder_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+17) env
        (Circ.call "gidAdder" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidAdderG N)) := by
  -- ⚠ A `.seq` DECREMENTS FUEL and a three-statement body parses RIGHT-nested as
  --   `s₁ ⨾ (s₂ ⨾ s₃)`, so from an outer `F+17` the call costs 1, the outer seq 1 and the inner
  --   seq 1: the three statements sit at `F+15`, `F+14`, `F+14`.  ONE fixed fuel cannot serve all
  --   three positions, and the deepest callee here needs `F+14`.
  show (Circ.seq
          (FormalRV.QParam.elabAt gidGadgets [] (F+15) env
            (Circ.call "gidForwardFull" [GExpr.lit N] MapExpr.idM))
          (Circ.seq
            (FormalRV.QParam.elabAt gidGadgets [] (F+14) env
              (Circ.call "gidFinalCxCascade" [GExpr.lit N] MapExpr.idM))
            (FormalRV.QParam.elabAt gidGadgets [] (F+14) env
              (Circ.call "gidForwardFullRevPatched" [GExpr.lit N] MapExpr.idM)))).toBaseCom
                [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (gidForwardFull_lower_G dim N (F+5) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (gidFinalCx_lower_G dim N (F+6) env venv)
      (gidForwardFullRevPatched_lower_G dim N F env venv))

/-- ★★★★★★ **THE PARSE OF `gidAdder` HAS THE LEGACY ADDER'S ACTION.**

⚠ The legacy top level is LEFT-nested — `seq (seq forward finalCx) reverse` — and the `.prog`'s
three statements parse RIGHT-nested.  §2b is what lets the two meet. -/
theorem gidAdderG_applyNat (m : Nat) (f : BasisFn) :
    Gate.applyNat (gidAdderG (m+2)) f
      = Gate.applyNat (gidney_adder_full_faithful_no_measurement_patched (m+2)) f := by
  show Gate.applyNat (gidFullRevPG (m+2))
        (Gate.applyNat (gidney_final_cx_cascade (m+2))
          (Gate.applyNat (gidFullG (m+2)) f)) = _
  rw [gidFullG_applyNat m f, gidFullRevPG_applyNat m _]
  rfl


/-! ## §10 THE CARRY BAND, AND `gidAdder`'s `Gate.WellTyped`

★ The carry band completes the stride-3 triple; `wires_gid_read`/`_target` are §2's other two.
★ `WellTyped` comes from §12b″'s three loop lemmas plus one `omega` per cell — no induction is
written here, which is the point of having put them on the rail. -/

theorem wires_gid_carry (de : DefEnv) (F : Nat) (c : Ctx) (N : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.lit 2)
          (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 2)) (SExpr.lit 3))
      = strideWires 2 3 N := by
  rw [wires_strided_q de F c _ _ _ 2 (3*N+2) 3 (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ (3*N) 2 (valN_mul _ _ _ _ _ 3 N (valN_lit _ _ _ _) hn)
          (valN_lit _ _ _ _)) (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

/-! ### `WellTyped`, cell by cell -/

theorem gidPropCellG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (k : Nat) (hk : k < N - 1) :
    Gate.WellTyped dim (gidPropCellG k) := by
  cases k with
  | zero => exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
                   ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  | succ J =>
      refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩

theorem gidLastG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (hN : 2 ≤ N) :
    Gate.WellTyped dim (gidLastG (N-1)) := by
  cases h : N - 1 with
  | zero => exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
  | succ J =>
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
             ⟨by omega, by omega, by omega⟩⟩

theorem gidFullG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (hN : 2 ≤ N) :
    Gate.WellTyped dim (gidFullG N) :=
  ⟨ascGate_wellTyped gidPropCellG (by omega) (N-1)
      (fun k hk => gidPropCellG_wt dim N hdim k hk),
   gidLastG_wt dim N hdim hN⟩

theorem gidFinalCx_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) :
    Gate.WellTyped dim (gidney_final_cx_cascade N) :=
  gate_wellTyped_mono (gidney_final_cx_cascade_wellTyped N N (le_refl N))
    (by unfold adder_n_qubits; omega)

theorem gidPropRevCellG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (k : Nat) (hk : k < N - 1) :
    Gate.WellTyped dim (gidPropRevCellG k) := by
  cases k with
  | zero =>
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
  | succ J =>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩

theorem gidLastRevPG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (hN : 2 ≤ N) :
    Gate.WellTyped dim (gidLastRevPG (N-1)) := by
  cases h : N - 1 with
  | zero =>
      exact ⟨⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩,
             ⟨by omega, by omega, by omega⟩⟩
  | succ J =>
      exact ⟨⟨⟨by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩,
             ⟨by omega, by omega, by omega⟩⟩

theorem gidFullRevPG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (hN : 2 ≤ N) :
    Gate.WellTyped dim (gidFullRevPG N) :=
  ⟨gidLastRevPG_wt dim N hdim hN,
   -- ⚠ the seed's obligation is `Gate.WellTyped dim Gate.I`, which is DEFINITIONALLY `0 < dim`
   --   but not SYNTACTICALLY: `omega` cannot see through the definition and reports a spurious
   --   counterexample.  The `show` is what hands it a goal it can read.
   downGate_wellTyped gidPropRevCellG (N-1) Gate.I (by show (0:Nat) < dim; omega)
     (fun k hk => gidPropRevCellG_wt dim N hdim k hk)⟩

/-- ★★★★★ `gidAdder`'s parse is WELL TYPED — three components, each from §12b″ plus `omega`. -/
theorem gidAdderG_wt (dim N : Nat) (hdim : 3*N + 2 ≤ dim) (hN : 2 ≤ N) :
    Gate.WellTyped dim (gidAdderG N) :=
  ⟨gidFullG_wt dim N hdim hN, gidFinalCx_wt dim N hdim, gidFullRevPG_wt dim N hdim hN⟩


/-! ## §11 ★★★★★★ THE ENCODING BRIDGE — `TRANSPLANT.md`'s obligation (A), the only new work

★ The corpus writes three bands; the prior design writes one function `adder_input_F`.  This says
they are THE SAME ASSIGNMENT — a FUNCTION equality, not an agreement on the cells we care about.

⚠ Off the bands both sides must also agree, and there they do for a structural reason rather than a
numeric one: past `3*N` the corpus has written nothing (so `fun _ => false`) and `adder_input_F`'s
`decide (k / 3 < n)` guard is false.  The stride-3 layout TILES `[0, 3N)` exactly — read, target
and carry take `k % 3 = 0, 1, 2` — so the `funext` has no uncovered case.  A layout that did not
tile would leave a hole here, which is what makes this the obligation worth writing out. -/

abbrev gidReadBand : Band :=
  Band.strided Space.q (.lit 0) (SExpr.mul (.lit 3) (.var "n")) (.lit 3)
abbrev gidTargetBand : Band :=
  Band.strided Space.q (.lit 1) (SExpr.add (SExpr.mul (.lit 3) (.var "n")) (.lit 1)) (.lit 3)
abbrev gidCarryBand : Band :=
  Band.strided Space.q (.lit 2) (SExpr.add (SExpr.mul (.lit 3) (.var "n")) (.lit 2)) (.lit 3)

theorem mem_strideWires_iff (a st n w : Nat) :
    w ∈ strideWires a st n ↔ ∃ j, j < n ∧ w = a + st * j := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

set_option maxHeartbeats 1000000 in
theorem gidAdder_basisOf (de : DefEnv) (F : Nat) (c : Ctx) (N ja jb : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ))
    (ha : SExpr.evalF de F c (SExpr.var "a") = (ja : ℂ))
    (hb : SExpr.evalF de F c (SExpr.var "b") = (jb : ℂ)) :
    basisOf de F c
        (Writer.tensor
          (Writer.tensor (Writer.ketE (.var "a") gidReadBand)
                         (Writer.ketE (.var "b") gidTargetBand))
          (Writer.ketConst false gidCarryBand)) (fun _ => false)
      = adder_input_F N ja jb := by
  simp only [basisOf, wires_gid_read de F c N hn, wires_gid_target de F c N hn,
             wires_gid_carry de F c N hn, valN_toN ha, valN_toN hb]
  funext w
  -- the CARRY band first: it is the outermost write.
  by_cases hc : w ∈ strideWires 2 3 N
  · rw [foldl_setAtC_mem false _ _ w hc]
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires_iff 2 3 N w).mp hc
    show false = adder_input_F N ja jb (2 + 3 * j)
    have hm : (2 + 3 * j) % 3 = 2 := by omega
    show false = (match (2 + 3*j) % 3 with | 0 => _ | 1 => _ | _ => false)
    rw [hm]
  · rw [foldl_setAtC_notMem false _ _ w
        (fun q hq hqw => hc (hqw ▸ hq))]
    -- then the TARGET band, then the READ band.
    by_cases ht : w ∈ strideWires 1 3 N
    · obtain ⟨j, hj, rfl⟩ := (mem_strideWires_iff 1 3 N w).mp ht
      rw [writeBits_stride_at 1 3 jb (by omega) N _ j hj]
      show Nat.testBit jb j = adder_input_F N ja jb (1 + 3 * j)
      have hm : (1 + 3 * j) % 3 = 1 := by omega
      have hd : (1 + 3 * j) / 3 = j := by omega
      show _ = (match (1 + 3*j) % 3 with
                | 0 => decide ((1+3*j)/3 < N) && ja.testBit ((1+3*j)/3)
                | 1 => decide ((1+3*j)/3 < N) && jb.testBit ((1+3*j)/3)
                | _ => false)
      rw [hm, hd, decide_eq_true hj]
      rfl
    · rw [writeBits_stride_off 1 3 jb N _ w
          (fun i hi hiw => ht ((mem_strideWires_iff 1 3 N w).mpr ⟨i, hi, hiw⟩))]
      by_cases hr : w ∈ strideWires 0 3 N
      · obtain ⟨j, hj, rfl⟩ := (mem_strideWires_iff 0 3 N w).mp hr
        rw [writeBits_stride_at 0 3 ja (by omega) N _ j hj]
        show Nat.testBit ja j = adder_input_F N ja jb (0 + 3 * j)
        have hm : (0 + 3 * j) % 3 = 0 := by omega
        have hd : (0 + 3 * j) / 3 = j := by omega
        show _ = (match (0 + 3*j) % 3 with
                  | 0 => decide ((0+3*j)/3 < N) && ja.testBit ((0+3*j)/3)
                  | 1 => decide ((0+3*j)/3 < N) && jb.testBit ((0+3*j)/3)
                  | _ => false)
        rw [hm, hd, decide_eq_true hj]
        rfl
      · rw [writeBits_stride_off 0 3 ja N _ w
            (fun i hi hiw => hr ((mem_strideWires_iff 0 3 N w).mpr ⟨i, hi, hiw⟩))]
        -- OFF EVERY BAND.  The three bands tile `[0, 3N)`, so `w` is at or above it.
        show false = adder_input_F N ja jb w
        have hw : ¬ (w / 3 < N) := by
          intro hlt
          have h3 : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
          rcases h3 with h | h | h
          · exact hr ((mem_strideWires_iff 0 3 N w).mpr ⟨w / 3, hlt, by omega⟩)
          · exact ht ((mem_strideWires_iff 1 3 N w).mpr ⟨w / 3, hlt, by omega⟩)
          · exact hc ((mem_strideWires_iff 2 3 N w).mpr ⟨w / 3, hlt, by omega⟩)
        show _ = (match w % 3 with
                  | 0 => decide (w/3 < N) && ja.testBit (w/3)
                  | 1 => decide (w/3 < N) && jb.testBit (w/3)
                  | _ => false)
        rw [decide_eq_false hw]
        rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with h | h | h <;> rw [h] <;> rfl


/-! ## §12 ★★★★★★ **THE `gidAdder` ROW** — every §12c input assembled

★ The three `ensures` cell families come straight off `gidney_adder_correct_full`:
    READ band   its third conjunct, per index, directly;
    TARGET band `gidney_target_val_testBit` composed with its second conjunct;
    CARRY band  its fourth conjunct.
NO ARITHMETIC IS PROVED HERE — the row is an assembly. -/

theorem gidAdder_binders : gidAdderReq.binders
    = [("a", some (SExpr.pow (.lit 2) (.var "n"))), ("b", some (SExpr.pow (.lit 2) (.var "n")))] :=
  rfl

theorem gidAdder_assumes : gidAdderReq.assumes
    = some { ket := .w (Writer.tensor
        (Writer.tensor (Writer.ketE (.var "a") gidReadBand)
                       (Writer.ketE (.var "b") gidTargetBand))
        (Writer.ketConst false gidCarryBand)) } := rfl

theorem gidAdder_ensures : gidAdderReq.ensures
    = some { ket := .w (Writer.tensor
        (Writer.tensor (Writer.ketE (.var "a") gidReadBand)
          (Writer.ketE (SExpr.mod (SExpr.add (.var "a") (.var "b"))
                                  (SExpr.pow (.lit 2) (.var "n"))) gidTargetBand))
        (Writer.ketConst false gidCarryBand)) } := rfl

set_option maxHeartbeats 4000000 in
theorem gidAdder_correct (F : Nat) (c : Ctx) (dim N : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hN : 2 ≤ N) (hdim : 3*N + 2 ≤ dim) :
    specTriple gidAdderReq gidDefs F c dim (gateCom dim (gidAdderG N)) := by
  refine specTriple_of_gate_transplant gidAdderReq gidDefs F c dim (gidAdderG N) _ _
    (fun c' => adder_input_F N (toN (SExpr.evalF gidDefs F c' (.var "a")))
                              (toN (SExpr.evalF gidDefs F c' (.var "b"))))
    gidAdder_assumes gidAdder_ensures rfl rfl (gidAdderG_wt dim N hdim hN) ?_
  rw [gidAdder_binders]
  intro ja hja jb hjb
  set cc := (c.withVar "a" ((ja : Nat) : ℂ)).withVar "b" ((jb : Nat) : ℂ) with hcc
  have hn : SExpr.evalF gidDefs F cc (SExpr.var "n") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have ha : SExpr.evalF gidDefs F cc (SExpr.var "a") = ((ja : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hb : SExpr.evalF gidDefs F cc (SExpr.var "b") = ((jb : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hpow : ∀ (d : Ctx), SExpr.evalF gidDefs F d (SExpr.var "n") = (N : ℂ) →
      toN (SExpr.evalF gidDefs F d (SExpr.pow (.lit 2) (.var "n"))) = 2^N := by
    intro d hd; exact valN_toN (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) hd)
  have hjaN : ja < 2^N := by rw [hpow c (valN_var _ _ _ _ _ hnc)] at hja; exact hja
  have hjbN : jb < 2^N := by
    rw [hpow (c.withVar "a" ((ja : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using hnc))] at hjb
    exact hjb
  have henc : adder_input_F N (toN (SExpr.evalF gidDefs F cc (.var "a")))
                              (toN (SExpr.evalF gidDefs F cc (.var "b")))
      = adder_input_F N ja jb := by rw [valN_toN ha, valN_toN hb]
  have hfull := gidney_adder_correct_full N ja jb hN hjaN hjbN
  refine ⟨?_, ?_⟩
  · -- (A) the ENCODING BRIDGE, §11
    simp only [henc]
    exact gidAdder_basisOf gidDefs F cc N ja jb hn ha hb
  · -- (B) the OLD THEOREM, per cell
    intro p hp
    simp only [henc]
    have hV : toN (SExpr.evalF gidDefs F cc
        (SExpr.mod (SExpr.add (.var "a") (.var "b")) (SExpr.pow (.lit 2) (.var "n"))))
        = (ja + jb) % 2^N :=
      valN_toN (valN_mod _ _ _ _ _ (ja+jb) (2^N)
        (valN_add _ _ _ _ _ ja jb ha hb)
        (valN_pow _ _ _ _ _ 2 N (valN_lit _ _ _ _) hn) (Nat.two_pow_pos N))
    simp only [writerCells, wires_gid_read gidDefs F cc N hn,
               wires_gid_target gidDefs F cc N hn, wires_gid_carry gidDefs F cc N hn,
               hV, valN_toN ha, List.mem_append, List.mem_map] at hp
    -- the ACTION is the legacy adder's (§9)
    have hact : ∀ w, Gate.applyNat (gidAdderG N) (adder_input_F N ja jb) w
        = Gate.applyNat (gidney_adder_full_faithful_no_measurement_patched N)
            (adder_input_F N ja jb) w := by
      intro w
      cases h : N with
      | zero => omega
      | succ M => cases M with
        | zero => omega
        | succ K =>
            subst h
            rw [gidAdderG_applyNat K (adder_input_F (K+2) ja jb)]
    rcases hp with (hp | hp) | hp
    · -- the READ band — preserved
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hact]
      rw [show (0:Nat) + 3 * q.2 = read_idx q.2 by unfold read_idx; omega]
      exact hfull.2.2.1 q.2 hlt
    · -- the TARGET band — `gidney_target_val_testBit` composed with the value conjunct
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 1 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hact]
      -- ⚠ the `h` of `gidney_target_val_testBit` must be given EXPLICITLY: in the ← direction it
      --   is the head of the pattern, and a `_` there is a metavariable `rw` refuses.
      rw [show (1:Nat) + 3 * q.2 = target_idx q.2 by unfold target_idx; omega,
          ← gidney_target_val_testBit N
              (Gate.applyNat (gidney_adder_full_faithful_no_measurement_patched N)
                (adder_input_F N ja jb)) q.2 hlt,
          hfull.2.1]
    · -- the CARRY band — cleared, which is what "patched" buys
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 2 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hact]
      rw [show (2:Nat) + 3 * q.2 = carry_idx q.2 by unfold carry_idx; omega]
      exact hfull.2.2.2 q.2 hlt

/-- the lowering at the `var` spelling the row's `hC` is written in.  ★ `elabAt` literalises
    arguments immediately, so this is DEFEQ to the `lit` form and costs nothing (TRANSPLANT.md). -/
theorem gidAdder_lower (dim N : Nat) :
    (FormalRV.QParam.elabAt gidGadgets [] 17 [("n", N)]
        (Circ.call "gidAdder" [GExpr.var "n"] MapExpr.idM)).toBaseCom [] dim [("n", N)] 0
      = some (gateCom dim (gidAdderG N)) :=
  gidAdder_lower_G dim N 0 _ _

/-- ★★★★★★ **THE TWO HALVES MEET** for the Gidney adder. -/
theorem gidAdder_meets_its_spec (F : Nat) (c : Ctx) (dim N : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hN : 2 ≤ N) (hdim : 3*N + 2 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt gidGadgets [] 17 [("n", N)]
            (Circ.call "gidAdder" [GExpr.var "n"] MapExpr.idM)).toBaseCom
              [] dim [("n", N)] 0 = some C) :
    specTriple gidAdderReq gidDefs F c dim C := by
  rw [gidAdder_lower] at hC
  cases hC
  exact gidAdder_correct F c dim N hnc hN hdim

/-- ⚠⚠ ANTI-VACUITY at the SMALLEST legal setting (`n = 2`, `dim = 8`), with `hC` supplied by the
    corpus's own lowering rather than assumed. -/
theorem gidAdder_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) :
    specTriple gidAdderReq gidDefs F c 8 (gateCom 8 (gidAdderG 2)) :=
  gidAdder_meets_its_spec F c 8 2 hnc (by omega) (by omega) _ (gidAdder_lower 8 2)

end FormalRV.QParamSpec.CorpusArithGidney
