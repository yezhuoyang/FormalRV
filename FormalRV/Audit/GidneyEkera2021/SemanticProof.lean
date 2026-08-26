/-
  FormalRV.Audit.GidneyEkera2021.SemanticProof — ★★★★★ **GE2021's `assumes`/`ensures` COLUMN,
  GADGET BY GADGET, AS THE PARSE OF `60_GE2021.prog`.**

  ⚠ REBUILD MARKER 2026-08-25/a: a `.prog` edit does NOT invalidate this olean (lake does not track
  `.prog`, and `touch` does not help — it hashes content).  After editing `60_GE2021.prog`, change
  THIS file or every constant below silently keeps the OLD parse.

  ## ★★★ WHAT THIS FILE IS

  The SEMANTIC half of the audit, beside `ResourceProof.lean`'s COST half and on the same
  canonical path.  Two lemma shapes per row and nothing else:

    `<g>_lower`   : `(elabAt geGadgets … (Circ.call "<g>" …)).toBaseCom … = some <C>`
                    -- the parsed CALL lowers to a NAMED `BaseCom`
    `<g>_correct` : `specTriple <parsedReq> geDefs <fuel> <ctx> dim <C>`
                    -- …and that `BaseCom` satisfies the PARSED block

  ⚠⚠ **THE OBLIGATION IS THE PARSE.**  Every `specTriple` below is applied to a
  `qparmspec_def` constant read off `60_GE2021.prog` by the elaborator — never to a `SpecBlock`
  written in Lean.  A row that restated the block in Lean would prove the same mathematics beside
  the artifact and say nothing about it.

  ## ★★ NOTHING IS RE-DERIVED

  `FormalRV/QParamSpec/Corpus/Rail.lean` is the whole calculus: §4 `specTriple_of_basis_relabel`
  is the driver, §2's `c_eval_x_basis` is the gate. This file contributes no semantics.

  ## ⚠⚠ WHAT IS AND IS NOT PROVED HERE — said before any coverage number

  `specTriple` is the `assumes ⟹ ensures` column ONLY.  `outcomes` is a SEPARATE obligation
  (`Meaning.specOutcomes`, the Born read-off) and is proved for nothing here; `resource` is
  `ResourceProof.lean`'s.  A row below closes ONE of a block's four columns.

  ⚠ `specTriple` is PHASE-BLIND (`spectriple-is-phase-blind`), so a row that closes here has said
  nothing about a global phase.  None of the rows below carries one.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamBinding
-- for `kb_measureBandAt` / `BitAt` — the BIT-GENERAL transport `readout` needs.
import FormalRV.QParamSpec.GroverReadout
-- for `specTriple_of_expMeasure` — `gExpAllMeasure` is BYTE-IDENTICAL to `80_CainXu2026.prog`'s
-- `cxExpMeasure`, so the row is an INSTANTIATION of the shared driver, not a second proof.
import FormalRV.QParamSpec.Corpus.MeasBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParam (elabAt)
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.GroverAncilla (BitAt bitAt_pureOf)
open FormalRV.QParamSpec.GroverReadout (kb_measureBandAt)
open FormalRV.QParamSpec.CorpusMeasBasis

/-! ## §1 THE FILE, BOUND — every constant is the elaborator reading the artifact off disk -/

prog_env geGadgets from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
qparmspec_defs geDefs from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

qparmspec_def geHoldCtrlReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "holdCtrl"
qparmspec_def geHadReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "hadamards"
qparmspec_def geReadoutReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "readout"
qparmspec_def geEMReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "gExpAllMeasure"

/-- ★ The shape of the file, pinned, so a drifting `.prog` moves this line rather than leaving the
constants above silently rebound.  ⚠ Same number `ResourceProof.lean` pins — deliberately, so the
two halves of the audit cannot come to be about different files. -/
theorem geGadgets_count : geGadgets.length = 35 := rfl

/-! ## §1b ★★★★★★ THE `Nat` MODEL OF `xorBitAt` AND `copyWindow` — the arithmetic half of
`copyWindowTo`, with NO parse in it

★ Written first and kept separate on purpose: these are statements about `Nat`, so they can be read
and checked without any of the `.prog` machinery, and a fuel-bookkeeping mistake in the value chain
(§3) cannot silently change what they say.

    define xorBitAt(x, p, v)  = x%2^p + 2^p*(bit(x, p) ⊕ v) + 2^(p+1)*(x >> (p+1))
    define copyWindow(0,   f, w, yBase, j, addrBase) = f
    define copyWindow(n+1, f, w, yBase, j, addrBase) =
             xorBitAt(copyWindow(n, …), copyTgt(addrBase, n), bit(f, copySrc(w, yBase, j, n)))

⚠ `xorBitAt` is "x with bit p replaced by `x_p ⊕ v`" written out in ARITHMETIC, and the three
summands occupy DISJOINT bit ranges — below `p`, exactly `p`, and above `p`.  That is the whole
content, and `Nat.testBit_two_pow_mul_add` is the primitive that reads it. -/

/-- ★ `bit` is 0 or 1 — the bound every `xorBitAt` step needs. -/
theorem bitN_lt_two (x k : Nat) : bitN x k < 2 := by
  unfold bitN; cases Nat.testBit x k <;> decide

/-- the `.prog`'s `xorBitAt`, as a `Nat` function.  ⚠ Transcribed operator-for-operator, NOT
simplified to `x ^^^ (v * 2^p)` — the row must be about what the artifact says. -/
def xorBitAtN (x p v : Nat) : Nat :=
  x % 2^p + 2^p * (Nat.xor (bitN x p) v) + 2^(p+1) * (x >>> (p+1))

/-- ★ the regrouping that makes the three summands one `2^p * _ + lo`, which is the shape
`Nat.testBit_two_pow_mul_add` consumes. -/
theorem xorBitAtN_group (x p v : Nat) :
    xorBitAtN x p v = 2^p * (Nat.xor (bitN x p) v + 2 * (x >>> (p+1))) + x % 2^p := by
  unfold xorBitAtN
  have h : (2:Nat)^(p+1) = 2^p * 2 := by rw [pow_succ]
  rw [h]; ring

/-- ★★★★★ **`xorBitAt` TOUCHES BIT `p` AND NOTHING ELSE** — the off-bit half. -/
theorem testBit_xorBitAtN_off (x p v q : Nat) (hv : v < 2) (hq : q ≠ p) :
    Nat.testBit (xorBitAtN x p v) q = Nat.testBit x q := by
  have hb : Nat.xor (bitN x p) v < 2 := by
    unfold bitN; cases Nat.testBit x p <;> interval_cases v <;> decide
  rw [xorBitAtN_group,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos p)) q]
  by_cases hlt : q < p
  · rw [if_pos hlt, Nat.testBit_mod_two_pow]
    simp [hlt]
  · rw [if_neg hlt]
    have hgt : p + 1 ≤ q := by omega
    -- above `p` the value is the shifted tail, and the shift composes
    rw [show Nat.xor (bitN x p) v + 2 * (x >>> (p+1))
           = 2^1 * (x >>> (p+1)) + Nat.xor (bitN x p) v from by ring,
        Nat.testBit_two_pow_mul_add _ (by simpa using hb) (q - p)]
    rw [if_neg (by omega), Nat.testBit_shiftRight]
    congr 1
    omega

/-- ★★★★★ …and the AT-bit half: bit `p` becomes `x_p ⊕ v`. -/
theorem testBit_xorBitAtN_at (x p v : Nat) (hv : v < 2) :
    Nat.testBit (xorBitAtN x p v) p = xor (Nat.testBit x p) (decide (v = 1)) := by
  have hb : Nat.xor (bitN x p) v < 2 := by
    unfold bitN; cases Nat.testBit x p <;> interval_cases v <;> decide
  rw [xorBitAtN_group,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos p)) p,
      if_neg (by omega),
      show Nat.xor (bitN x p) v + 2 * (x >>> (p+1))
         = 2^1 * (x >>> (p+1)) + Nat.xor (bitN x p) v from by ring,
      Nat.testBit_two_pow_mul_add _ (by simpa using hb) (p - p),
      if_pos (by omega)]
  unfold bitN
  cases hx : Nat.testBit x p <;> interval_cases v <;> simp [Nat.testBit] <;> decide

/-- the `.prog`'s `copyWindow`, as a `Nat` function.  ⚠ The recursion variable is the FIRST
argument and counts trips, exactly as the `define`'s `0` / `n+1` split does. -/
def copyWindowN (f w yBase j addrBase : Nat) : Nat → Nat
  | 0     => f
  | n + 1 => xorBitAtN (copyWindowN f w yBase j addrBase n) (addrBase + n)
               (bitN f (yBase + j * w + n))

/-- ★★★★★★ **WHAT `copyWindow` DOES TO EACH WIRE** — and it is the whole mathematical content of
the row.  Trip `i` XORs source bit `i` into target wire `addrBase + i`; every other wire is
untouched.

⚠ THE DISJOINTNESS `requires` IS LOAD-BEARING HERE AND NOWHERE ELSE: without it a later trip could
read a wire an earlier trip had already written, and `f`'s bit would not be the source. -/
theorem testBit_copyWindowN_off (f w yBase j addrBase : Nat) :
    ∀ (n q : Nat), (∀ i, i < n → q ≠ addrBase + i) →
      Nat.testBit (copyWindowN f w yBase j addrBase n) q = Nat.testBit f q := by
  intro n
  induction n with
  | zero => intro q _; rfl
  | succ m ih =>
      intro q hq
      show Nat.testBit (xorBitAtN (copyWindowN f w yBase j addrBase m) (addrBase + m) _) q = _
      rw [testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two f _) (hq m (by omega))]
      exact ih q (fun i hi => hq i (by omega))

theorem testBit_copyWindowN_at (f w yBase j addrBase : Nat) :
    ∀ (n i : Nat), i < n →
      Nat.testBit (copyWindowN f w yBase j addrBase n) (addrBase + i)
        = xor (Nat.testBit f (addrBase + i)) (Nat.testBit f (yBase + j * w + i)) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
      intro i hi
      show Nat.testBit (xorBitAtN (copyWindowN f w yBase j addrBase m) (addrBase + m)
             (bitN f (yBase + j * w + m))) (addrBase + i) = _
      by_cases him : i = m
      · subst him
        rw [testBit_xorBitAtN_at _ _ _ (bitN_lt_two f _),
            -- the accumulated value still carries `f`'s bit at the target, because earlier trips
            -- wrote only targets `addrBase + i'` with `i' < i`
            testBit_copyWindowN_off f w yBase j addrBase i (addrBase + i)
              (fun i' hi' => by omega)]
        unfold bitN
        cases Nat.testBit f (yBase + j * w + i) <;> simp
      · have hne : addrBase + i ≠ addrBase + m := by omega
        rw [testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two f _) hne]
        exact ih i (by omega)

/-! ## §1c ★★★★★★ THE VALUE CHAIN — four `define`s, three of them NESTED

⚠⚠ **THE FUEL IS THE HARD PART AND IT IS ARITHMETIC, NOT TASTE.**  `.app` is the only
fuel-consuming arm, and `copyWindow`'s body nests four calls:

    copyWindow(n)  =  xorBitAt( copyWindow(n-1),  copyTgt(…),  bit(f, copySrc(…)) )
       consumes 1        +1         at F'-2        at F'-2      +1 then copySrc +1

so from `F'` at level `n` the RECURSIVE call sits at `F' - 2`, while `copySrc` — the deepest nest —
needs `F' - 3 ≥ 1`.  Level `n` therefore needs `F' = F + 2n + 2`: the `+2` is what makes the FIRST
recursive level reach `copySrc`, and `F + 2n + 1` would fail there and nowhere else.

★ All six arguments of the outer call are plain VARIABLES (`copyWindow(w, f, w, yBase, j,
addrBase)`), so their hypotheses are `∀ fuel` — a lookup ignores fuel.  Only the recursion argument
`n - 1` moves, and it becomes a lookup in the substituted context, exactly as Rail §8a′'s
`hpred` does. -/

theorem ge_copySrc_lookup : geDefs.find? (fun p => p.1 == "copySrc")
    = some ("copySrc",
            { params := ["w","yBase","j","i"],
              body := SExpr.add (SExpr.add (.var "yBase") (SExpr.mul (.var "j") (.var "w")))
                        (.var "i") }) := rfl

theorem ge_copyTgt_lookup : geDefs.find? (fun p => p.1 == "copyTgt")
    = some ("copyTgt",
            { params := ["addrBase","i"],
              body := SExpr.add (.var "addrBase") (.var "i") }) := rfl

theorem ge_xorBitAt_lookup : geDefs.find? (fun p => p.1 == "xorBitAt")
    = some ("xorBitAt",
            { params := ["x","p","v"],
              body := SExpr.add
                        (SExpr.add (SExpr.mod (.var "x") (SExpr.pow (.lit 2) (.var "p")))
                          (SExpr.mul (SExpr.pow (.lit 2) (.var "p"))
                            (SExpr.xor (SExpr.app "bit" [.var "x", .var "p"]) (.var "v"))))
                        (SExpr.mul (SExpr.pow (.lit 2) (SExpr.add (.var "p") (.lit 1)))
                          (SExpr.shr (.var "x") (SExpr.add (.var "p") (.lit 1)))) }) := rfl

theorem ge_bit_lookup : geDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem ge_copyWindow_lookup : geDefs.find? (fun p => p.1 == "copyWindow")
    = some ("copyWindow",
            { params := ["n","f","w","yBase","j","addrBase"],
              body := SExpr.iteCmp CmpOp.eq (.var "n") (.lit 0) (.var "f")
                        (SExpr.app "xorBitAt"
                          [SExpr.app "copyWindow"
                             [SExpr.sub (.var "n") (.lit 1), .var "f", .var "w",
                              .var "yBase", .var "j", .var "addrBase"],
                           SExpr.app "copyTgt" [.var "addrBase", SExpr.sub (.var "n") (.lit 1)],
                           SExpr.app "bit"
                             [.var "f",
                              SExpr.app "copySrc"
                                [.var "w", .var "yBase", .var "j",
                                 SExpr.sub (.var "n") (.lit 1)]]]) }) := rfl

/-- `copySrc(w, yBase, j, i) = yBase + j*w + i`, as a value. -/
theorem ge_copySrc_value (F : Nat) (c : Ctx) (We Ye Je Ie : SExpr) (w yBase j i : Nat)
    (hW : SExpr.evalF geDefs F c We = ((w : ℕ) : ℂ))
    (hY : SExpr.evalF geDefs F c Ye = ((yBase : ℕ) : ℂ))
    (hJ : SExpr.evalF geDefs F c Je = ((j : ℕ) : ℂ))
    (hI : SExpr.evalF geDefs F c Ie = ((i : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F+1) c (SExpr.app "copySrc" [We, Ye, Je, Ie])
      = ((yBase + j * w + i : Nat) : ℂ) := by
  have hu : SExpr.evalF geDefs (F+1) c (SExpr.app "copySrc" [We, Ye, Je, Ie])
      = SExpr.evalF geDefs F
          { c with vars := [("w", SExpr.evalF geDefs F c We),
                            ("yBase", SExpr.evalF geDefs F c Ye),
                            ("j", SExpr.evalF geDefs F c Je),
                            ("i", SExpr.evalF geDefs F c Ie)] ++ c.vars }
          (SExpr.add (SExpr.add (.var "yBase") (SExpr.mul (.var "j") (.var "w"))) (.var "i")) := by
    conv_lhs => rw [SExpr.evalF]
    rw [ge_copySrc_lookup]
    rfl
  rw [hu, hW, hY, hJ, hI]
  exact valN_add _ _ _ _ _ (yBase + j * w) i
    (valN_add _ _ _ _ _ yBase (j * w) (valN_var _ _ _ _ _ rfl)
      (valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)))
    (valN_var _ _ _ _ _ rfl)

/-- `copyTgt(addrBase, i) = addrBase + i`, as a value. -/
theorem ge_copyTgt_value (F : Nat) (c : Ctx) (Ae Ie : SExpr) (addrBase i : Nat)
    (hA : SExpr.evalF geDefs F c Ae = ((addrBase : ℕ) : ℂ))
    (hI : SExpr.evalF geDefs F c Ie = ((i : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F+1) c (SExpr.app "copyTgt" [Ae, Ie])
      = ((addrBase + i : Nat) : ℂ) := by
  have hu : SExpr.evalF geDefs (F+1) c (SExpr.app "copyTgt" [Ae, Ie])
      = SExpr.evalF geDefs F
          { c with vars := [("addrBase", SExpr.evalF geDefs F c Ae),
                            ("i", SExpr.evalF geDefs F c Ie)] ++ c.vars }
          (SExpr.add (.var "addrBase") (.var "i")) := by
    conv_lhs => rw [SExpr.evalF]
    rw [ge_copyTgt_lookup]
    rfl
  rw [hu, hA, hI]
  exact valN_add _ _ _ _ _ addrBase i (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)

/-- ★★★★★ `xorBitAt` AS A VALUE — `xorBitAtN`, operator for operator.
⚠ Fuel `F+2`: the unfold costs one and the `bit(x, p)` inside the body costs the second. -/
theorem ge_xorBitAt_value (F : Nat) (c : Ctx) (Xe Pe Ve : SExpr) (x p v : Nat)
    (hX : SExpr.evalF geDefs (F+1) c Xe = ((x : ℕ) : ℂ))
    (hP : SExpr.evalF geDefs (F+1) c Pe = ((p : ℕ) : ℂ))
    (hV : SExpr.evalF geDefs (F+1) c Ve = ((v : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F+2) c (SExpr.app "xorBitAt" [Xe, Pe, Ve])
      = ((xorBitAtN x p v : Nat) : ℂ) := by
  have hu : SExpr.evalF geDefs (F+2) c (SExpr.app "xorBitAt" [Xe, Pe, Ve])
      = SExpr.evalF geDefs (F+1)
          { c with vars := [("x", SExpr.evalF geDefs (F+1) c Xe),
                            ("p", SExpr.evalF geDefs (F+1) c Pe),
                            ("v", SExpr.evalF geDefs (F+1) c Ve)] ++ c.vars }
          (SExpr.add
            (SExpr.add (SExpr.mod (.var "x") (SExpr.pow (.lit 2) (.var "p")))
              (SExpr.mul (SExpr.pow (.lit 2) (.var "p"))
                (SExpr.xor (SExpr.app "bit" [.var "x", .var "p"]) (.var "v"))))
            (SExpr.mul (SExpr.pow (.lit 2) (SExpr.add (.var "p") (.lit 1)))
              (SExpr.shr (.var "x") (SExpr.add (.var "p") (.lit 1))))) := by
    conv_lhs => rw [SExpr.evalF]
    rw [ge_xorBitAt_lookup]
    rfl
  rw [hu, hX, hP, hV]
  set c' : Ctx := { c with vars := [("x", ((x : ℕ) : ℂ)), ("p", ((p : ℕ) : ℂ)),
                                    ("v", ((v : ℕ) : ℂ))] ++ c.vars } with hc'
  have hx : ∀ fu, SExpr.evalF geDefs fu c' (SExpr.var "x") = ((x : ℕ) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ rfl
  have hp : ∀ fu, SExpr.evalF geDefs fu c' (SExpr.var "p") = ((p : ℕ) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ rfl
  have hv : ∀ fu, SExpr.evalF geDefs fu c' (SExpr.var "v") = ((v : ℕ) : ℂ) :=
    fun _ => valN_var _ _ _ _ _ rfl
  have hbit : SExpr.evalF geDefs (F+1) c' (SExpr.app "bit" [.var "x", .var "p"])
      = ((bitN x p : Nat) : ℂ) := bit_value_gen geDefs ge_bit_lookup F c' _ _ x p (hx _) (hp _)
  -- ⚠ `valN_mod` carries a POSITIVITY side condition, and `valN_shr` concludes at `/ 2^k`
  --   while `xorBitAtN` is written with `>>>` — `Nat.shiftRight_eq_div_pow` is the bridge.
  have hshr : SExpr.evalF geDefs (F+1) c' (SExpr.shr (.var "x") (SExpr.add (.var "p") (.lit 1)))
      = ((x >>> (p+1) : Nat) : ℂ) := by
    rw [valN_shr _ _ _ _ _ x (p+1) (hx _) (valN_add _ _ _ _ _ p 1 (hp _) (valN_lit _ _ _ _)),
        Nat.shiftRight_eq_div_pow]
  show SExpr.evalF geDefs (F+1) c' _ = _
  exact valN_add _ _ _ _ _ (x % 2^p + 2^p * (Nat.xor (bitN x p) v))
      (2^(p+1) * (x >>> (p+1)))
    (valN_add _ _ _ _ _ (x % 2^p) (2^p * (Nat.xor (bitN x p) v))
      (valN_mod _ _ _ _ _ x (2^p) (hx _)
        (valN_pow _ _ _ _ _ 2 p (valN_lit _ _ _ _) (hp _)) (Nat.two_pow_pos p))
      (valN_mul _ _ _ _ _ _ _
        (valN_pow _ _ _ _ _ 2 p (valN_lit _ _ _ _) (hp _))
        (valN_xor _ _ _ _ _ _ _ hbit (hv _))))
    (valN_mul _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 (p+1) (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ p 1 (hp _) (valN_lit _ _ _ _)))
      hshr)

/-- ★★★★★★ **`copyWindow` AS A VALUE** — the recursive chain, and the one that needed the fuel
count above.  ⚠ `F + 2n + 2`: each level costs TWO (the `xorBitAt` wrapper plus the recursive call
inside its first argument), and the `+2` is what lets the FIRST recursive level reach `copySrc`,
which sits three `.app`s down.  At `F + 2n + 1` it fails there and nowhere else. -/
theorem ge_copyWindow_value (f w yBase j addrBase : Nat) :
    ∀ (n F : Nat) (c : Ctx) (Ne Fe We Ye Je Ae : SExpr),
      SExpr.evalF geDefs (F + 2*n + 1) c Ne = ((n : ℕ) : ℂ) →
      (∀ fu, SExpr.evalF geDefs fu c Fe = ((f : ℕ) : ℂ)) →
      (∀ fu, SExpr.evalF geDefs fu c We = ((w : ℕ) : ℂ)) →
      (∀ fu, SExpr.evalF geDefs fu c Ye = ((yBase : ℕ) : ℂ)) →
      (∀ fu, SExpr.evalF geDefs fu c Je = ((j : ℕ) : ℂ)) →
      (∀ fu, SExpr.evalF geDefs fu c Ae = ((addrBase : ℕ) : ℂ)) →
      SExpr.evalF geDefs (F + 2*n + 2) c (SExpr.app "copyWindow" [Ne, Fe, We, Ye, Je, Ae])
        = ((copyWindowN f w yBase j addrBase n : Nat) : ℂ) := by
  intro n
  induction n with
  | zero =>
      intro F c Ne Fe We Ye Je Ae hN hF _ _ _ _
      have hu : SExpr.evalF geDefs (F + 2*0 + 2) c
            (SExpr.app "copyWindow" [Ne, Fe, We, Ye, Je, Ae])
          = SExpr.evalF geDefs (F + 2*0 + 1)
              { c with vars := [("n", SExpr.evalF geDefs (F + 2*0 + 1) c Ne),
                                ("f", SExpr.evalF geDefs (F + 2*0 + 1) c Fe),
                                ("w", SExpr.evalF geDefs (F + 2*0 + 1) c We),
                                ("yBase", SExpr.evalF geDefs (F + 2*0 + 1) c Ye),
                                ("j", SExpr.evalF geDefs (F + 2*0 + 1) c Je),
                                ("addrBase", SExpr.evalF geDefs (F + 2*0 + 1) c Ae)] ++ c.vars }
              (SExpr.iteCmp CmpOp.eq (.var "n") (.lit 0) (.var "f")
                (SExpr.app "xorBitAt"
                  [SExpr.app "copyWindow"
                     [SExpr.sub (.var "n") (.lit 1), .var "f", .var "w",
                      .var "yBase", .var "j", .var "addrBase"],
                   SExpr.app "copyTgt" [.var "addrBase", SExpr.sub (.var "n") (.lit 1)],
                   SExpr.app "bit"
                     [.var "f",
                      SExpr.app "copySrc"
                        [.var "w", .var "yBase", .var "j",
                         SExpr.sub (.var "n") (.lit 1)]]])) := by
        conv_lhs => rw [SExpr.evalF]
        rw [ge_copyWindow_lookup]
        rfl
      rw [hu, hN, hF _]
      refine valN_iteCmp_eq geDefs _ _ _ _ _ _ 0 0 (copyWindowN f w yBase j addrBase 0)
        (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) ?_ ?_
      · intro _; exact valN_var _ _ _ _ _ rfl
      · intro hne; exact absurd rfl hne
  | succ N ih =>
      intro F c Ne Fe We Ye Je Ae hN hF hW hY hJ hA
      have hfu : F + 2*(N+1) + 2 = (F + 2*N + 3) + 1 := by omega
      have hfu' : F + 2*(N+1) + 1 = F + 2*N + 3 := by omega
      rw [hfu'] at hN
      have hu : SExpr.evalF geDefs (F + 2*(N+1) + 2) c
            (SExpr.app "copyWindow" [Ne, Fe, We, Ye, Je, Ae])
          = SExpr.evalF geDefs (F + 2*N + 3)
              { c with vars := [("n", SExpr.evalF geDefs (F + 2*N + 3) c Ne),
                                ("f", SExpr.evalF geDefs (F + 2*N + 3) c Fe),
                                ("w", SExpr.evalF geDefs (F + 2*N + 3) c We),
                                ("yBase", SExpr.evalF geDefs (F + 2*N + 3) c Ye),
                                ("j", SExpr.evalF geDefs (F + 2*N + 3) c Je),
                                ("addrBase", SExpr.evalF geDefs (F + 2*N + 3) c Ae)] ++ c.vars }
              (SExpr.iteCmp CmpOp.eq (.var "n") (.lit 0) (.var "f")
                (SExpr.app "xorBitAt"
                  [SExpr.app "copyWindow"
                     [SExpr.sub (.var "n") (.lit 1), .var "f", .var "w",
                      .var "yBase", .var "j", .var "addrBase"],
                   SExpr.app "copyTgt" [.var "addrBase", SExpr.sub (.var "n") (.lit 1)],
                   SExpr.app "bit"
                     [.var "f",
                      SExpr.app "copySrc"
                        [.var "w", .var "yBase", .var "j",
                         SExpr.sub (.var "n") (.lit 1)]]])) := by
        rw [hfu]
        conv_lhs => rw [SExpr.evalF]
        rw [ge_copyWindow_lookup]
        rfl
      rw [hu, hN, hF _, hW _, hY _, hJ _, hA _]
      set c' : Ctx := { c with vars := [("n", (((N+1 : Nat)) : ℂ)), ("f", ((f : ℕ) : ℂ)),
                                        ("w", ((w : ℕ) : ℂ)), ("yBase", ((yBase : ℕ) : ℂ)),
                                        ("j", ((j : ℕ) : ℂ)),
                                        ("addrBase", ((addrBase : ℕ) : ℂ))] ++ c.vars } with hc'
  -- every parameter is now a LOOKUP in `c'`, so its value is available at ANY fuel
      have vn : ∀ fu, SExpr.evalF geDefs fu c' (SExpr.var "n") = (((N+1 : Nat)) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ rfl
      have vf : ∀ fu, SExpr.evalF geDefs fu c' (SExpr.var "f") = ((f : ℕ) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ rfl
      have vw : ∀ fu, SExpr.evalF geDefs fu c' (SExpr.var "w") = ((w : ℕ) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ rfl
      have vy : ∀ fu, SExpr.evalF geDefs fu c' (SExpr.var "yBase") = ((yBase : ℕ) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ rfl
      have vj : ∀ fu, SExpr.evalF geDefs fu c' (SExpr.var "j") = ((j : ℕ) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ rfl
      have va : ∀ fu, SExpr.evalF geDefs fu c' (SExpr.var "addrBase") = ((addrBase : ℕ) : ℂ) :=
        fun _ => valN_var _ _ _ _ _ rfl
      have vpred : ∀ fu, SExpr.evalF geDefs fu c' (SExpr.sub (.var "n") (.lit 1))
          = ((N : ℕ) : ℂ) := by
        intro fu
        have h := valN_sub geDefs fu c' (.var "n") (.lit 1) (N+1) 1 (vn fu)
          (valN_lit _ _ _ _) (by omega)
        simpa using h
      refine valN_iteCmp_eq geDefs (F + 2*N + 3) c' _ _ _ _ (N+1) 0
        (copyWindowN f w yBase j addrBase (N+1)) (vn _) (valN_lit _ _ _ _) ?_ ?_
      · intro hc0; exact absurd hc0 (by omega)
      · intro _
        -- the three arguments, each at `F + 2N + 2`, then the wrapper at `F + 2N + 3`
        have hA1 : SExpr.evalF geDefs (F + 2*N + 2) c'
            (SExpr.app "copyWindow"
              [SExpr.sub (.var "n") (.lit 1), .var "f", .var "w",
               .var "yBase", .var "j", .var "addrBase"])
            = ((copyWindowN f w yBase j addrBase N : Nat) : ℂ) :=
          ih F c' _ _ _ _ _ _ (vpred _) vf vw vy vj va
        have hA2 : SExpr.evalF geDefs (F + 2*N + 2) c'
            (SExpr.app "copyTgt" [.var "addrBase", SExpr.sub (.var "n") (.lit 1)])
            = ((addrBase + N : Nat) : ℂ) :=
          ge_copyTgt_value (F + 2*N + 1) c' _ _ addrBase N (va _) (vpred _)
        have hA3 : SExpr.evalF geDefs (F + 2*N + 2) c'
            (SExpr.app "bit"
              [.var "f",
               SExpr.app "copySrc" [.var "w", .var "yBase", .var "j",
                                    SExpr.sub (.var "n") (.lit 1)]])
            = ((bitN f (yBase + j * w + N) : Nat) : ℂ) :=
          bit_value_gen geDefs ge_bit_lookup (F + 2*N + 1) c' _ _ f (yBase + j * w + N) (vf _)
            (ge_copySrc_value (F + 2*N) c' _ _ _ _ w yBase j N (vw _) (vy _) (vj _) (vpred _))
        show SExpr.evalF geDefs (F + 2*N + 3) c' _ = _
        rw [show F + 2*N + 3 = (F + 2*N + 1) + 2 from by omega]
        exact ge_xorBitAt_value (F + 2*N + 1) c' _ _ _ _ _ _ hA1 hA2 hA3

/-! ## §1d `copyWindowTo` — THE ROW, THROUGH §9d's DRIVER

    gadget copyWindowTo[q: max(yBase + j*w + w, addrBase + w)](w, yBase, j, addrBase):
      for 0 ≤ i < w:
        CX(yBase + j*w + i, addrBase + i)

    spec copyWindowTo:
      ∀ f < 2^dim .
        requires  0 < w
                  ∧ (∀ i < w . ∀ i2 < w . copySrc(w, yBase, j, i) ≠ copyTgt(addrBase, i2))
                  ∧ copySrc(w, yBase, j, w) ≤ dim ∧ copyTgt(addrBase, w) ≤ dim
        assumes   {{ |f⟩_q[0, dim) }}
        ensures   {{ |copyWindow(w, f, w, yBase, j, addrBase)⟩_q[0, dim) }}

★★ **THE ONLY REMAINING ROW §9d REACHES.**  Its band is `q[0, dim)` — CONTIGUOUS AT BASE ZERO,
which is exactly `specTriple_of_range_row`'s scope and exactly what every QCLA row is not.  So the
binder and band plumbing is free here and the whole cost was the four-`define` value chain above. -/

qparmspec_def geCopyWindowReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "copyWindowTo"

theorem copyWindowTo_lower (dim w yBase j addrBase F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets [] (F+3) env
        (Circ.call "copyWindowTo" [GExpr.lit w, GExpr.lit yBase, GExpr.lit j, GExpr.lit addrBase]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range w).foldl
                (fun acc i => Com.useq acc
                  (Com.embedU (BaseUCom.CNOT (yBase + j*w + i) (addrBase + i)))) Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun i => Circ.CX (GExpr.lit (yBase + j*w + (0 + i)))
            (GExpr.lit (addrBase + (0 + i)))) (w - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ w
  intro i
  show some (Com.embedU (BaseUCom.CNOT (0 + (yBase + j*w + (0 + i)))
    (0 + (addrBase + (0 + i))))) = _
  simp only [Nat.zero_add]

/-- ★★★★★★ **THE LOOP'S FOLD IS `copyWindowN`.**

⚠⚠ THIS IS WHERE THE DISJOINTNESS `requires` IS SPENT, and it is spent on ONE step: the circuit
reads the LIVE state for its source, while `copyWindow` reads the ORIGINAL `f`.  Those agree only
because no earlier trip wrote the source wire — which is exactly
`∀ i < w . ∀ i2 < w . copySrc(…, i) ≠ copyTgt(…, i2)`.  Drop it and the row is FALSE, not merely
unprovable. -/
theorem copyWindow_fold_eq (dim w yBase j addrBase jf : Nat)
    (hdisj : ∀ i, i < w → ∀ i2, i2 < w → yBase + j*w + i ≠ addrBase + i2)
    (hsrc : yBase + j*w + w ≤ dim) (htgt : addrBase + w ≤ dim) :
    ∀ m, m ≤ w →
      (List.range m).foldl
          (fun g i => update g (addrBase + i) (xor (g (addrBase + i)) (g (yBase + j*w + i))))
          (writeBits (List.range dim) jf (fun _ => false))
        = writeBits (List.range dim) (copyWindowN jf w yBase j addrBase m) (fun _ => false) := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ M ih =>
      intro hM
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hTlt : addrBase + M < dim := by omega
      have hSlt : yBase + j*w + M < dim := by omega
      -- the TARGET, read out of the accumulated band write
      rw [writeBits_range _ _ _ (addrBase + M), if_pos hTlt]
      -- the SOURCE — still `f`'s bit, because no earlier trip wrote it
      rw [writeBits_range _ _ _ (yBase + j*w + M), if_pos hSlt,
          testBit_copyWindowN_off jf w yBase j addrBase M (yBase + j*w + M)
            (fun i hi => hdisj M (by omega) i (by omega))]
      -- one cell of the band, via Rail §9c
      rw [show xor (Nat.testBit (copyWindowN jf w yBase j addrBase M) (addrBase + M))
                   (Nat.testBit jf (yBase + j*w + M))
             = Nat.testBit (copyWindowN jf w yBase j addrBase (M+1)) (addrBase + M) from by
            show _ = Nat.testBit (xorBitAtN (copyWindowN jf w yBase j addrBase M) (addrBase + M)
                       (bitN jf (yBase + j*w + M))) (addrBase + M)
            rw [testBit_xorBitAtN_at _ _ _ (bitN_lt_two jf _)]
            unfold bitN
            cases Nat.testBit jf (yBase + j*w + M) <;> simp]
      refine update_writeBits_range dim (addrBase + M) _ _ hTlt ?_
      intro k hk
      show Nat.testBit (xorBitAtN (copyWindowN jf w yBase j addrBase M) (addrBase + M) _) k = _
      exact testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two jf _) hk

/-- ★★★★★★ **`copyWindowTo` MEETS ITS PARSED `assumes`/`ensures`.**

⚠ FUEL `F + 2*w + 2` on the SPEC side — the `ensures` calls `copyWindow` at trip count `w`, and
§1c's chain costs two levels per trip.  The CIRCUIT side is `F+3` and independent of `w`: the loop
does not unroll. -/
theorem copyWindowTo_correct (F dim w yBase j addrBase : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = ((w : ℕ) : ℂ)) (hy : c.lookupVar "yBase" = ((yBase : ℕ) : ℂ))
    (hj : c.lookupVar "j" = ((j : ℕ) : ℂ))
    (ha : c.lookupVar "addrBase" = ((addrBase : ℕ) : ℂ))
    (hd : c.lookupVar "dim" = ((dim : ℕ) : ℂ))
    (hdisj : ∀ i, i < w → ∀ i2, i2 < w → yBase + j*w + i ≠ addrBase + i2)
    (hsrc : yBase + j*w + w ≤ dim) (htgt : addrBase + w ≤ dim) :
    specTriple geCopyWindowReq geDefs (F + 2*w + 2) c dim
      ((List.range w).foldl
        (fun acc i => Com.useq acc
          (Com.embedU (BaseUCom.CNOT (yBase + j*w + i) (addrBase + i)))) Com.cskip) := by
  -- ★ the gadget's parameters survive the ONE binder `f`, which is none of them
  have lw : ∀ (jf : Nat), (c.withVar "f" ((jf : ℕ) : ℂ)).lookupVar "w" = ((w : ℕ) : ℂ) :=
    fun _ => by simpa [Ctx.withVar, Ctx.lookupVar] using hw
  have ly : ∀ (jf : Nat), (c.withVar "f" ((jf : ℕ) : ℂ)).lookupVar "yBase" = ((yBase : ℕ) : ℂ) :=
    fun _ => by simpa [Ctx.withVar, Ctx.lookupVar] using hy
  have lj : ∀ (jf : Nat), (c.withVar "f" ((jf : ℕ) : ℂ)).lookupVar "j" = ((j : ℕ) : ℂ) :=
    fun _ => by simpa [Ctx.withVar, Ctx.lookupVar] using hj
  have la : ∀ (jf : Nat),
      (c.withVar "f" ((jf : ℕ) : ℂ)).lookupVar "addrBase" = ((addrBase : ℕ) : ℂ) :=
    fun _ => by simpa [Ctx.withVar, Ctx.lookupVar] using ha
  have ld : ∀ (jf : Nat), (c.withVar "f" ((jf : ℕ) : ℂ)).lookupVar "dim" = ((dim : ℕ) : ℂ) :=
    fun _ => by simpa [Ctx.withVar, Ctx.lookupVar] using hd
  have lf : ∀ (jf : Nat), (c.withVar "f" ((jf : ℕ) : ℂ)).lookupVar "f" = ((jf : ℕ) : ℂ) :=
    fun _ => by simp [Ctx.withVar, Ctx.lookupVar]
  refine specTriple_of_range_row geCopyWindowReq geDefs (F + 2*w + 2) c dim _
    "f" _ _ _ dim (fun jf => copyWindowN jf w yBase j addrBase w) rfl rfl rfl
    (fun jf => valN_var _ _ _ _ _ (ld jf))
    (fun jf => ge_copyWindow_value jf w yBase j addrBase w F _ _ _ _ _ _ _
      (valN_var _ _ _ _ _ (lw jf))
      (fun _ => valN_var _ _ _ _ _ (lf jf)) (fun _ => valN_var _ _ _ _ _ (lw jf))
      (fun _ => valN_var _ _ _ _ _ (ly jf)) (fun _ => valN_var _ _ _ _ _ (lj jf))
      (fun _ => valN_var _ _ _ _ _ (la jf)))
    (le_refl dim) ?_
  intro jf
  rw [c_eval_loop_basis _
    (fun i g => update g (addrBase + i) (xor (g (addrBase + i)) (g (yBase + j*w + i))))
    (List.range w)
    (fun i hi g => by
      have hi' := List.mem_range.mp hi
      exact c_eval_cx_basis dim (yBase + j*w + i) (addrBase + i) (by omega) (by omega)
        (hdisj i hi' i hi') g) _]
  rw [copyWindow_fold_eq dim w yBase j addrBase jf hdisj hsrc htgt w (le_refl w)]

theorem copyWindowTo_spec_is_about_the_parsed_call (F dim w yBase j addrBase : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = ((w : ℕ) : ℂ)) (hy : c.lookupVar "yBase" = ((yBase : ℕ) : ℂ))
    (hj : c.lookupVar "j" = ((j : ℕ) : ℂ))
    (ha : c.lookupVar "addrBase" = ((addrBase : ℕ) : ℂ))
    (hd : c.lookupVar "dim" = ((dim : ℕ) : ℂ))
    (hdisj : ∀ i, i < w → ∀ i2, i2 < w → yBase + j*w + i ≠ addrBase + i2)
    (hsrc : yBase + j*w + w ≤ dim) (htgt : addrBase + w ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets [] (G+3) env
          (Circ.call "copyWindowTo" [GExpr.lit w, GExpr.lit yBase, GExpr.lit j,
            GExpr.lit addrBase] MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple geCopyWindowReq geDefs (F + 2*w + 2) c dim C :=
  ⟨_, copyWindowTo_lower dim w yBase j addrBase G env venv,
     copyWindowTo_correct F dim w yBase j addrBase c hw hy hj ha hd hdisj hsrc htgt⟩

/-- ⚠⚠ ANTI-VACUITY.  The `∀/∀` disjointness is the hypothesis that can go quietly unsatisfiable;
discharged at `w = 3, yBase = 10, j = 2, addrBase = 1` — sources `16,17,18`, targets `1,2,3`,
genuinely disjoint and genuinely both inside `dim = 20`. -/
theorem copyWindowTo_is_satisfiable :
    ∃ C : BaseCom 20,
      (elabAt geGadgets [] 3 [] (Circ.call "copyWindowTo"
          [GExpr.lit 3, GExpr.lit 10, GExpr.lit 2, GExpr.lit 1] MapExpr.idM)).toBaseCom
          [] 20 [] 0 = some C
      ∧ specTriple geCopyWindowReq geDefs (0 + 2*3 + 2)
          (ctxOf geCopyWindowReq 20 [("w",3),("yBase",10),("j",2),("addrBase",1)]) 20 C :=
  copyWindowTo_spec_is_about_the_parsed_call 0 20 3 10 2 1 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by intro i hi i2 hi2; omega) (by omega) (by omega) 0 [] []

/-! ## §2 `holdCtrl` — ONE `X`, NO BINDER

The whole block, as parsed:

    gadget holdCtrl[q: ctrl + 1](ctrl):
      X(ctrl)

    spec holdCtrl:
      requires  ctrl < dim
      assumes   {{ |0⟩_q[ctrl] }}
      ensures   {{ |1⟩_q[ctrl] }}

★ It is the smallest genuine triple in the three papers: no binder, one wire, one gate.  It is
here FIRST because everything above it in the difficulty order reuses this exact skeleton —
`_lower` by `rfl` at a stated fuel, then §4's driver fed one basis action. -/

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**, so a block with only an
`assumes` is an obligation nobody can discharge.  This says the block below is a real target. -/
theorem geHoldCtrlReq_is_a_full_triple :
    (geHoldCtrlReq.assumes.isSome && geHoldCtrlReq.ensures.isSome) = true := rfl

theorem geHoldCtrlReq_names_its_unit : geHoldCtrlReq.unit = "holdCtrl" := rfl

/-- ★★ …and the two assertions are the ones this file's proof is about, PINNED against the parse.
⚠ Not decoration: §4's driver takes `hA`/`hE` as `rfl`, and a `.prog` edit that changed `|0⟩` to
`|+⟩` would silently move the driver onto a writer whose `isBasisWriter` is FALSE.  This line
breaks first. -/
theorem geHoldCtrlReq_assertions :
    geHoldCtrlReq.assumes
        = some { ket := .w (.ketConst false (.one .q (.var "ctrl"))) }
      ∧ geHoldCtrlReq.ensures
        = some { ket := .w (.ketConst true (.one .q (.var "ctrl"))) }
      ∧ geHoldCtrlReq.binders = [] :=
  ⟨rfl, rfl, rfl⟩

/-! ### §2a THE CIRCUIT — the parsed CALL, lowered

⚠⚠ THE FUEL IS PART OF THE STATEMENT, AND `F+1` IS NOT ENOUGH — measured, not guessed.  A `.call`
consumes one level and the LEAF consumes another (`Elab.elab_X` fires at `f+1`), so a one-gate
gadget lowers at `F+2`.  At `F+1` the body sits UN-ELABORATED at symbolic fuel and the `rfl` fails
with a metavariable mismatch that points at the call, not at the gate.  `CorpusArithCuccaro`'s
`ccMajCell_lower` is the same arithmetic at `F+4` (call + two `seq` + leaf). -/

theorem holdCtrl_lower (dim cw F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets [] (F+2) env
        (Circ.call "holdCtrl" [GExpr.lit cw] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.X cw)) := by
  have h : (elabAt geGadgets [] (F+2) env
      (Circ.call "holdCtrl" [GExpr.lit cw] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.X (0 + cw))) := rfl
  rw [h, Nat.zero_add]

/-! ### §2b THE ROW — §4's driver, fed one basis action

★ The action is `update _ cw true`: the `assumes` writes `false` on wire `cw`, `X` flips it, and
the `ensures` reads `true` there.  That is the ENTIRE content of the row; the driver discharges
the matrix algebra and the projector support. -/

/-- ★★★★ **`holdCtrl` MEETS ITS PARSED `assumes`/`ensures`.**

⚠ `hlook` is what ties the block's variable name to the wire the circuit touches.  Without it the
row would be about `SExpr.var "ctrl"` evaluated in an arbitrary context — and an unbound name
evaluates to `0`, i.e. the row would silently be about wire 0 (`specFreeName` vacuity). -/
theorem holdCtrl_correct (F dim cw : Nat) (c : Ctx)
    (hlook : c.lookupVar "ctrl" = ((cw : ℕ) : ℂ)) (hdim : cw < dim) :
    specTriple geHoldCtrlReq geDefs F c dim (Com.embedU (BaseUCom.X cw)) := by
  have hw : Band.wires geDefs F c (Band.one Space.q (SExpr.var "ctrl")) = [cw] :=
    wires_one_q geDefs F c (SExpr.var "ctrl") cw (valN_var _ _ _ _ _ hlook)
  -- the assignment the `assumes` writer names, and what it reads on `cw`.
  set g : BasisFn := basisOf geDefs F c (.ketConst false (.one .q (.var "ctrl"))) (fun _ => false)
    with hg
  have hgcw : g cw = false := by
    simp [hg, basisOf, hw, setAt]
  refine specTriple_of_basis_relabel geHoldCtrlReq geDefs F c dim _ _ _
    (fun _ => update g cw true) rfl rfl rfl rfl ?_
  show (∀ p ∈ writerCells geDefs F c (.ketConst true (.one .q (.var "ctrl"))),
          p.1 < dim ∧ (update g cw true) p.1 = p.2)
       ∧ c_eval (Com.embedU (BaseUCom.X cw)) (pureOf dim g) = pureOf dim (update g cw true)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hw, List.zipIdx, List.map_cons, List.map_nil,
               List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨hdim, by simp [update]⟩
  · have := c_eval_x_basis dim cw hdim g
    rw [hgcw] at this
    simpa [pureOf] using this

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `holdCtrl_correct` takes two hypotheses; a row whose
hypotheses were unsatisfiable would be green and empty (`unsatisfiable-hypothesis-passes-every-gate`).
This discharges both at the LIBRARY context — `ctxOf` of the block's own parse — so the witness is
not a hand-built `Ctx` chosen to make the lookup work. -/
theorem holdCtrl_meets_its_spec (F dim cw : Nat) (hdim : cw < dim) :
    specTriple geHoldCtrlReq geDefs F (ctxOf geHoldCtrlReq dim [("ctrl", cw)]) dim
      (Com.embedU (BaseUCom.X cw)) :=
  holdCtrl_correct F dim cw _ (by simp [ctxOf, natEnv, Ctx.lookupVar]) hdim

/-- ★ …and the CIRCUIT half at the same instance: the object the row is about IS what the parsed
call lowers to.  ⚠ Stated separately on purpose — `holdCtrl_correct` alone would be a claim about
a `BaseCom` that nothing connects to `60_GE2021.prog`. -/
theorem holdCtrl_spec_is_about_the_parsed_call (F dim cw : Nat) (hdim : cw < dim)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets [] (F+2) env
          (Circ.call "holdCtrl" [GExpr.lit cw] MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple geHoldCtrlReq geDefs F (ctxOf geHoldCtrlReq dim [("ctrl", cw)]) dim C :=
  ⟨_, holdCtrl_lower dim cw F env venv, holdCtrl_meets_its_spec F dim cw hdim⟩

/-- ⚠ …and the hypothesis IS inhabited, at a concrete width. -/
theorem holdCtrl_is_satisfiable :
    ∃ C : BaseCom 4,
      (elabAt geGadgets [] 2 [] (Circ.call "holdCtrl" [GExpr.lit 3] MapExpr.idM)).toBaseCom
          [] 4 [] 0 = some C
      ∧ specTriple geHoldCtrlReq geDefs 0 (ctxOf geHoldCtrlReq 4 [("ctrl", 3)]) 4 C :=
  holdCtrl_spec_is_about_the_parsed_call 0 4 3 (by omega) [] []

/-! ## §3 ★★★★★★ `hadamards` — THE FIRST **Σ** ROW IN THIS LANE, AND IT IS AN INSTANTIATION

★★ `60_GE2021.prog`'s `hadamards` body is **the same TERM** `50_Shor.prog`'s `nparH` and
`01_primer.prog`'s are — `Ex1.hLayer "base" "n" "i"` — checked by `rfl` below, not asserted.  So
Rail §14d's `specTriple_of_hband` applies verbatim and this lane writes NO linear algebra: the
`2ⁿ`-term sum, its normalisation, and `H^⊗n|0…0⟩` are all inside the driver.

⚠ THE BINDER NAME IS THE ONLY DIFFERENCE.  This file's `ensures` binds `e`; Shor's binds `v`, the
primer's `x`.  §14d is parametric in that name precisely so a third and fourth instantiation cost
one argument rather than a third and fourth copy of the proof — the
`composed-columns-were-about-hand-built-circuits` mistake, avoided.

⚠⚠ AND THIS IS A ROW OF A DIFFERENT KIND.  Every other row in this file is a BASIS row, closed by
§12c's transplant over `Gate.applyNat`.  `hadamards` has no basis `ensures` at all — its
`Assertion.asWriter` is `none` — so it lands in `specTriple`'s state-EQUALITY arm.  The two arms
share no machinery; that is why this is filed as its own section. -/

theorem geHad_binders : geHadReq.binders = [] := rfl

theorem geHad_assumes : geHadReq.assumes
    = some { ket := .w (.ketConst false
        (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n")))) } := rfl

theorem geHad_ensures : geHadReq.ensures
    = some { ket := (Ket.sum "e" ((SExpr.lit 2).pow (SExpr.var "n"))
        (.smul ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          (.w (.ketE (.var "e")
            (.range .q (.var "base") ((SExpr.var "base").add (SExpr.var "n"))))))) } := rfl

/-- ★★★ **THE BODY IS `Ex1.hLayer`.**  This `rfl` is what licenses reusing `hLayer_lowers`; if
`60_GE2021.prog`'s text ever drifts from the shared H-layer shape, this line breaks first. -/
theorem geHad_body :
    (geGadgets.find? (fun d => d.name == "hadamards")).map GadgetDef.body
      = some (FormalRV.QParam.Ex1.hLayer "base" "n" "i") := rfl

/-- the PARSE lowers to `Ex1.hBandCom` — quoted from `hLayer_lowers`, not re-derived. -/
theorem geHad_lower (dim base n f : Nat) :
    Circ.toBaseCom [] dim
        (FormalRV.QParam.elabAt geGadgets [] (f + 2) [("base", base), ("n", n)]
          (FormalRV.QParam.Ex1.hLayer "base" "n" "i"))
        [("base", base), ("n", n)] 0
      = some (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  FormalRV.QParam.Ex1.hLayer_lowers geGadgets [] f dim [("base", base), ("n", n)]
    "base" "n" "i" (by decide) base n rfl rfl

/-- ★★★★★★ **`60_GE2021.prog`'s `hadamards` MEETS ITS SPEC.** -/
theorem geHad_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim base n : Nat)
    (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    specTriple geHadReq de F c dim (FormalRV.QParam.Ex1.hBandCom dim base n) :=
  specTriple_of_hband geHadReq de F c dim "e" (.var "base") (.var "n") base n
    geHad_binders geHad_assumes geHad_ensures hfit hB hH hbnd hS

/-- ★★★★★★ **THE TWO HALVES MEET** — the `Com` the row is about IS what the `.prog` elaborates to. -/
theorem geHad_spec_is_about_the_parsed_body (de : DefEnv) (F : Nat) (c : Ctx)
    (dim base n f : Nat) (hfit : base + n ≤ dim)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "base") = (base : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z)
            ((SExpr.var "base").add (SExpr.var "n")) = ((base + n : Nat) : ℂ))
    (hbnd : toN (SExpr.evalF de F c ((SExpr.lit 2).pow (SExpr.var "n"))) = 2 ^ n)
    (hS : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z)
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
              = ((1 : ℂ) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ))) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom [] dim
          (FormalRV.QParam.elabAt geGadgets [] (f + 2) [("base", base), ("n", n)]
            (FormalRV.QParam.Ex1.hLayer "base" "n" "i"))
          [("base", base), ("n", n)] 0 = some C
      ∧ specTriple geHadReq de F c dim C :=
  ⟨_, geHad_lower dim base n f, geHad_correct de F c dim base n hfit hB hH hbnd hS⟩

/-- ⚠⚠ ANTI-VACUITY at `base = 0`, `n = 1`, `dim = 1`. -/
theorem geHad_is_satisfiable (de : DefEnv) (F : Nat) :
    specTriple geHadReq de F
      { vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } 1
      (FormalRV.QParam.Ex1.hBandCom 1 0 1) := by
  refine geHad_correct de F _ 1 0 1 (by omega) ?_ ?_ ?_ ?_
  · intro z
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]
  · intro z
    refine valN_add _ _ _ _ _ 0 1 ?_ ?_ <;>
      (refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar])
  · refine valN_toN ?_
    refine valN_pow _ _ _ _ _ 2 1 (valN_lit _ _ _ _) ?_
    refine valN_var _ _ _ _ _ ?_; simp [Ctx.lookupVar]
  · intro z
    set cc : Ctx :=
      ({ vars := [("base", ((0 : Nat) : ℂ)), ("n", ((1 : Nat) : ℂ))] } : Ctx).withVar "e" z with hcc
    have hp : SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")) = ((2 ^ 1 : Nat) : ℂ) := by
      refine valN_pow _ _ _ _ _ 2 1 (valN_lit _ _ _ _) ?_
      refine valN_var _ _ _ _ _ ?_; rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
    rw [show SExpr.evalF de F cc ((SExpr.lit 1).div ((SExpr.lit 2).pow (SExpr.var "n")).sqrt)
          = SExpr.evalF de F cc (SExpr.lit 1)
            / SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
        from by conv_lhs => rw [SExpr.evalF]]
    rw [valN_lit,
        show SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n")).sqrt
            = ((Real.sqrt (SExpr.evalF de F cc ((SExpr.lit 2).pow (SExpr.var "n"))).re : ℝ) : ℂ)
          from by conv_lhs => rw [SExpr.evalF],
        hp]
    norm_num

/-! ## §4 ★★★★★★ `readout` — A MEASUREMENT THAT CHANGES NOTHING

The gadget is `for 0 ≤ i < regWidth: measure B+i ↦ c[cb+i]` with **no fixup at all**, and its
`ensures` is its `assumes`: `|u⟩` on the same band.  That is TRUE and it is not a triviality —
a Z-measurement of a Z-eigenstate has a determinate outcome and does not disturb it — but until
2026-08-26 nothing in the tree could STATE it:

  * the basis rail (`specTriple_of_basis_relabel`, §12c's transplant) needs `Gate.applyNat` and
    cannot see a `measure`;
  * the stabilisation rail went through `satisfiesWriter_ketConst_of_support`, which fixes ONE bit
    for the whole band — right for `|0⟩_band`, useless for `|u⟩_band` at a SYMBOLIC `u`;
  * the release calculus (`PZ`/`KZ`/`EZ`) is about ZERO-ness, and `pz_meas` demands `q ≠ m` — but
    here the tracked wire is one the loop MEASURES, at every trip.

★ THREE PIECES CLOSED IT, all of them general and none of them about this lane:
  `GroverAncilla.BitAt`/`PB`/`KB` (the transport at a GENERAL bit, with `ZeroAt = BitAt … false`
  pinned by `rfl`), `GroverAncilla.bitAt_meas_self` (measuring the tracked wire keeps its bit),
  and Rail §12g `specTriple_of_ketE_stabilises` (the value-band driver).

⚠⚠⚠ THIS BLOCK'S `requires` WAS FALSE AS WRITTEN and was repaired the same day — it never
constrained `cb`, so `cb = B` was admitted and the cell became `Com.meas w (X w) cskip`,
measure-and-RESET.  `hsep` below IS the repaired conjunct.  See the ⚠ note above `spec readout`
in `60_GE2021.prog`.
⚠⚠ SCOPE: this block also carries `outcomes Pr[c[cb,cb+regWidth) = u] = 1`, which `specTriple`
does not see.  The row below is the STATE half only. -/

/-- the spec's base expression `pBase + (numMults%2)*(wBase − pBase)`, named once. -/
def roLO : SExpr :=
  (SExpr.var "pBase").add
    ((SExpr.mod (.var "numMults") (.lit 2)).mul ((SExpr.var "wBase").sub (.var "pBase")))

def roNE : SExpr := SExpr.app "regWidth" [.var "bits", .var "gSep", .var "pieceLen"]

def roBand : Band := .range .q roLO (roLO.add roNE)

theorem ro_binders : geReadoutReq.binders = [("u", some ((SExpr.lit 2).pow roNE))] := rfl

theorem ro_assumes : geReadoutReq.assumes
    = some { ket := .w (.ketE (.var "u") roBand) } := rfl

/-- ★★ `assumes` AND `ensures` ARE THE SAME TERM — one `rfl`, and it is the whole content of the
block: the measurement is claimed to change nothing. -/
theorem ro_ensures_eq_assumes : geReadoutReq.ensures = geReadoutReq.assumes := rfl

theorem ro_ensures : geReadoutReq.ensures
    = some { ket := .w (.ketE (.var "u") roBand) } := rfl

/-! ### §4a THE PARSE PINS — the gadget body -/

def roBEg : GExpr :=
  (GExpr.var "pBase").add
    ((GExpr.mod (.var "numMults") (.lit 2)).mul ((GExpr.var "wBase").sub (.var "pBase")))

def roNEg : GExpr :=
  ((((GExpr.var "bits").add (.var "gSep")).sub (.lit 1)).div (.var "gSep")).mul
    (((GExpr.lit 2).mul (.var "pieceLen")).add (.lit 1))

/-- the parsed body, verbatim. -/
def roLoop : Circ :=
  Circ.forRange "i" (.lit 0) roNEg
    (Circ.measure (roBEg.add (.var "i")) ((GExpr.var "cb").add (.var "i")))

theorem ro_is_the_parse :
    (GadgetEnv.find geGadgets "readout").map (·.body) = some roLoop := rfl

theorem ro_params :
    (GadgetEnv.find geGadgets "readout").map (·.params)
      = some ["bits", "gSep", "pieceLen", "pBase", "wBase", "numMults", "cb"] := rfl

/-! ### §4b THE ROW -/

/-- ★★★★★★ **`60_GE2021`'s `readout` MEETS ITS SPEC** — the band comes back holding `u`, at every
`u` the `assumes` can carry. -/
theorem readout_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim N B cb g : Nat) (env : VarEnv)
    (hB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) roLO = (B : ℂ))
    (hH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "u" z) (roLO.add roNE) = ((B + N : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "u" (j : ℂ)) (SExpr.var "u")) = j)
    -- ★ the ELABORATION environment agrees with the same three numbers
    (hBg : roBEg.eval env [] = B)
    (hNg : roNEg.eval env [] = N)
    (hcbg : ∀ x : Nat, (GExpr.var "cb").eval (("i", x) :: env) [] = cb)
    -- ★ THE `requires` CONJUNCTS.  `hwd` is the band fitting; `hsep` is the record/data
    --   separation added when this block was repaired — without it the row is FALSE.
    (hwd : ∀ k : Nat, k < N → B + k < dim)
    (hsep : ∀ a b : Nat, a < N → b < N → B + a ≠ cb + b)
    (C : BaseCom dim)
    (hC : (elabAt geGadgets [] (g + 2) env roLoop).toBaseCom [] dim env 0 = some C) :
    specTriple geReadoutReq de F c dim C := by
  refine specTriple_of_ketE_stabilises geReadoutReq de F c dim C
    (.ketE (.var "u") roBand) (.var "u") roBand ro_assumes ro_ensures ?_
  rw [ro_binders]
  intro j _hj
  set cx : Ctx := c.withVar "u" ((j : Nat) : ℂ) with hcx
  have hwires : Band.wires de F cx roBand = strideWires B 1 N := by
    rw [roBand, wires_range_q de F cx _ _ B (B + N) (hB _) (hH _)]
    congr 1
    omega
  have hXc : toN (SExpr.evalF de F cx (SExpr.var "u")) = j := by rw [hcx]; exact hX j
  have hvec : Ket.toVec de F cx dim (.w (.ketE (.var "u") roBand))
      = f_to_vec dim (writeBits (strideWires B 1 N) j (fun _ => false)) := by
    rw [toVec_of_isBasis _ _ _ _ _ rfl]
    congr 1
    simp only [basisOf, hwires, hXc]
  -- ★ THE LOOP FACT, once: the circuit preserves EVERY wire's bit, tracked wire included.
  have hKB : ∀ (q : Nat) (b : Bool), (∀ x : Nat, x < N → q ≠ cb + x) →
      ∀ rho : DensityMat dim, BitAt dim q b rho → BitAt dim q b (c_eval C rho) := by
    intro q b hq rho hrho
    refine kb_measureBandAt (genv := geGadgets) (dim := dim) [] env env g 0
      "i" roNEg (roBEg.add (.var "i")) ((GExpr.var "cb").add (.var "i")) q b ?_ C hC rho hrho
    intro x hx
    have he : GExpr.eval (("i", x) :: env) [] ((GExpr.var "cb").add (GExpr.var "i")) = cb + x := by
      show GExpr.eval (("i", x) :: env) [] (GExpr.var "cb")
             + GExpr.eval (("i", x) :: env) [] (GExpr.var "i") = cb + x
      rw [hcbg x]
      -- the loop variable's own lookup: the cons head matches, so this is a `List.find?` step.
      simp [GExpr.eval]
    rw [he]
    exact hq x (by rwa [hNg] at hx)
  -- ⚠ `intro` FIRST, not `rw`: `underBinders … [] cx k` IS `k cx` definitionally but NOT
  --   syntactically, and `intro` works up to whnf where `rw` matches syntactically (Rail §12c's
  --   trap, third time in this lane).
  intro p hp
  rw [hwires] at hp
  obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem B 1 N p hp
  rw [hvec, hXc]
  have hbit : writeBits (strideWires B 1 N) j (fun _ => false) p.1 = Nat.testBit j p.2 := by
    rw [hqe]; exact writeBits_stride_at B 1 j (by omega) N _ p.2 hlt
  refine hKB p.1 (Nat.testBit j p.2)
    (fun x hx => by rw [hqe]; exact fun he => hsep p.2 x hlt hx (by omega))
    _ ?_
  rw [← hbit]
  exact bitAt_pureOf dim p.1 _ (by rw [hqe]; have := hwd p.2 hlt; omega)

/-- ★ THE LOWERING, AT LITERAL PARAMETERS — COMPUTED by `rfl`, not assumed.

⚠ It cannot be `⟨_, rfl⟩` at SYMBOLIC parameters: `Circ.toBaseCom` walks `unrollAsc` at the trip
count `roNEg.eval env []`, which does not reduce until the count is a NUMERAL.  That is why
`readout_correct` takes `C`/`hC` rather than producing them.

★ THE POINT: `bits=1, gSep=1, pieceLen=1` gives `regWidth = 3`, and `numMults = 1` makes
`(numMults%2)*(wBase-pBase)` FIRE — at `numMults = 0` the base collapses to `pBase` and the
modular half of the expression goes untested. -/
theorem readout_lower_3 :
    ∃ C : BaseCom 12,
      (elabAt geGadgets [] (0 + 2)
          [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)]
          roLoop).toBaseCom [] 12
          [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)] 0
        = some C := ⟨_, rfl⟩

/-- ⚠⚠ the ELABORATION-side numbers at that point, CHECKED rather than asserted: the band base is
`4` and the trip count is `3`. -/
theorem readout_env_numbers :
    roBEg.eval
        [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)] []
      = 4
  ∧ roNEg.eval
        [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)] []
      = 3 := ⟨rfl, rfl⟩
/-! ### §4c THE THREE `define`s `regWidth` STANDS ON, PINNED

⚠⚠ **`simp [geDefs]` CANNOT BE USED INSIDE THE FILE THAT DECLARES `geDefs`** — a `qparmspec_defs`
constant has no equation lemmas yet at that point and Lean answers
`enableRealizationsForConst must be called first`.  From a DOWNSTREAM module the same `simp` works,
which is exactly the trap: the tactic that works in a probe fails in the lane.

★ `rfl` HAS NO SUCH PROBLEM — the kernel computes `List.find?` on the concrete `geDefs` directly.
So the three lookups are pinned here and REWRITTEN into the evaluation below, and the pins double
as drift detectors: if `60_GE2021.prog` re-spells any of these `define`s, this breaks first. -/

/-- the three `define` bodies, named so each structure instance fits on ONE line.
⚠ A multi-line `{ params := …,` / `body := … }` inside a tuple ENDS AT THE LINE BREAK — Lean 4
reads the continuation as a new term and reports `unexpected identifier; expected '}'`. -/
def geRegWidthBody : SExpr :=
  (SExpr.app "pieceCount" [.var "bits", .var "gSep"]).mul
    (((SExpr.lit 2).mul (.var "pieceLen")).add (.lit 1))

def gePieceCountBody : SExpr := SExpr.app "ceilDiv" [.var "bits", .var "gSep"]

def geCeilDivBody : SExpr := (((SExpr.var "x").add (.var "y")).sub (.lit 1)).fdiv (.var "y")

theorem ge_regWidth_lookup : geDefs.find? (fun p => p.1 == "regWidth")
    = some ("regWidth", { params := ["bits", "gSep", "pieceLen"], body := geRegWidthBody }) := rfl

theorem ge_pieceCount_lookup : geDefs.find? (fun p => p.1 == "pieceCount")
    = some ("pieceCount", { params := ["bits", "gSep"], body := gePieceCountBody }) := rfl

theorem ge_ceilDiv_lookup : geDefs.find? (fun p => p.1 == "ceilDiv")
    = some ("ceilDiv", { params := ["x", "y"], body := geCeilDivBody }) := rfl

/-- the witness context: `bits=1, gSep=1, pieceLen=1, pBase=0, wBase=4, numMults=1, cb=8`. -/
noncomputable def roCtx : Ctx :=
  { vars := [("bits", ((1 : Nat) : ℂ)), ("gSep", ((1 : Nat) : ℂ)), ("pieceLen", ((1 : Nat) : ℂ)),
             ("pBase", ((0 : Nat) : ℂ)), ("wBase", ((4 : Nat) : ℂ)),
             ("numMults", ((1 : Nat) : ℂ)), ("cb", ((8 : Nat) : ℂ)),
             ("dim", ((12 : Nat) : ℂ))] }

/-- ⚠ the `define` REALLY EVALUATES: `regWidth(1,1,1) = 3`, at fuel `8`.  ★ Worth pinning on its
own — a `define` that fails to resolve evaluates to `0`, and a band of width `0` would make every
cell obligation below VACUOUSLY true. -/
theorem ro_regWidth_is_three : toN (SExpr.evalF geDefs 8 roCtx roNE) = 3 := by
  simp [roCtx, roNE, SExpr.evalF, Ctx.lookupVar, toN, toI,
        ge_regWidth_lookup, ge_pieceCount_lookup, ge_ceilDiv_lookup,
        geRegWidthBody, gePieceCountBody, geCeilDivBody]

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS** — `readout`'s row, RUN, at a point where the block's repaired
`requires` holds and every coordinate is non-degenerate:

  * `numMults = 1`, not `0` — at `0` the base `pBase + (numMults%2)*(wBase−pBase)` collapses to
    `pBase` and the modular half of the expression goes untested.  Here it FIRES: `B = 4 ≠ pBase`.
  * `regWidth = 3`, not `1` — at width `1` a band has one cell and the `zipIdx` walk is trivial.
  * `cb = 8 > B + N = 7` — the record band is separated but ADJACENT, so `hsep` has no slack.
  * `dim = 12 > cb + N = 11`, so the projector is not at the last wire.

★ AND THE CIRCUIT IS SUPPLIED, not assumed: `readout_lower_3` computes it by `rfl`. -/
theorem readout_is_satisfiable :
    ∃ C : BaseCom 12,
      (elabAt geGadgets [] (0 + 2)
          [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)]
          roLoop).toBaseCom [] 12
          [("bits",1),("gSep",1),("pieceLen",1),("pBase",0),("wBase",4),("numMults",1),("cb",8)] 0
        = some C
      ∧ specTriple geReadoutReq geDefs 8 roCtx 12 C := by
  obtain ⟨C, hC⟩ := readout_lower_3
  refine ⟨C, hC, readout_correct geDefs 8 roCtx 12 3 4 8 0 _ ?_ ?_ ?_ rfl rfl (fun _ => rfl)
    (by intro k hk; omega) (by intro a b ha hb; omega) C hC⟩
  · intro z
    simp [roCtx, roLO, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toI]
    norm_num
  · intro z
    simp [roCtx, roLO, roNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toI,
          ge_regWidth_lookup, ge_pieceCount_lookup, ge_ceilDiv_lookup,
        geRegWidthBody, gePieceCountBody, geCeilDivBody]
    norm_num
  · intro j
    simp [roCtx, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toN, toI]

/-! ## §5 ★★★★★★ `gExpAllMeasure` — THE SAME BLOCK AS CAIN–XU's, SO THE SAME PROOF

★★ `60_GE2021.prog`'s `gExpAllMeasure` and `80_CainXu2026.prog`'s `cxExpMeasure` are
BYTE-IDENTICAL — gadget body AND spec — and the five `rfl`s below PROVE that rather than assert it:
the body IS `MeasBasis.emLoop` and the three assertion pins are the same terms.  So this row costs
one application of `specTriple_of_expMeasure`; the measurement semantics, the cell's classical map,
the loop fold and the band invariant are all shared.

⚠⚠ A MEASURING BLOCK ON THE **BASIS** RAIL.  `c_eval_loop_basis` asks only that a cell map basis
states to basis states, which a `Com.meas` does — so no release calculus and no density-matrix
algebra enters.  See `Corpus/MeasBasis.lean`'s header.

⚠ THIS BLOCK'S `requires` WAS FALSE AS WRITTEN (`02893ce9`): it never mentioned `cb`. -/

theorem geEM_binders : geEMReq.binders = [("e", some ((SExpr.lit 2).pow emNE))] := rfl

theorem geEM_assumes : geEMReq.assumes
    = some { ket := .w (.tensor (.ketE (.var "e") emExpBand) (.ketConst false emRecBand)) } := rfl

theorem geEM_ensures : geEMReq.ensures
    = some { ket := .w (.tensor (.ketConst false emExpBand) (.ketE (.var "e") emRecBand)) } := rfl

/-- ★★★ **THE BODY IS THE SHARED TERM.**  If either paper's text drifts, this `rfl` breaks first. -/
theorem geEM_is_the_parse :
    (GadgetEnv.find geGadgets "gExpAllMeasure").map (·.body) = some emLoop := rfl

theorem geEM_params :
    (GadgetEnv.find geGadgets "gExpAllMeasure").map (·.params)
      = some ["wExp", "expWire", "recBase", "numMults", "cb"] := rfl

/-- ★★★★★★ **`60_GE2021`'s `gExpAllMeasure` MEETS ITS SPEC.** -/
theorem gExpAllMeasure_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim EW CB RB N gf : Nat)
    (env : VarEnv)
    (hEW : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "expWire") = (EW : ℂ))
    (hEWH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) ((SExpr.var "expWire").add emNE)
              = ((EW + N : Nat) : ℂ))
    (hRB : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) (SExpr.var "recBase") = (RB : ℂ))
    (hRBH : ∀ z : ℂ, SExpr.evalF de F (c.withVar "e" z) ((SExpr.var "recBase").add emNE)
              = ((RB + N : Nat) : ℂ))
    (hX : ∀ j : Nat, toN (SExpr.evalF de F (c.withVar "e" (j : ℂ)) (SExpr.var "e")) = j)
    (hNg : emNEg.eval env [] = N)
    (hEWg : ∀ k : Nat, (GExpr.var "expWire").eval (("g", k) :: env) [] = EW)
    (hCBg : ∀ k : Nat, (GExpr.var "cb").eval (("g", k) :: env) [] = CB)
    (hRBg : ∀ k : Nat, (GExpr.var "recBase").eval (("g", k) :: env) [] = RB)
    (hEd : ∀ k : Nat, k < N → EW + k < dim) (hRd : ∀ k : Nat, k < N → RB + k < dim)
    (hCd : ∀ k : Nat, k < N → CB + k < dim)
    (hER : ∀ a b : Nat, a < N → b < N → EW + a ≠ RB + b)
    (hEC : ∀ a b : Nat, a < N → b < N → EW + a ≠ CB + b)
    (hRC : ∀ a b : Nat, a < N → b < N → RB + a ≠ CB + b)
    (C : BaseCom dim)
    (hC : (elabAt geGadgets [] (gf + 6) env emLoop).toBaseCom [] dim env 0 = some C) :
    specTriple geEMReq de F c dim C :=
  specTriple_of_expMeasure geEMReq geGadgets de F c dim EW CB RB N gf env
    geEM_binders geEM_assumes geEM_ensures
    hEW hEWH hRB hRBH hX hNg hEWg hCBg hRBg hEd hRd hCd hER hEC hRC C hC

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS** at `numMults = 2, wExp = 1` (so `N = 2`), `expWire = 0`,
`recBase = 2`, `cb = 4`, `dim = 6` — a point the block's REPAIRED `requires` admits.

★ NON-DEGENERACY: `N = 2`, not `1`, so the loop's later trip must not disturb the earlier one;
`expWire + N = 2 = recBase` makes the exp/rec separation TIGHT; `cb = 4 > recBase + N = 4`… is
exactly tight too, so neither disjointness conjunct has slack to hide behind; and `dim = 6` leaves
the top record slot below the register top. -/
theorem gExpAllMeasure_is_satisfiable :
    ∃ C : BaseCom 6,
      (elabAt geGadgets [] (0 + 6)
          [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] emLoop).toBaseCom
          [] 6 [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] 0 = some C
      ∧ specTriple geEMReq geDefs 8
          { vars := [("numMults", ((2 : Nat) : ℂ)), ("wExp", ((1 : Nat) : ℂ)),
                     ("expWire", ((0 : Nat) : ℂ)), ("recBase", ((2 : Nat) : ℂ)),
                     ("cb", ((4 : Nat) : ℂ)), ("dim", ((6 : Nat) : ℂ))] } 6 C := by
  obtain ⟨C, hC⟩ : ∃ C : BaseCom 6,
      (elabAt geGadgets [] (0 + 6)
          [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] emLoop).toBaseCom
          [] 6 [("wExp",1),("expWire",0),("recBase",2),("numMults",2),("cb",4)] 0 = some C :=
    ⟨_, rfl⟩
  refine ⟨C, hC, gExpAllMeasure_correct geDefs 8 _ 6 0 4 2 2 0 _ ?_ ?_ ?_ ?_ ?_ rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (by intro k hk; omega) (by intro k hk; omega) (by intro k hk; omega)
    (by intro a b ha hb; omega) (by intro a b ha hb; omega) (by intro a b ha hb; omega) C hC⟩
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]
  · intro z; simp [emNE, Ctx.withVar, SExpr.evalF, Ctx.lookupVar]; norm_num
  · intro j; simp [Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toN, toI]

/-! ## §6 THE `ppSpec` MODEL — `Nat` and `Bool`, and NO PARSE IN IT

★ Built first and on its own, exactly as `copyWindowTo`'s model was: a fuel error downstream cannot
change what these say, and each line can be read against `60_GE2021.prog:49` by eye —

    define ppSpec(k, a, S) = Π j < k . (1 - bit(S, j) + bit(S, j)*bit(a, j))

⚠ `ppSpec` is declared IDENTICALLY in `70_Gidney2025.prog`, so when that lane needs it this section
MOVES to a shared home rather than being copied. -/

/-- one factor, transcribed operator-for-operator.  ⚠ NOT simplified to an `if`: the model must be
about what the artifact SAYS.  That it IS an `if` is `ppFactor_eq`, a theorem. -/
def ppFactor (a S j : Nat) : Nat := 1 - bitN S j + bitN S j * bitN a j

/-- the product, folded exactly as `valN_prod` folds a `Π`. -/
def ppProd (a S : Nat) : Nat → Nat
  | 0     => 1
  | m + 1 => ppProd a S m * ppFactor a S m

/-- ★ the same predicate as a `Bool`: **every index `S` SELECTS must be SET in `a`.**  This is what
a wire of the product tree holds, and it is the invariant the circuit maintains. -/
def ppUpto (a S : Nat) : Nat → Bool
  | 0     => true
  | m + 1 => ppUpto a S m && (!Nat.testBit S m || Nat.testBit a m)

theorem ppFactor_eq (a S j : Nat) :
    ppFactor a S j = if (!Nat.testBit S j || Nat.testBit a j) then 1 else 0 := by
  unfold ppFactor bitN
  cases Nat.testBit S j <;> cases Nat.testBit a j <;> decide

theorem ppProd_eq (a S : Nat) : ∀ m : Nat, ppProd a S m = if ppUpto a S m then 1 else 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih =>
      show ppProd a S n * ppFactor a S n = _
      rw [ih, ppFactor_eq]
      show _ = if (ppUpto a S n && (!Nat.testBit S n || Nat.testBit a n)) then 1 else 0
      cases ppUpto a S n <;> cases (!Nat.testBit S n || Nat.testBit a n) <;> simp

/-- ★★ …and a WIRE reads bit `0` of it. -/
theorem testBit_ppProd (a S m : Nat) : Nat.testBit (ppProd a S m) 0 = ppUpto a S m := by
  rw [ppProd_eq]
  cases ppUpto a S m <;> decide

/-- ★★★ the fold `valN_prod` produces IS `ppProd` — the bridge from the `Π` arm to the model. -/
theorem foldl_ppFactor (a S : Nat) : ∀ m : Nat,
    (List.range m).foldl (fun acc j => acc * ppFactor a S j) 1 = ppProd a S m := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

/-! ### §6a THE TWO TREE STEPS, ARITHMETICALLY

★★★★★★ These are the whole mathematical content of `powerProduct`, and they are about `Nat` alone.
Trip `i` of the circuit writes wire `ppBase + S + 2^i` from wire `ppBase + S` and address bit `i`;
these say that is exactly right, for every `S < 2^i`. -/

/-- a selector below `2^m` does not select index `m`, so extending the range changes nothing. -/
theorem ppUpto_lt (a S m : Nat) (hS : S < 2 ^ m) : ppUpto a S (m + 1) = ppUpto a S m := by
  -- ⚠ THE PARENS ARE LOAD-BEARING.  `show A && B = C` parses as `(A && (B = C)) = true` under
  --   Bool coercion, which is not the goal.
  show (ppUpto a S m && (!Nat.testBit S m || Nat.testBit a m)) = ppUpto a S m
  rw [Nat.testBit_lt_two_pow hS]
  simp

/-- ★★★★★★ **THE STEP.**  Setting index `m` on a selector below `2^m` conjoins address bit `m`.
⚠ `Nat.testBit (S + 2^m) j` for `j < m` is `Nat.testBit S j` and at `j = m` is `true` — that is the
disjoint-bit-ranges fact, and it is why `hS : S < 2^m` cannot be dropped. -/
theorem ppUpto_add_two_pow (a S m : Nat) (hS : S < 2 ^ m) :
    ppUpto a (S + 2 ^ m) (m + 1) = (ppUpto a S m && Nat.testBit a m) := by
  have hlow : ∀ j : Nat, j < m → Nat.testBit (S + 2 ^ m) j = Nat.testBit S j := by
    intro j hj
    rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hj]
  have htop : Nat.testBit (S + 2 ^ m) m = true := by
    rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hS]
    simp
  have hpre : ∀ n : Nat, n ≤ m → ppUpto a (S + 2 ^ m) n = ppUpto a S n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ i ih =>
        intro hi
        show (ppUpto a (S + 2 ^ m) i
              && (!Nat.testBit (S + 2 ^ m) i || Nat.testBit a i))
            = (ppUpto a S i && (!Nat.testBit S i || Nat.testBit a i))
        rw [ih (by omega), hlow i (by omega)]
  show (ppUpto a (S + 2 ^ m) m && (!Nat.testBit (S + 2 ^ m) m || Nat.testBit a m))
      = (ppUpto a S m && Nat.testBit a m)
  rw [hpre m (le_refl m), htop]
  simp

/-! ### §6b THE VALUE CHAIN — `ppSpec` EVALUATES TO `ppProd`

★ This is what makes §6 a statement about `60_GE2021.prog` rather than free-floating arithmetic:
the `rfl` pin below is the artifact's own `define`, and the theorem after it says the parser's
`Π` arm computes the model.

⚠ FUEL `F + 2`: the `Π` body contains `bit(…)` applications, and `.app` is the one fuel-consuming
arm.  `valN_prod` reads the body at the SAME fuel it is handed, so the `bit`s must still have one
level left — `bit_value_gen` concludes at `F+1` from arguments at `F`. -/

/-- the parsed body of `ppSpec`, named so the structure instance fits on one line. -/
def ppSpecBody : SExpr :=
  SExpr.prod "j" (.var "k")
    (((SExpr.lit 1).sub (SExpr.app "bit" [.var "S", .var "j"])).add
      ((SExpr.app "bit" [.var "S", .var "j"]).mul (SExpr.app "bit" [.var "a", .var "j"])))

/-- ⚠ THE PIN.  If `60_GE2021.prog` re-spells `ppSpec`, this breaks before any row does. -/
theorem ge_ppSpec_lookup : geDefs.find? (fun p => p.1 == "ppSpec")
    = some ("ppSpec", { params := ["k", "a", "S"], body := ppSpecBody }) := rfl

/-- ★★★★★ one factor of the `Π`, evaluated. -/
theorem ge_ppFactor_value (F : Nat) (c : Ctx) (a S j : Nat)
    (ha : SExpr.evalF geDefs F c (SExpr.var "a") = (a : ℂ))
    (hS : SExpr.evalF geDefs F c (SExpr.var "S") = (S : ℂ))
    (hj : SExpr.evalF geDefs F c (SExpr.var "j") = (j : ℂ)) :
    SExpr.evalF geDefs (F + 1) c
        (((SExpr.lit 1).sub (SExpr.app "bit" [.var "S", .var "j"])).add
          ((SExpr.app "bit" [.var "S", .var "j"]).mul (SExpr.app "bit" [.var "a", .var "j"])))
      = ((ppFactor a S j : Nat) : ℂ) := by
  have hbS : SExpr.evalF geDefs (F + 1) c (SExpr.app "bit" [.var "S", .var "j"])
      = ((bitN S j : Nat) : ℂ) := bit_value_gen geDefs ge_bit_lookup F c _ _ S j hS hj
  have hba : SExpr.evalF geDefs (F + 1) c (SExpr.app "bit" [.var "a", .var "j"])
      = ((bitN a j : Nat) : ℂ) := bit_value_gen geDefs ge_bit_lookup F c _ _ a j ha hj
  refine valN_add geDefs (F + 1) c _ _ (1 - bitN S j) (bitN S j * bitN a j) ?_ ?_
  · exact valN_sub geDefs (F + 1) c _ _ 1 (bitN S j) (valN_lit _ _ _ _) hbS
      (by have := bitN_lt_two S j; omega)
  · exact valN_mul geDefs (F + 1) c _ _ _ _ hbS hba

/-- ★★★★★★ **`ppSpec(k, a, S)` IS `ppProd a S k`** — the `Π` arm, `bit`, and the ℕ-subtraction
side condition, all discharged.  ⚠ `valN_sub`'s `hle` is where `bitN ≤ 1` is spent: ℂ subtraction
is honest and ℕ subtraction is MONUS, and they agree only because the factor is a bit. -/
theorem ge_ppSpec_value (F : Nat) (c : Ctx) (k a S : Nat)
    (hk : SExpr.evalF geDefs (F + 1) c (SExpr.var "k") = (k : ℂ))
    (ha : SExpr.evalF geDefs (F + 1) c (SExpr.var "a") = (a : ℂ))
    (hS : SExpr.evalF geDefs (F + 1) c (SExpr.var "S") = (S : ℂ)) :
    SExpr.evalF geDefs (F + 2) c
        (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])
      = ((ppProd a S k : Nat) : ℂ) := by
  have hunf : SExpr.evalF geDefs (F + 2) c
        (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])
      = SExpr.evalF geDefs (F + 1)
          { c with vars := [("k", SExpr.evalF geDefs (F + 1) c (SExpr.var "k")),
                            ("a", SExpr.evalF geDefs (F + 1) c (SExpr.var "a")),
                            ("S", SExpr.evalF geDefs (F + 1) c (SExpr.var "S"))] ++ c.vars }
          ppSpecBody := by
    conv_lhs => rw [SExpr.evalF]
    rw [ge_ppSpec_lookup]
    rfl
  rw [hunf, hk, ha, hS]
  set c' : Ctx := { c with vars := [("k", ((k : Nat) : ℂ)), ("a", ((a : Nat) : ℂ)),
                                    ("S", ((S : Nat) : ℂ))] ++ c.vars } with hc'
  have hkc : SExpr.evalF geDefs (F + 1) c' (SExpr.var "k") = (k : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hc']; simp [Ctx.lookupVar])
  rw [ppSpecBody,
      valN_prod geDefs (F + 1) c' "j" (.var "k") _ k (fun j => ppFactor a S j) hkc ?_,
      foldl_ppFactor]
  intro j _hj
  refine ge_ppFactor_value F (c'.withVar "j" ((j : Nat) : ℂ)) a S j ?_ ?_ ?_
  · refine valN_var _ _ _ _ _ ?_; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  · refine valN_var _ _ _ _ _ ?_; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  · refine valN_var _ _ _ _ _ ?_; simp [Ctx.withVar, Ctx.lookupVar]

/-! ### §6c THE CIRCUIT'S CLASSICAL ACT, AND ITS FOLD — still no parse

★ The two loops of `powerProduct`, as `BasisFn` maps.  ⚠ Each mirrors its gate exactly:
`Gate.CX c t` is `update f t (xor (f t) (f c))` and `Gate.CCX a b c` is
`update f c (xor (f c) (f a && f b))`.

★★ THE ONE STRUCTURAL FACT THAT MAKES THIS TRACTABLE: within an outer trip `i`, every WRITE lands
in `[ppBase + 2^i, ppBase + 2^(i+1))` and every READ comes from `[ppBase, ppBase + 2^i)` or from
`addrBase + i`.  So the inner loop never reads what it has written, and each cell may be computed
from the state the trip STARTED in. -/

/-- inner trip `s` of outer trip `i` — the `CCX`.  ⚠ The loop is written `for 1 ≤ S < 2^i`, and
`elab_forRange` re-indexes it from `0`, so trip `s` is selector `S = 1 + s`. -/
noncomputable def ppInnerAct (addrBase ppBase i : Nat) (s : Nat) (g : BasisFn) : BasisFn :=
  update g (ppBase + (1 + s) + 2 ^ i)
    (xor (g (ppBase + (1 + s) + 2 ^ i)) (g (ppBase + (1 + s)) && g (addrBase + i)))

/-- the whole of outer trip `t` — the `CX` that seeds `S = 0`, then the inner loop.
⚠ `i = 1 + t` for the same re-indexing reason. -/
noncomputable def ppOuterAct (addrBase ppBase : Nat) (t : Nat) (g : BasisFn) : BasisFn :=
  (List.range (2 ^ (1 + t) - 1)).foldl (fun g s => ppInnerAct addrBase ppBase (1 + t) s g)
    (update g (ppBase + 2 ^ (1 + t))
      (xor (g (ppBase + 2 ^ (1 + t))) (g (addrBase + (1 + t)))))

/-- ★★★★★ **THE INNER FOLD, BOTH HALVES AT ONCE.**  A wire the loop never names is untouched; a
wire it does name is computed from the state the loop STARTED in — which is sound precisely
because the reads and the writes are disjoint. -/
theorem ppInner_fold (addrBase ppBase i k : Nat) (hik : i < k) (hsep : addrBase + k ≤ ppBase)
    (g : BasisFn) :
    ∀ m : Nat, m < 2 ^ i →
      (∀ w : Nat, (∀ s : Nat, s < m → w ≠ ppBase + (1 + s) + 2 ^ i) →
          (List.range m).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g w = g w)
      ∧ (∀ s : Nat, s < m →
          (List.range m).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g (ppBase + (1 + s) + 2 ^ i)
            = xor (g (ppBase + (1 + s) + 2 ^ i))
                (g (ppBase + (1 + s)) && g (addrBase + i))) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨fun w _ => rfl, fun s hs => absurd hs (by omega)⟩
  | succ n ih =>
      intro hn
      obtain ⟨ihoff, ihat⟩ := ih (by omega)
      have hstep : (List.range (n + 1)).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g
          = ppInnerAct addrBase ppBase i n
              ((List.range n).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g) := by
        rw [List.range_succ, List.foldl_append]; rfl
      -- the three wires trip `n` reads, all untouched by trips `< n`
      have hT : (List.range n).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g
            (ppBase + (1 + n) + 2 ^ i) = g (ppBase + (1 + n) + 2 ^ i) :=
        ihoff _ (fun s hs => by omega)
      have hR : (List.range n).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g (ppBase + (1 + n))
            = g (ppBase + (1 + n)) :=
        ihoff _ (fun s hs => by have : (1 : Nat) ≤ 2 ^ i := Nat.one_le_two_pow; omega)
      have hA : (List.range n).foldl (fun g s => ppInnerAct addrBase ppBase i s g) g (addrBase + i)
            = g (addrBase + i) :=
        ihoff _ (fun s hs => by omega)
      refine ⟨fun w hw => ?_, fun s hs => ?_⟩
      · rw [hstep]
        show update _ _ _ w = _
        rw [update, if_neg (hw n (by omega)), ihoff w (fun s hs => hw s (by omega))]
      · rw [hstep]
        by_cases hsn : s = n
        · subst hsn
          show update _ _ _ (ppBase + (1 + s) + 2 ^ i) = _
          rw [update, if_pos rfl, hT, hR, hA]
        · show update _ _ _ (ppBase + (1 + s) + 2 ^ i) = _
          rw [update, if_neg (by omega), ihat s (by omega)]

/-- a selector that selects NOTHING is satisfied by every address. -/
theorem ppUpto_zero (a : Nat) : ∀ m : Nat, ppUpto a 0 m = true := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih =>
      show (ppUpto a 0 n && (!Nat.testBit 0 n || Nat.testBit a n)) = true
      rw [ih]; simp

/-- ★★★★★★ **ONE OUTER TRIP EXTENDS THE TREE BY ONE LEVEL.**

Trip `t` (address index `i = 1 + t`) takes a state in which the wires below `2^i` already hold
`ppUpto a · i` and everything above is still clean, and leaves the wires below `2^(i+1)` holding
`ppUpto a · (i+1)`.  ⚠ The three conclusions must be proved TOGETHER: the next trip needs the
clean-above part and the address band as much as it needs the values. -/
theorem ppOuter_step (addrBase ppBase k a t : Nat) (hik : 1 + t < k)
    (hsep : addrBase + k ≤ ppBase) (g : BasisFn)
    (hlow : ∀ S : Nat, S < 2 ^ (1 + t) → g (ppBase + S) = ppUpto a S (1 + t))
    (hhigh : ∀ S : Nat, 2 ^ (1 + t) ≤ S → S < 2 ^ k → g (ppBase + S) = false)
    (haddr : ∀ j : Nat, j < k → g (addrBase + j) = Nat.testBit a j) :
    (∀ S : Nat, S < 2 ^ (1 + t + 1) →
        ppOuterAct addrBase ppBase t g (ppBase + S) = ppUpto a S (1 + t + 1))
    ∧ (∀ S : Nat, 2 ^ (1 + t + 1) ≤ S → S < 2 ^ k →
        ppOuterAct addrBase ppBase t g (ppBase + S) = false)
    ∧ (∀ j : Nat, j < k → ppOuterAct addrBase ppBase t g (addrBase + j) = Nat.testBit a j) := by
  set i : Nat := 1 + t with hi
  have hp : (2 : Nat) ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; omega
  have hik' : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : (1 : Nat) ≤ 2 ^ i := Nat.one_le_two_pow
  -- ★ the `CX` that seeds selector `2^i`
  set g1 : BasisFn := update g (ppBase + 2 ^ i)
      (xor (g (ppBase + 2 ^ i)) (g (addrBase + i))) with hg1
  have hg1top : g1 (ppBase + 2 ^ i) = Nat.testBit a i := by
    rw [hg1, update, if_pos rfl, hhigh (2 ^ i) (le_refl _) (by omega),
        haddr i (by omega)]
    simp
  have hg1off : ∀ w : Nat, w ≠ ppBase + 2 ^ i → g1 w = g w := by
    intro w hw; rw [hg1, update, if_neg hw]
  obtain ⟨hoff, hat⟩ := ppInner_fold addrBase ppBase i k (by omega) hsep g1 (2 ^ i - 1) (by omega)
  show _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    by_cases hlt : S < 2 ^ i
    · -- BELOW the new level: untouched, and `ppUpto` does not change
      rw [show ppOuterAct addrBase ppBase t g (ppBase + S)
            = (List.range (2 ^ i - 1)).foldl
                (fun h s => ppInnerAct addrBase ppBase i s h) g1 (ppBase + S) from rfl,
          hoff _ (fun s hs => by omega), hg1off _ (by omega), hlow S hlt,
          ppUpto_lt a S i hlt]
    · by_cases heq : S = 2 ^ i
      · -- the seeded selector
        subst heq
        rw [show ppOuterAct addrBase ppBase t g (ppBase + 2 ^ i)
              = (List.range (2 ^ i - 1)).foldl
                  (fun h s => ppInnerAct addrBase ppBase i s h) g1 (ppBase + 2 ^ i) from rfl,
            hoff _ (fun s hs => by omega), hg1top]
        have := ppUpto_add_two_pow a 0 i (by omega)
        simp only [Nat.zero_add] at this
        rw [this, ppUpto_zero a i]
        simp
      · -- ABOVE it: written by inner trip `S - 2^i - 1`
        have hsm : S - 2 ^ i - 1 < 2 ^ i - 1 := by omega
        -- ⚠ THE WIRE INDEX AND THE VALUE MUST BE REWRITTEN SEPARATELY.  `ppInner_fold` names the
        --   wire `ppBase + (1+s) + 2^i` (left-nested); rewriting `S` everywhere produces
        --   `ppBase + (1+s+2^i)` and the `rw` then finds nothing.
        have hidx : ppBase + S = ppBase + (1 + (S - 2 ^ i - 1)) + 2 ^ i := by omega
        have hval : S = 1 + (S - 2 ^ i - 1) + 2 ^ i := by omega
        -- ⚠ EACH READ NAMED EXPLICITLY.  Three `rw [hg1off _ (by omega)]` in a chain let `rw`
        --   pick the FIRST match for `w` and then hand the wrong side goal to `omega`.
        have hA1 : ppBase + (1 + (S - 2 ^ i - 1)) + 2 ^ i
            = ppBase + (1 + (S - 2 ^ i - 1) + 2 ^ i) := by omega
        have e1 : g1 (ppBase + (1 + (S - 2 ^ i - 1)) + 2 ^ i) = false := by
          rw [hA1, hg1off _ (by omega)]
          exact hhigh _ (by omega) (by omega)
        have e2 : g1 (ppBase + (1 + (S - 2 ^ i - 1)))
            = ppUpto a (1 + (S - 2 ^ i - 1)) i := by
          rw [hg1off _ (by omega)]
          exact hlow _ (by omega)
        have e3 : g1 (addrBase + i) = Nat.testBit a i := by
          rw [hg1off _ (by omega)]
          exact haddr i (by omega)
        rw [show ppOuterAct addrBase ppBase t g (ppBase + S)
              = (List.range (2 ^ i - 1)).foldl
                  (fun h s => ppInnerAct addrBase ppBase i s h) g1 (ppBase + S) from rfl,
            hidx, hat _ hsm, e1, e2, e3]
        conv_rhs => rw [hval]
        rw [ppUpto_add_two_pow a (1 + (S - 2 ^ i - 1)) i (by omega)]
        simp
  · intro S hS hSk
    rw [show ppOuterAct addrBase ppBase t g (ppBase + S)
          = (List.range (2 ^ i - 1)).foldl
              (fun h s => ppInnerAct addrBase ppBase i s h) g1 (ppBase + S) from rfl,
        hoff _ (fun s hs => by omega), hg1off _ (by omega), hhigh S (by omega) hSk]
  · intro j hj
    rw [show ppOuterAct addrBase ppBase t g (addrBase + j)
          = (List.range (2 ^ i - 1)).foldl
              (fun h s => ppInnerAct addrBase ppBase i s h) g1 (addrBase + j) from rfl,
        hoff _ (fun s hs => by omega), hg1off _ (by omega), haddr j hj]

/-! ### §6d THE WHOLE ACT — the prefix, then the outer fold -/

noncomputable def ppFold (addrBase ppBase : Nat) (m : Nat) (g : BasisFn) : BasisFn :=
  (List.range m).foldl (fun h t => ppOuterAct addrBase ppBase t h) g

theorem ppFold_succ (addrBase ppBase m : Nat) (g : BasisFn) :
    ppFold addrBase ppBase (m + 1) g
      = ppOuterAct addrBase ppBase m (ppFold addrBase ppBase m g) := by
  unfold ppFold
  rw [List.range_succ, List.foldl_append]
  rfl

/-- ★★★★★★ **THE TREE, AFTER `m` OUTER TRIPS.**  `ppOuter_step`, iterated. -/
theorem ppFold_bands (addrBase ppBase k a : Nat) (hsep : addrBase + k ≤ ppBase) (g : BasisFn)
    (hlow : ∀ S : Nat, S < 2 ^ 1 → g (ppBase + S) = ppUpto a S 1)
    (hhigh : ∀ S : Nat, 2 ^ 1 ≤ S → S < 2 ^ k → g (ppBase + S) = false)
    (haddr : ∀ j : Nat, j < k → g (addrBase + j) = Nat.testBit a j) :
    ∀ m : Nat, m + 1 ≤ k →
      (∀ S : Nat, S < 2 ^ (m + 1) →
          ppFold addrBase ppBase m g (ppBase + S) = ppUpto a S (m + 1))
      ∧ (∀ S : Nat, 2 ^ (m + 1) ≤ S → S < 2 ^ k →
          ppFold addrBase ppBase m g (ppBase + S) = false)
      ∧ (∀ j : Nat, j < k →
          ppFold addrBase ppBase m g (addrBase + j) = Nat.testBit a j) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨hlow, hhigh, haddr⟩
  | succ n ih =>
      intro hn
      obtain ⟨il, ih2, ia⟩ := ih (by omega)
      rw [ppFold_succ]
      -- ⚠ `ppOuter_step` indexes by `1 + t`; the fold's invariant is at `n + 1`.  They are the
      --   same number and NOT the same term.
      have hcomm : 1 + n = n + 1 := by omega
      have hstep := ppOuter_step addrBase ppBase k a n (by omega) hsep
        (ppFold addrBase ppBase n g)
        (by rw [hcomm]; exact il) (by rw [hcomm]; exact ih2) ia
      obtain ⟨sl, sh, sa⟩ := hstep
      refine ⟨fun S hS => ?_, fun S hS hSk => ?_, sa⟩
      · have := sl S (by rw [hcomm] at *; omega)
        rw [this, hcomm]
      · exact sh S (by rw [hcomm] at *; omega) hSk

/-! ### §6e THE PREFIX — `X(ppBase)` then `CX(addrBase, ppBase+1)`

★ Two gates, and they establish the fold's base case: selector `0` (the empty product) is `1`,
selector `1` is address bit `0`. -/

noncomputable def ppPrefixAct (addrBase ppBase : Nat) (g : BasisFn) : BasisFn :=
  update (update g ppBase (!g ppBase)) (ppBase + 1)
    (xor ((update g ppBase (!g ppBase)) (ppBase + 1))
      ((update g ppBase (!g ppBase)) addrBase))

theorem ppPrefix_bands (addrBase ppBase k a : Nat) (hk : 0 < k)
    (hsep : addrBase + k ≤ ppBase) (g : BasisFn)
    (hz : ∀ S : Nat, S < 2 ^ k → g (ppBase + S) = false)
    (haddr : ∀ j : Nat, j < k → g (addrBase + j) = Nat.testBit a j) :
    (∀ S : Nat, S < 2 ^ 1 → ppPrefixAct addrBase ppBase g (ppBase + S) = ppUpto a S 1)
    ∧ (∀ S : Nat, 2 ^ 1 ≤ S → S < 2 ^ k →
        ppPrefixAct addrBase ppBase g (ppBase + S) = false)
    ∧ (∀ j : Nat, j < k → ppPrefixAct addrBase ppBase g (addrBase + j) = Nat.testBit a j) := by
  have h2k : (2 : Nat) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have haddr0 : g addrBase = Nat.testBit a 0 := by
    have := haddr 0 hk; simpa using this
  refine ⟨fun S hS => ?_, fun S hS hSk => ?_, fun j hj => ?_⟩
  · -- S = 0 or S = 1
    interval_cases S
    · -- ⚠ `hz 0` reads `g (ppBase + 0)`; the goal has already normalised it to `g ppBase`.
      have h0 : g ppBase = false := by have := hz 0 (by omega); simpa using this
      show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (ppBase + 0) = _
      rw [update, if_neg (by omega), update, if_pos (by omega), h0]
      show (!false) = ppUpto a 0 1
      rw [ppUpto_zero]
      rfl
    · show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (ppBase + 1) = _
      rw [update, if_pos rfl, update, if_neg (by omega), update, if_neg (by omega),
          hz 1 (by omega), haddr0]
      show (false ^^ Nat.testBit a 0) = ppUpto a 1 1
      show _ = (ppUpto a 1 0 && (!Nat.testBit 1 0 || Nat.testBit a 0))
      simp [ppUpto]
  · show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (ppBase + S) = _
    rw [update, if_neg (by omega), update, if_neg (by omega)]
    exact hz S hSk
  · show update (update g ppBase (!g ppBase)) (ppBase + 1) _ (addrBase + j) = _
    rw [update, if_neg (by omega), update, if_neg (by omega)]
    exact haddr j hj

/-! ### §6f THE LOWERING — two nested `toBaseCom_unrollAsc`, and the re-indexing made explicit -/

noncomputable def ppInnerCom (dim addrBase ppBase i s : Nat) : BaseCom dim :=
  Com.embedU (BaseUCom.CCX (ppBase + (1 + s)) (addrBase + i) (ppBase + (1 + s) + 2 ^ i))

noncomputable def ppOuterCom (dim addrBase ppBase t : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT (addrBase + (1 + t)) (ppBase + 2 ^ (1 + t))))
    ((List.range (2 ^ (1 + t) - 1)).foldl
      (fun acc s => Com.useq acc (ppInnerCom dim addrBase ppBase (1 + t) s)) Com.cskip)

/-- the parsed body, verbatim. -/
def ppLoop : Circ :=
  Circ.seq (Circ.X (.var "ppBase"))
    (Circ.seq (Circ.CX (.var "addrBase") ((GExpr.var "ppBase").add (.lit 1)))
      (Circ.forRange "i" (.lit 1) (.var "k")
        (Circ.seq
          (Circ.CX ((GExpr.var "addrBase").add (.var "i"))
            ((GExpr.var "ppBase").add ((GExpr.lit 2).pow (.var "i"))))
          (Circ.forRange "S" (.lit 1) ((GExpr.lit 2).pow (.var "i"))
            (Circ.CCX ((GExpr.var "ppBase").add (.var "S"))
              ((GExpr.var "addrBase").add (.var "i"))
              (((GExpr.var "ppBase").add (.var "S")).add ((GExpr.lit 2).pow (.var "i"))))))))

theorem pp_is_the_parse :
    (GadgetEnv.find geGadgets "powerProduct").map (·.body) = some ppLoop := rfl

theorem pp_params :
    (GadgetEnv.find geGadgets "powerProduct").map (·.params)
      = some ["k", "addrBase", "ppBase"] := rfl

/-- ★★★★★ **THE INNER LOOP LOWERS.**

⚠⚠ TWO ENVIRONMENTS, AND THEY ARE NOT THE SAME ONE.  `elabAt` reads `eenv` (which `elab_forRange`
EXTENDS with the loop binder); `toBaseCom` reads `venv` and is never extended.  Writing one `env`
for both is right only at the top level and wrong one loop in — the shape this lemma is used at.

⚠ `elab_forRange` also re-indexes `for 1 ≤ S < 2^i` from ZERO: trip `s` carries binder value
`1 + s` and the trip COUNT is `2^i - 1`.  Both appear below. -/
theorem pp_inner_lower (dim addrBase ppBase i gf : Nat) (eenv venv : VarEnv)
    (hi0 : (GExpr.var "i").eval eenv [] = i)
    (hab : ∀ x : Nat, (GExpr.var "addrBase").eval (("S", x) :: eenv) [] = addrBase)
    (hpb : ∀ x : Nat, (GExpr.var "ppBase").eval (("S", x) :: eenv) [] = ppBase)
    (hi : ∀ x : Nat, (GExpr.var "i").eval (("S", x) :: eenv) [] = i) :
    (elabAt geGadgets [] (gf + 2) eenv
        (Circ.forRange "S" (.lit 1) ((GExpr.lit 2).pow (.var "i"))
          (Circ.CCX ((GExpr.var "ppBase").add (.var "S"))
            ((GExpr.var "addrBase").add (.var "i"))
            (((GExpr.var "ppBase").add (.var "S")).add ((GExpr.lit 2).pow (.var "i")))))).toBaseCom
        [] dim venv 0
      = some ((List.range (2 ^ i - 1)).foldl
          (fun acc s => Com.useq acc (ppInnerCom dim addrBase ppBase i s)) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  have hcnt : ((GExpr.lit 2).pow (GExpr.var "i")).eval eenv [] - (GExpr.lit 1).eval eenv []
      = 2 ^ i - 1 := by
    show 2 ^ ((GExpr.var "i").eval eenv []) - 1 = _
    rw [hi0]
  rw [hcnt]
  refine toBaseCom_unrollAsc [] dim venv 0 _
    (fun s => ppInnerCom dim addrBase ppBase i s) (fun s => ?_) (2 ^ i - 1)
  rw [FormalRV.QParam.elab_CCX]
  have h1 : (GExpr.lit 1).eval eenv [] = 1 := rfl
  have hS : ∀ x : Nat, (GExpr.var "S").eval (("S", x) :: eenv) [] = x := by
    intro x; simp [GExpr.eval]
  rw [h1]
  show (some (Com.embedU (BaseUCom.CCX
      (0 + ((GExpr.var "ppBase").eval _ [] + (GExpr.var "S").eval _ []))
      (0 + ((GExpr.var "addrBase").eval _ [] + (GExpr.var "i").eval _ []))
      (0 + (((GExpr.var "ppBase").eval _ [] + (GExpr.var "S").eval _ [])
            + 2 ^ ((GExpr.var "i").eval _ []))))) : Option (BaseCom dim)) = _
  rw [hpb (1 + s), hab (1 + s), hi (1 + s), hS (1 + s)]
  simp only [Nat.zero_add]
  rfl

/-- ★★★★★ **THE OUTER LOOP LOWERS.**  Same re-indexing one level up, and the same two-environment
discipline: the cells elaborate at `("i", 1 + t) :: env` and lower at `env`. -/
theorem pp_outer_lower (dim addrBase ppBase k gf : Nat) (env : VarEnv)
    (hab : ∀ x : Nat, (GExpr.var "addrBase").eval (("i", x) :: env) [] = addrBase)
    (hpb : ∀ x : Nat, (GExpr.var "ppBase").eval (("i", x) :: env) [] = ppBase)
    (hk : (GExpr.var "k").eval env [] = k) :
    (elabAt geGadgets [] (gf + 4) env
        (Circ.forRange "i" (.lit 1) (.var "k")
          (Circ.seq
            (Circ.CX ((GExpr.var "addrBase").add (.var "i"))
              ((GExpr.var "ppBase").add ((GExpr.lit 2).pow (.var "i"))))
            (Circ.forRange "S" (.lit 1) ((GExpr.lit 2).pow (.var "i"))
              (Circ.CCX ((GExpr.var "ppBase").add (.var "S"))
                ((GExpr.var "addrBase").add (.var "i"))
                (((GExpr.var "ppBase").add (.var "S")).add
                  ((GExpr.lit 2).pow (.var "i")))))))).toBaseCom [] dim env 0
      = some ((List.range (k - 1)).foldl
          (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip) := by
  rw [FormalRV.QParam.elab_forRange]
  have hcnt : (GExpr.var "k").eval env [] - (GExpr.lit 1).eval env [] = k - 1 := by rw [hk]; rfl
  rw [hcnt]
  refine toBaseCom_unrollAsc [] dim env 0 _
    (fun t => ppOuterCom dim addrBase ppBase t) (fun t => ?_) (k - 1)
  have h1 : (GExpr.lit 1).eval env [] = 1 := rfl
  have hiv : (GExpr.var "i").eval (("i", 1 + t) :: env) [] = 1 + t := by simp [GExpr.eval]
  rw [h1, FormalRV.QParam.elab_seq]
  -- ⚠ `ppOuterCom` is a `def` and does not unfold for UNIFICATION; `refine` cannot see the
  --   `Com.useq` it must match until it does.
  show _ = some (Com.useq _ _)
  refine toBaseCom_seq (dim := dim) [] env 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_CX]
    show (some (Com.embedU (BaseUCom.CNOT
        (0 + ((GExpr.var "addrBase").eval _ [] + (GExpr.var "i").eval _ []))
        (0 + ((GExpr.var "ppBase").eval _ [] + 2 ^ ((GExpr.var "i").eval _ [])))))
        : Option (BaseCom dim)) = _
    rw [hab (1 + t), hpb (1 + t), hiv]
    simp only [Nat.zero_add]
  · exact pp_inner_lower dim addrBase ppBase (1 + t) gf (("i", 1 + t) :: env) env hiv
      (fun x => by simpa [GExpr.eval] using hab (1 + t))
      (fun x => by simpa [GExpr.eval] using hpb (1 + t))
      (fun x => by simp [GExpr.eval])

/-- ★★★★★★ **THE WHOLE BODY LOWERS** — prefix, then the outer fold.
⚠ THE BODY IS RIGHT-NESTED: `seq X (seq CX loop)`, so the lowering is `useq X (useq CX fold)` and
NOT `useq (useq X CX) fold`. -/
theorem pp_lower (dim addrBase ppBase k gf : Nat) (env : VarEnv)
    (hab0 : (GExpr.var "addrBase").eval env [] = addrBase)
    (hpb0 : (GExpr.var "ppBase").eval env [] = ppBase)
    (hab : ∀ x : Nat, (GExpr.var "addrBase").eval (("i", x) :: env) [] = addrBase)
    (hpb : ∀ x : Nat, (GExpr.var "ppBase").eval (("i", x) :: env) [] = ppBase)
    (hk : (GExpr.var "k").eval env [] = k) :
    (elabAt geGadgets [] (gf + 6) env ppLoop).toBaseCom [] dim env 0
      = some (Com.useq (Com.embedU (BaseUCom.X ppBase))
          (Com.useq (Com.embedU (BaseUCom.CNOT addrBase (ppBase + 1)))
            ((List.range (k - 1)).foldl
              (fun acc t => Com.useq acc (ppOuterCom dim addrBase ppBase t)) Com.cskip))) := by
  rw [ppLoop, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq (dim := dim) [] env 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_X]
    show (some (Com.embedU (BaseUCom.X (0 + (GExpr.var "ppBase").eval env [])))
        : Option (BaseCom dim)) = _
    rw [hpb0]; simp only [Nat.zero_add]
  · rw [FormalRV.QParam.elab_seq]
    refine toBaseCom_seq (dim := dim) [] env 0 _ _ _ _ ?_ ?_
    · rw [FormalRV.QParam.elab_CX]
      have h1 : (GExpr.lit 1).eval env [] = 1 := rfl
      show (some (Com.embedU (BaseUCom.CNOT
          (0 + (GExpr.var "addrBase").eval env [])
          (0 + ((GExpr.var "ppBase").eval env [] + (GExpr.lit 1).eval env []))))
          : Option (BaseCom dim)) = _
      rw [hab0, hpb0, h1]; simp only [Nat.zero_add]
    · exact pp_outer_lower dim addrBase ppBase k gf env hab hpb hk

end FormalRV.Audit.GidneyEkera2021.SemanticProof
