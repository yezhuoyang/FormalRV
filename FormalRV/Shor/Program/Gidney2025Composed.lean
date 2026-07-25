/-
  FormalRV.Shor.Program.Gidney2025Composed — welding the extracted program's top-level
  over-primes loop against the repo's EXISTING composed object.

  ## A correction

  I previously reported that the repo had no faithful over-primes fold of `perPrimeBodyEGate`.
  That was wrong on the first half: it has one, and it is the object the resource audit counts,

      FormalRV.Audit.Gidney2025.SelectEHModexp.ourModexpBranchEGate
        = seqAll ((List.range P).map (fun _ => perPrimeBodyEGate …))

  so there was nothing to define.  This file welds our program's `for i in 0 ..< P` loop to it.

  ## Welding a `noncomputable` target without evaluating it

  `ourModexpBranchEGate` is a `noncomputable def`, so `flatE` cannot run on it — but that only
  blocks EVALUATION, not the kernel.  We therefore split the weld in two:

    (1) `ourModexpBranchEGate_unfold` — a `rfl` theorem pinning the repo name to the `seqAll`
        expression.  Kernel-checked, no evaluation.
    (2) the `#guard` below — flattens OUR program and that same `seqAll` expression (both
        computable) and compares gate for gate.

  Composed, the two say our loop is `ourModexpBranchEGate`, gate for gate.

  ## The one honest discrepancy, unchanged

  The repo's fold maps a CONSTANT body (`fun _ => …`): every prime runs a byte-identical
  circuit, so the prime `p3` and the three table families are fixed across iterations.  The
  paper's loop (`detailed_example_code.py::approx_modexp`) varies them per prime — `loop3` takes
  `p = periods[i]`, and `loop1`/`loop4` read the i-th table.  We weld at a CONSTANT `Pf`, which
  is the only setting where the two objects can agree; that is a faithful weld of the repo's
  object and NOT a weld of the paper's loop.  The gap is in the repo object, and it is the same
  gap `RealModexpOverPrimesFold.lean:347` documents in its own plan text (`overPrimesFold |P| :=
  seqAll ((List.range |P|).map perPrimeBody)` — mapping the INDEX, which the def does not do).
-/
import FormalRV.Shor.Program.GidneyWeld
import FormalRV.Audit.Gidney2025.Modexp.Select.SelectEHModexp

namespace FormalRV.Shor.Program.Gidney2025Composed

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms
open FormalRV.Shor.Program.GidneyWeld
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.WindowedComposed (seqAll)
open FormalRV.Audit.Gidney2025.RealModexpOverPrimesFoldConcrete (perPrimeBodyEGate)
open FormalRV.Audit.Gidney2025.RealModexpLoop3ModP (wTfwd wTinv)
open FormalRV.Audit.Gidney2025.RealModexpLoop4Contig (complTable)
open GExpr Circ

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args

/-! ## (1) The repo name, pinned to its body by the kernel -/

/-- `ourModexpBranchEGate` IS the constant-body over-primes fold.  Definitional, but it is what
    licenses the `#guard` below to stand in for the `noncomputable` object. -/
theorem ourModexpBranchEGate_unfold
    (w bits dlogBase addBase ancBase addrBase yBase : Nat) (Tfam : Nat → Nat → Nat)
    (numWin nlow p3 g_p g_pinv bits3 numWin3 numExpWin3 : Nat)
    (w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 : Nat)
    (Tf : Nat → Nat → Nat) (trunc numWin4 w3 P : Nat) :
    FormalRV.Audit.Gidney2025.SelectEHModexp.ourModexpBranchEGate
        w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
        p3 g_p g_pinv bits3 numWin3 numExpWin3
        w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4 Tf trunc numWin4 w3 P
      = seqAll ((List.range P).map (fun _ =>
          perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam numWin nlow
            p3 g_p g_pinv bits3 numWin3 numExpWin3
            w4 n accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
            Tf trunc numWin4 w3)) := rfl

/-! ## (2) The gate-for-gate weld of our loop against that fold

Same layout and table families as `GidneyWeld`'s composite per-prime weld, with `Pf` a constant
array (see the header).  `P = 2`, so the fold is genuinely a loop and not a single body. -/

private def T : Nat → Nat := fun a => (5 * a + 3) % 16

#guard
  -- `bits = 4, nlow = 2` is chosen deliberately, not for size.  loop2's compress constant is
  -- `(p-1)·2^(n-nlow)` masked to `n` bits, which exposes exactly bits `[0, nlow)` of `p-1`.
  -- At `nlow = 1` that is bit 0 of `p-1` — zero for EVERY odd prime, so the weld would not
  -- pin `p` at all (checked: it passes with `Pf ≡ 7` too).  At `nlow = 2` it separates
  -- `p = 5` (`p-1 = 100b`) from `p = 7` (`p-1 = 110b`).
  -- Falsification checks actually run, both of which FAIL the build as they should:
  --   * `Pf ≡ 7`      → 2910 vs 2894 gates, first difference at 75 (`X 32` vs `X 33`)
  --   * our `P` = 3   → 3900 vs 2600 gates
  -- so this `#guard` is neither vacuous nor blind to the prime.
  let w := 1; let bits := 4; let nlow := 2
  let dlogBase := 0; let addBase := 30; let ancBase := 20; let addrBase := 12; let yBase := 50
  let numWin := 2
  let p3 := 5; let g_p := 2; let g_pinv := 3
  let bits3 := 2; let numWin3 := 2; let numExpWin3 := 1; let w3 := 1
  let w4 := 1; let n4 := 2; let accBase := 0; let addBase4 := 30; let ancBase4 := 20
  let addrBase4 := 12; let srcBase := 80; let qResBase := 90; let flagPos4 := 70
  let trunc := 3; let numWin4 := 2
  let P := 2
  let eB3 := dlogBase
  let tS3 := 2 ^ (w3 + w3)
  let Tfam1 : Nat → Nat → Nat := fun j a => T (j * 2 ^ w + a)
  let Tf4   : Nat → Nat → Nat := fun j a => T (j * 2 ^ w4 + a + 97)
  let B1 := 0; let B3 := 1000; let B4 := 2000
  let aenv : ArrEnv :=
    [ ("T", fun z =>
        if z ≥ B4 then
          let y := z - B4
          complTable (Tf4 (y / 2 ^ w4)) n4 trunc (y % 2 ^ w4)
        else if z ≥ B3 then
          let y := z - B3
          let a := y % tS3; let r := y / tS3
          let l := r % numWin3; let r2 := r / numWin3
          if r2 % 2 = 0 then wTfwd p3 g_p w3 w3 (r2 / 2) l a
          else wTinv p3 g_pinv w3 w3 (r2 / 2) l a
        else Tfam1 (z / 2 ^ w) (z % 2 ^ w))
      -- the CONSTANT prime schedule — the only setting where our loop and the repo's
      -- constant-body fold can agree (see the header's discrepancy note)
    , ("Pf", fun _ => p3) ]
  cmp! "OVER-PRIMES FOLD P=2 vs repo ourModexpBranchEGate (constant Pf)"
    (flatC aenv [] (Circ.instantiate gidneyGadgets aenv 40000
       [("w1",w),("reg",bits),("dlogBase",dlogBase),("addBase",addBase),("ancBase",ancBase)
       ,("addrBase",addrBase),("yBase",yBase),("numWin1",numWin),("tBase1",B1)
       ,("nlow",nlow)
       ,("w3",w3),("bits3",bits3),("numWin3",numWin3),("numExpWin3",numExpWin3)
       ,("eBase3",eB3),("tSize3",tS3),("tBase3",B3)
       ,("w4",w4),("n4",n4),("accBase",accBase),("addBase4",addBase4),("ancBase4",ancBase4)
       ,("addrBase4",addrBase4),("srcBase",srcBase),("qResBase",qResBase)
       ,("flagPos4",flagPos4),("trunc",trunc),("numWin4",numWin4),("tSize4",2^w4)
       ,("tBase4",B4),("cb",0),("P",P)]
       (Circ.forRange "i" (lit 0) (v "P")
         (gc "perPrimeBody"
            [ v "w1", v "reg", v "dlogBase", v "addBase", v "ancBase", v "addrBase", v "yBase"
            , v "numWin1", v "tBase1", v "nlow", idx "Pf" (v "i")
            , v "w3", v "bits3", v "numWin3", v "numExpWin3", v "eBase3", v "tSize3", v "tBase3"
            , v "w4", v "n4", v "accBase", v "addBase4", v "ancBase4", v "addrBase4"
            , v "srcBase", v "qResBase", v "flagPos4", v "trunc", v "numWin4", v "tSize4"
            , v "tBase4", v "cb" ]))))
    (flatE (seqAll ((List.range P).map (fun _ =>
       perPrimeBodyEGate w bits dlogBase addBase ancBase addrBase yBase Tfam1 numWin nlow
         p3 g_p g_pinv bits3 numWin3 numExpWin3
         w4 n4 accBase addBase4 ancBase4 addrBase4 srcBase qResBase flagPos4
         Tf4 trunc numWin4 w3))))

#print axioms ourModexpBranchEGate_unfold

end FormalRV.Shor.Program.Gidney2025Composed
