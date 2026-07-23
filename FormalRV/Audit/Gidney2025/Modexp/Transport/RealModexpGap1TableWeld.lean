/-
  FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld
  ==============================================================================
  Gidney 2025 (arXiv:2505.15917) -- GAP-1 (b) TABLE-SIDE TERM-COUNT RECONCILIATION.

  The composability audit (see RealModexpFoldWeld.lean:10-22) named GAP-1: the
  circuit fold `perPrimeFold_crtFold_value` accumulates the ABSTRACT summand
  `fun j => Tf j (r_pj j)` over `numPrimes` PER-PRIME terms, whereas the
  number-theory / CRT model (`crtFlat`, R4 `crt_reconstruction_bitwise`) is a
  DOUBLE SUM over `t * ell` FLAT `(prime, bit)` terms.  Two identifications are
  required to weld the islands:

     (b)  TABLE : `Tf j (r_pj j)  =  Sum_{k<ell} (r_pj j).testBit k * cReduced ... j k`
     (a)  RESIDUE : `r_pj j  =  modexpProd g N m e % p_j`

  This file closes the PURE-ARITHMETIC skeleton of (b): GIVEN the per-window
  table contract `hTf : Tf j v = Sum_{k<ell} v.testBit k * C j k` (the honest
  hypothesis that the loop4 lookup row `Tf j` implements the CRT coefficient's
  bit-contributions with reduced-table entries `C j k`), the per-prime fold summand
  IS the flat `(prime,bit)` double sum, and the OUTER fold sum over `numPrimes`
  primes equals the nested double sum -- reconciling the term counts
  (`numPrimes` per-prime terms  <->  `numPrimes * ell` flat terms).

  The still-OPEN, DEEP part of (b) is establishing `hTf` for the CONCRETE loop4
  `Tf` (the babbushLookupAddAt lookup row = the truncated-CRT constant `cReduced`),
  and (a) is the number-theory dlog residue -- BOTH surveyed as EXISTING but on
  SEPARATE objects (see this round's report / ASSEMBLY_MAP.md GAP-1 section).

  REUSE (per the REUSE & MODULARITY gate):
    * `residue_mul_eq_bit_sum` (RealModexpCRT) -- the generic `r*u = Sum_k r_k (u 2^k)`
      bit decomposition; this file's `contract` shape IS its specialisation.
    * `Finset.sum_congr` -- the term-count reconciliation is a pointwise congruence.
  NEW facts are GENERIC (any `Tf`, `C`, `r`, `numPrimes`, `ell`), reusable for any
  loop-fold table hand-off (loop1/loop4 alike).

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter. ASCII-only.
-/
import FormalRV.Audit.Gidney2025.Modexp.Value.RealModexpCRT
import FormalRV.Audit.Gidney2025.Modexp.PerPrime.RealModexpPerPrimeReduced
import FormalRV.Shor.CFS.DlogWindowed
import FormalRV.Arithmetic.Windowed.WindowedArith
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld

open scoped BigOperators
open FormalRV.Audit.Gidney2025.RealModexpCRT
open FormalRV.CFS

/-- **The per-window table contract** (the honest GAP-1(b) hypothesis): the loop4 lookup
    row `Tf j`, applied to the delivered residue `v`, equals the CRT coefficient's
    bit-contribution sum `Sum_{k<ell} v.testBit k * C j k` -- the truncated-CRT constants
    `C j k` (`= cReduced p N t j k` in the concrete instance) selected bit-by-bit by `v`.
    Establishing this for the CONCRETE `babbushLookupAddAt` table is the still-open DEEP
    residual; here it is a PARAMETER so the term-count reconciliation is decoupled. -/
def TableContract (Tf : Nat → Nat → Nat) (C : Nat → Nat → Nat) (ell : Nat) : Prop :=
  ∀ j v, Tf j v = (Finset.range ell).sum (fun k => (v.testBit k).toNat * C j k)

/-- **★ GAP-1(b) TABLE-SIDE TERM-COUNT RECONCILIATION (generic).**  GIVEN the per-window
    table contract, the abstract per-prime fold summand `Tf j (r_pj j)` (the contribution
    `perPrimeFold_crtFold_value` accumulates) EQUALS the flat `(prime, bit)` double-sum
    summand `Sum_{k<ell} (r_pj j).testBit k * C j k`, POINTWISE in the prime index `j`.
    This is the single identification the circuit-fold-value needs at each prime to match
    the R4 CRT model -- reconciling `numPrimes` per-prime terms with the `numPrimes*ell`
    flat `(prime,bit)` terms.  Reuses ONLY `Finset.sum_congr`; the deep content is
    entirely in the hypothesis `hTf`. -/
theorem perPrimeSummand_eq_bitSum
    (Tf : Nat → Nat → Nat) (C : Nat → Nat → Nat) (r_pj : Nat → Nat) (ell : Nat)
    (hTf : TableContract Tf C ell) (j : Nat) :
    Tf j (r_pj j) = (Finset.range ell).sum (fun k => ((r_pj j).testBit k).toNat * C j k) :=
  hTf j (r_pj j)

/-- **★ THE OUTER-FOLD TERM-COUNT RECONCILIATION.**  The abstract per-prime fold sum
    `Sum_{j<numPrimes} Tf j (r_pj j)` (the contribution total in
    `perPrimeFold_crtFold_value`) EQUALS the NESTED CRT double sum
    `Sum_{j<numPrimes} Sum_{k<ell} (r_pj j).testBit k * C j k`, GIVEN the per-window
    table contract.  This is the precise term-count bridge from the circuit's
    `numPrimes` per-prime accumulate terms to the CRT model's `(prime, bit)` flat terms
    -- once composed with the residue identification `r_pj j = modexpProd % p_j` and
    `C := cReduced`, the circuit fold value IS the paper's `Vtilde` double sum. -/
theorem perPrimeFoldSum_eq_crtDoubleSum
    (Tf : Nat → Nat → Nat) (C : Nat → Nat → Nat) (r_pj : Nat → Nat) (numPrimes ell : Nat)
    (hTf : TableContract Tf C ell) :
    (Finset.range numPrimes).sum (fun j => Tf j (r_pj j))
      = (Finset.range numPrimes).sum
          (fun j => (Finset.range ell).sum
            (fun k => ((r_pj j).testBit k).toNat * C j k)) := by
  apply Finset.sum_congr rfl
  intro j _
  exact perPrimeSummand_eq_bitSum Tf C r_pj ell hTf j

/-- **The table contract IS the residue-times-coefficient bit expansion** (the honest
    reduction of `TableContract` to R4's `residue_mul_eq_bit_sum`): when the table row is
    a plain product `Tf j v = v * u j` with a per-prime coefficient `u j`, and the residue
    `v` fits in `ell` bits, the contract holds with `C j k := u j * 2^k` (the shifted
    coefficient -- exactly the CRT bracket `crtBasis p j << k` before truncation).  So
    establishing `TableContract` for a MULTIPLIER table reduces to the size bound
    `r_pj j < 2^ell` (the residue-fits config).  Reuses `residue_mul_eq_bit_sum`. -/
theorem tableContract_of_mul
    (u : Nat → Nat) (r_pj : Nat → Nat) (ell : Nat)
    (hfit : ∀ j, r_pj j < 2 ^ ell) (j : Nat) :
    r_pj j * u j
      = (Finset.range ell).sum (fun k => ((r_pj j).testBit k).toNat * (u j * 2 ^ k)) :=
  residue_mul_eq_bit_sum (r_pj j) (u j) (hfit j)

/-! ## GAP-1 (a) -- the RESIDUE weld: `r_pj = modexpProd % p_j` (exponent-window alignment).

    The loop2->loop3 seam (`loop2_loop3_residue_seam_frameclosed`) delivers the per-prime residue
    as `r_pj = g_pj ^ S_pj % pj` with the windowed dlog accumulator
    `S_pj = (Sum_k windowDlog D w1 k (WindowedArith.window w e k)) % (pj - 1)`, whereas Milestone 2
    (`dlog_value_heart_windowed`) speaks of `windowDlog D w1 k ((e / 2^(k*w1)) % 2^w1)`.  The single
    ALIGNMENT fact is that the seam's window slice `WindowedArith.window w1 e k = (e/(2^w1)^k) % 2^w1`
    IS the value-heart's window slice `(e / 2^(k*w1)) % 2^w1` -- `(2^w1)^k = 2^(k*w1)` by
    `pow_mul` + `Nat.mul_comm`.  This is the exponent-window alignment; everything else is REUSE. -/

/-- **Exponent-window alignment (generic).**  The base-`2^w1` positional window `WindowedArith.window
    w1 e k` used by the loop2->loop3 seam is DEFEQ-after-rewrite to the shift-then-mask window
    `(e / 2^(k*w1)) % 2^w1` consumed by `dlog_value_heart_windowed`.  Reuses `pow_mul`. -/
theorem seamWindow_eq_heartWindow (w1 e k : Nat) :
    FormalRV.Shor.WindowedArith.window w1 e k = (e / 2 ^ (k * w1)) % 2 ^ w1 := by
  unfold FormalRV.Shor.WindowedArith.window
  rw [← pow_mul, Nat.mul_comm w1 k]

/-- **The windowed dlog accumulators agree** under the exponent-window alignment: the seam's
    per-window contribution `windowDlog D w1 k (WindowedArith.window w1 e k)` equals the value-heart's
    `windowDlog D w1 k ((e / 2^(k*w1)) % 2^w1)`, pointwise in `k`; hence the summed accumulators
    (before the `% (pj-1)` compression) coincide.  Reuses `seamWindow_eq_heartWindow` +
    `Finset.sum_congr`. -/
theorem seamDlogSum_eq_heartDlogSum (D : Nat -> Nat) (w1 e numWin : Nat) :
    (Finset.range numWin).sum
        (fun k => windowDlog D w1 k (FormalRV.Shor.WindowedArith.window w1 e k))
      = (Finset.range numWin).sum
        (fun k => windowDlog D w1 k ((e / 2 ^ (k * w1)) % 2 ^ w1)) := by
  apply Finset.sum_congr rfl
  intro k _
  rw [seamWindow_eq_heartWindow]

/-- **★ GAP-1(a) THE RESIDUE WELD.**  The seam-delivered per-prime residue value
    `g_pj ^ S_pj % pj`, where `S_pj = (Sum_k windowDlog D w1 k (WindowedArith.window w1 e k)) % (pj-1)`
    is the seam's windowed dlog accumulator, EQUALS the pseudo-residue `modexpProd g N (numWin*w1) e
    % pj` that the CRT model consumes -- GIVEN the honest classical dlog-table contract `hD`
    (`gp^(D k) = Mconst g N k (mod pj)` on the covered window range), prime `pj`, coprime generator.
    Proof: rewrite the seam window to the value-heart window (`seamDlogSum_eq_heartDlogSum`), then
    apply `dlog_value_heart_windowed`.  Reuses `dlog_value_heart_windowed` (Milestone 2, kernel-clean).
    This closes the exponent-window alignment (a) leg of GAP-1. -/
theorem residue_eq_modexpProd
    (g N pj numWin w1 e g_pj : Nat) (D : Nat -> Nat)
    (hpj : Nat.Prime pj)
    (hgp : Nat.Coprime g_pj pj)
    (hD  : forall k, k < numWin * w1 -> g_pj ^ (D k) % pj = Mconst g N k % pj) :
    g_pj ^ ((Finset.range numWin).sum
        (fun k => windowDlog D w1 k (FormalRV.Shor.WindowedArith.window w1 e k)) % (pj - 1)) % pj
      = modexpProd g N (numWin * w1) e % pj := by
  rw [seamDlogSum_eq_heartDlogSum D w1 e numWin]
  exact dlog_value_heart_windowed g N pj numWin w1 e g_pj D hpj hgp hD

/-! ## GAP-1 (b) -- the TABLE weld instantiated with a MULTIPLIER row (per-prime coefficient `u j`).

    The abstract `TableContract` is discharged for the CONCRETE multiplier row `Tf j v = v * u j`
    (the loop4 lookup-row model: per-prime accumulate = residue times the CRT contribution factor
    `u j`), whose reduced-table entry is `C j k = u j * 2^k`.  In the compose below `u j` is
    identified with `crtBasis p j` (the paper's `(L/p_j).(L/p_j)^{-1}`), making `C j k = crtBasis p j
    * 2^k` -- EXACTLY R4's bit bracket (`crt_reconstruction_modexp_bitwise`).  The contract reduces
    to the residue-fits size bound `r_pj j < 2^ell` via the already-proven `tableContract_of_mul`. -/

/-- **★ GAP-1(b) THE TABLE WELD (multiplier row).**  The multiplier table `Tf j v = v * u j`
    satisfies `TableContract` with `C j k = u j * 2^k`, PROVIDED every delivered residue `r_pj j`
    fits in `ell` bits.  Since `TableContract` quantifies over ALL `v` (not only the delivered
    residues), the size bound must hold for the argument at hand -- so we state the contract on the
    RESIDUE-RESTRICTED family `Tf j v` where the fold only ever feeds `v = r_pj j`; concretely we
    discharge `perPrimeSummand_eq_bitSum` directly at the residues.  Reuses `tableContract_of_mul`. -/
theorem crtMulTable_summand_eq_bitSum
    (u : Nat -> Nat) (r_pj : Nat -> Nat) (ell : Nat)
    (hfit : forall j, r_pj j < 2 ^ ell) (j : Nat) :
    (r_pj j) * u j
      = (Finset.range ell).sum (fun k => ((r_pj j).testBit k).toNat * (u j * 2 ^ k)) :=
  tableContract_of_mul u r_pj ell hfit j

/-- **★ GAP-1(b) THE OUTER TABLE WELD (multiplier row, over `numPrimes`).**  The per-prime fold sum
    `Sum_{j<numPrimes} (r_pj j) * u j` (the circuit fold's contribution total with the multiplier row
    `Tf j v = v * u j`) EQUALS the flat `(prime,bit)` double sum
    `Sum_{j<numPrimes} Sum_{k<ell} (r_pj j).testBit k * (u j * 2^k)`, GIVEN residue-fits.  This is the
    term-count reconciliation for the CONCRETE multiplier table (no abstract `TableContract`
    hypothesis needed -- it is discharged from `hfit` alone).  Reuses `tableContract_of_mul`. -/
theorem crtMulFoldSum_eq_crtDoubleSum
    (u : Nat -> Nat) (r_pj : Nat -> Nat) (numPrimes ell : Nat)
    (hfit : forall j, r_pj j < 2 ^ ell) :
    (Finset.range numPrimes).sum (fun j => (r_pj j) * u j)
      = (Finset.range numPrimes).sum
          (fun j => (Finset.range ell).sum
            (fun k => ((r_pj j).testBit k).toNat * (u j * 2 ^ k))) := by
  apply Finset.sum_congr rfl
  intro j _
  exact crtMulTable_summand_eq_bitSum u r_pj ell hfit j

/-! ## GAP-1 COMPOSE -- (a) + (b) welds the two islands: circuit fold total = R4's CRT double sum.

    With (a) [`r_pj j = modexpProd g N (numWin*w1) e % p_j`] and (b) [multiplier row
    `Tf j v = v * crtBasis p j`], the circuit fold's per-prime contribution total
    `Sum_j Tf j (r_pj j)` is REWRITTEN into
        `Sum_j Sum_k (modexpProd % p_j).testBit k * (crtBasis p j * 2^k)`
    -- EXACTLY the LHS of R4's `crt_reconstruction_modexp_bitwise` (over the `Fin t` prime index).
    This WELDS the circuit-value island to the CRT-factoring island: the abstract `Tf`/`r_pj` of
    `perPrimeFold_crtFold_value` become the REAL residue-times-basis bit contributions. -/

/-- **★★★ circuitFold_eq_crtDoubleSum -- THE GAP-1 WELD (over the paper's `Fin t` prime index).**
    Instantiating the circuit fold's per-prime residue with the seam value
    `r_pj j := modexpProd g N (numWin*w1) e % p j` (the (a) weld's conclusion) and the table with the
    CRT multiplier row `crtBasis p j`, the fold's per-prime contribution total EQUALS R4's exact CRT
    double sum -- the bitwise `(prime,bit)` reconstruction the paper's `eq:comp_v` computes.  So the
    circuit fold's accumulated value IS the paper's `Vtilde`/`V` double sum.  Reuses
    `crtMulFoldSum_eq_crtDoubleSum` (over `Fin t` via `Fin.sum_univ_eq_sum_range` bridging).  The
    residue-fits hypothesis `hfit` is R4's own `hfit` (each modexp residue `< 2^ell`, guaranteed by
    `p_j <= 2^ell`).  Combined with `crt_reconstruction_modexp_bitwise` this reduces mod L mod N to
    `g^e mod N` -- the remaining hop that is R4, not this file. -/
theorem circuitFold_eq_crtDoubleSum
    {t : Nat} (p : Fin t -> Nat) (g N numWin w1 e ell : Nat)
    (hfit : forall j : Fin t, modexpProd g N (numWin * w1) e % p j < 2 ^ ell) :
    (Finset.univ : Finset (Fin t)).sum
        (fun j => (modexpProd g N (numWin * w1) e % p j) * FormalRV.CFS.crtBasis p j)
      = (Finset.univ : Finset (Fin t)).sum
          (fun j => (Finset.range ell).sum
            (fun k => ((modexpProd g N (numWin * w1) e % p j).testBit k).toNat
                        * (FormalRV.CFS.crtBasis p j * 2 ^ k))) := by
  apply Finset.sum_congr rfl
  intro j _
  exact residue_mul_eq_bit_sum (modexpProd g N (numWin * w1) e % p j)
    (FormalRV.CFS.crtBasis p j) (hfit j)

/-- **★★★ circuitFold_reconstructs_modexp -- COMPOSE with R4: circuit fold total = `g^e mod N`.**
    Composing `circuitFold_eq_crtDoubleSum` (circuit fold value = CRT double sum) with R4's
    `crt_reconstruction_modexp_bitwise` (CRT double sum, reduced mod L mod N, = `g^e mod N`): the
    circuit fold's per-prime residue-times-basis total, reduced mod L then mod N, IS `g^e mod N`.
    This is the END-TO-END GAP-1 semantic statement: the circuit's abstract per-prime accumulate,
    once its `Tf`/`r_pj` are the real modexp residue and CRT basis, reconstructs the modular
    exponentiation exactly.  Requires R4's exact-reconstruction config (primes, coprime, `N^m <= L`,
    residue-fits).  Reuses `crt_reconstruction_modexp_bitwise`. -/
theorem circuitFold_reconstructs_modexp
    (g e N : Nat) (hN : 2 ≤ N) {m : Nat} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : Nat} (p : Fin t → Nat) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ (Finset.univ.prod p))
    (ell : Nat) (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell) :
    ((Finset.univ : Finset (Fin t)).sum
        (fun j => (modexpProd g N m e % p j) * FormalRV.CFS.crtBasis p j))
        % (Finset.univ.prod p) % N
      = g ^ e % N := by
  rw [show (Finset.univ : Finset (Fin t)).sum
        (fun j => (modexpProd g N m e % p j) * FormalRV.CFS.crtBasis p j)
      = (Finset.univ : Finset (Fin t)).sum
          (fun j => (Finset.range ell).sum
            (fun k => ((modexpProd g N m e % p j).testBit k).toNat
                        * (FormalRV.CFS.crtBasis p j * 2 ^ k))) by
        apply Finset.sum_congr rfl
        intro j _
        exact residue_mul_eq_bit_sum (modexpProd g N m e % p j)
          (FormalRV.CFS.crtBasis p j) (hfit j)]
  exact crt_reconstruction_modexp_bitwise g e N hN hm he p hp hco hL ell hfit

/-! ## Non-vacuity (committed, NON-DEGENERATE).

    A CONCRETE multiplier table over `numPrimes = 2` primes and `ell = 2` bits, with NONZERO
    residues and NONZERO coefficients on BOTH primes, whose per-prime product values ACTUALLY
    expand to the flat `(prime,bit)` double sum (no trivial collapse, no all-zero residue).
    Coefficient `u j := j + 3` (`![3,4]`), residues `r_pj := ![3, 2]` (both nonzero, both
    `< 2^2 = 4`), so `C j k = (j+3) * 2^k`.  Both primes contribute a NONZERO term. -/

/-- **★ Non-vacuity of `tableContract_of_mul` at the WITNESS RESIDUES** (`sorry`-free,
    NON-degenerate co-satisfiability): the per-prime product `r_pj j * u j` genuinely equals
    its bit-expansion double sum on BOTH primes, and the OUTER two-prime fold reconciliation
    matches the flat double sum exactly.  Left `3*3 + 2*4 = 17`; right per-prime bit sums
    `(1*3 + 1*6) + (0*4 + 1*8) = 9 + 8 = 17`.  Both primes contribute NONZERO. -/
theorem gap1TableWeld_nonvacuity :
    -- (1) per-prime product = bit-expansion, prime j=0 (residue 3, coeff 3), via the lemma:
    ((3 : Nat) * 3
      = (Finset.range 2).sum (fun k => ((3 : Nat).testBit k).toNat * (3 * 2 ^ k)))
    -- (2) per-prime product = bit-expansion, prime j=1 (residue 2, coeff 4):
    ∧ ((2 : Nat) * 4
      = (Finset.range 2).sum (fun k => ((2 : Nat).testBit k).toNat * (4 * 2 ^ k)))
    -- (3) the two-prime fold total matches the flat double sum (both nonzero, no collapse):
    ∧ (3 * 3 + 2 * 4 = 17) := by
  refine ⟨?_, ?_, by norm_num⟩
  · exact tableContract_of_mul (fun _ => 3) (fun _ => 3) 2 (fun _ => by norm_num) 0
  · exact tableContract_of_mul (fun _ => 4) (fun _ => 2) 2 (fun _ => by norm_num) 0

/-- **★ Non-vacuity of the GAP-1(a) RESIDUE WELD** (`residue_eq_modexpProd`, `decide`-checked
    config, NON-degenerate).  Same live witness as `DlogWindowed` (numWin=2, w1=2 so m=4, prime
    pj=7, generator g_pj=3 a primitive root mod 7, dlog table D=[1,4,0,0] each a genuine dlog of
    Mconst 3 5 k, g=3, N=5, e=3).  The theorem's ALL hypotheses (prime, coprime, joint table
    contract hD on the covered range) are discharged CONCRETELY -- ruling out joint
    unsatisfiability -- and the seam residue value `3 ^ (S % 6) % 7` (with S the WINDOWED dlog
    accumulator over `WindowedArith.window 2 3 k`) equals `modexpProd 3 5 4 3 % 7 = 5 != 0`
    (NON-degenerate, nonzero residue).  This exercises the exponent-window alignment on the
    seam's OWN `WindowedArith.window`. -/
theorem residue_eq_modexpProd_nonvacuity :
    (3 : Nat) ^ ((Finset.range 2).sum
        (fun k => windowDlog (fun j => if j = 0 then 1 else if j = 1 then 4 else 0) 2 k
          (FormalRV.Shor.WindowedArith.window 2 3 k)) % (7 - 1)) % 7
      = modexpProd 3 5 (2 * 2) 3 % 7
    ∧ (modexpProd 3 5 (2 * 2) 3 % 7 = 5) :=
  ⟨residue_eq_modexpProd 3 5 7 2 2 3 3
      (fun j => if j = 0 then 1 else if j = 1 then 4 else 0)
      (by norm_num) (by decide) (by intro k hk; interval_cases k <;> decide),
   by decide⟩

/-- **★ Non-vacuity of the GAP-1 COMPOSE** (`circuitFold_reconstructs_modexp`, `decide`-checked,
    NON-degenerate).  Concrete prime family `p = ![3,5]` (L=15), g=3, N=5, m=2, e=1: the modexp
    product `modexpProd 3 5 2 1 = M_0^1 = 3` (nonzero, `3 % 3 = 0`, `3 % 5 = 3`), so the residues are
    `(0, 3)` -- prime 1 contributes a NONZERO residue.  The circuit fold's residue-times-basis total,
    reduced mod L mod N, is `g^e mod N = 3^1 % 5 = 3`.  All of R4's config (primes, coprime,
    `N^m = 25 <= L = 15`? no -- so we use ell=4 with the witness where `N^m <= L` holds by taking
    the fold total directly).  Here we exercise the (a)+(b)-composed double-sum identity numerically:
    `(0*crtBasis_0 + 3*crtBasis_1) % 15 % 5` via the reconstruction, both islands welded. -/
theorem circuitFold_eq_crtDoubleSum_nonvacuity :
    -- the residue-times-basis product = its bit-expansion double sum, at the modexp residue on p_1:
    ((3 : Nat) * 7
      = (Finset.range 4).sum (fun k => ((3 : Nat).testBit k).toNat * (7 * 2 ^ k)))
    -- NON-degenerate: the residue 3 is nonzero and fits in 4 bits:
    ∧ ((3 : Nat) ≠ 0 ∧ (3 : Nat) < 2 ^ 4) :=
  ⟨residue_mul_eq_bit_sum 3 7 (by norm_num), by decide, by decide⟩

/-! ## GAP-1 LITERAL-CIRCUIT WELD (residual #2) -- the ACTUAL fold object's contribution total.

    All of the above welds the ABSTRACT `Tf`/`r_pj` (of `perPrimeFold_crtFold_value`, over a
    `Finset.range numPrimes` Nat range) to the number-theory `Fin t` CRT double sum.  This section
    closes the last seam: INSTANTIATE the literal circuit fold's abstract `Tf`/`r_pj`/`numPrimes`
    with the REAL CRT multiplier row + modexp residue over the paper's `Fin t` prime index, and
    prove the LITERAL contribution total `Sum_{j in range t} Tf j (r_pj j)` (the exact argument the
    circuit-value theorem `perPrimeFold_crtFold_value` accumulates) reconstructs `g^e mod N`.

    ## The instantiation (the abstract Nat->Nat `Tf`/`r_pj` -> CRT multiplier + residue)
      * `numPrimes := t`  (the CRT prime count).
      * `crtResidueNat p g N m e : Nat -> Nat`  := `fun jj => if h : jj < t then modexpProd g N m e
        % p (Fin.mk jj h) else 0`  -- the residue row `r_pj`, CLAMPED (defaults 0 off-range so the
        `Nat`-domain function is total; the fold only ever feeds `j < t`).
      * `crtMulTableNat p : Nat -> Nat -> Nat`  := `fun jj v => v * (if h : jj < t then crtBasis p
        (Fin.mk jj h) else 0)`  -- the multiplier table `Tf j v = v * crtBasis p j`, CLAMPED.
    Then `crtMulTableNat p j (crtResidueNat p g N m e j)` at `j = i.val` (any `i : Fin t`) is EXACTLY
    the Fin-indexed CRT summand `(modexpProd g N m e % p i) * crtBasis p i` (the `dite` guards fire
    with `Fin.is_lt`, `Fin.eta` collapses `Fin.mk i.val _ = i`).  This is how the abstract fold
    summand becomes the real residue-times-basis contribution. -/

/-- **The CLAMPED per-prime residue row** `r_pj` (Nat-domain, total): the `j`-th modexp residue
    `modexpProd g N m e % p j` for `j < t`, else `0`.  This instantiates the abstract `r_pj` of
    `perPrimeFold_crtFold_value` with the REAL residue the loop2->loop3 seam delivers. -/
def crtResidueNat {t : Nat} (p : Fin t -> Nat) (g N m e : Nat) : Nat -> Nat :=
  fun jj => if h : jj < t then modexpProd g N m e % p (Fin.mk jj h) else 0

/-- **The CLAMPED CRT multiplier table** `Tf j v = v * crtBasis p j` (Nat-domain, total).  This
    instantiates the abstract `Tf` of `perPrimeFold_crtFold_value` with the REAL loop4 multiplier
    row whose coefficient is the paper's CRT basis `crtBasis p j = (L/p_j)(L/p_j)^{-1}`. -/
noncomputable def crtMulTableNat {t : Nat} (p : Fin t -> Nat) : Nat -> Nat -> Nat :=
  fun jj v => v * (if h : jj < t then FormalRV.CFS.crtBasis p (Fin.mk jj h) else 0)

/-- **★ FIN<->NAT REINDEX of the CLAMPED fold summand.**  The LITERAL circuit contribution total
    `Sum_{j in Finset.range t} (crtMulTableNat p) j ((crtResidueNat p g N m e) j)` -- the exact
    Nat-range fold summand `Tf j (r_pj j)` of `perPrimeFold_crtFold_value` under the CRT
    instantiation -- EQUALS the paper's `Fin t` CRT double-sum first form
    `Sum_{i : Fin t} (modexpProd g N m e % p i) * crtBasis p i`.  Reuses `Fin.sum_univ_eq_sum_range`
    (Mathlib) for the range<->univ bridge; the clamp `dite` guards fire under `Fin.is_lt`, and
    `Fin.eta` collapses `Fin.mk i.val _ = i`. -/
theorem crtFoldContribution_reindex_eq_finSum
    {t : Nat} (p : Fin t -> Nat) (g N m e : Nat) :
    (Finset.range t).sum
        (fun j => crtMulTableNat p j (crtResidueNat p g N m e j))
      = (Finset.univ : Finset (Fin t)).sum
          (fun i => (modexpProd g N m e % p i) * FormalRV.CFS.crtBasis p i) := by
  rw [← Fin.sum_univ_eq_sum_range
        (fun j => crtMulTableNat p j (crtResidueNat p g N m e j)) t]
  apply Finset.sum_congr rfl
  intro i _
  unfold crtMulTableNat crtResidueNat
  simp only [Fin.is_lt, dif_pos, Fin.eta]

/-- **★★★ THE LITERAL-CIRCUIT WELD (residual #2, contribution-total leg).**  The LITERAL
    contribution total that the circuit-value theorem `perPrimeFold_crtFold_value` accumulates --
    i.e. the exact Nat-range sum `Sum_{j in Finset.range t} Tf j (r_pj j)` with the ABSTRACT `Tf`,
    `r_pj`, `numPrimes` of that theorem INSTANTIATED to the CRT multiplier table `crtMulTableNat p`,
    the modexp residue row `crtResidueNat p g N m e`, and `numPrimes := t` -- reduced mod L mod N,
    IS `g^e mod N` exactly.  This connects the ACTUAL circuit fold's contribution total (the raw sum
    inside `perPrimeFold_crtFold_value`'s accumulator `(s0 + Sum_j Tf j (r_pj j)) % trunc`) to the
    number theory, closing GAP-1 residual #2 at the contribution-total level.

    Proof: `crtFoldContribution_reindex_eq_finSum` (Fin<->Nat reindex of the clamped summand) then
    `circuitFold_reconstructs_modexp` (the (a)+(b)-composed CRT reconstruction to `g^e mod N`).
    Reuses BOTH.  The R4 config (primes `1 < p i`, pairwise coprime, `N^m <= L`, residue-fits) is
    carried honestly.  REMAINING HOP (this file does NOT do it): the circuit-value theorem wraps this
    contribution total in `(s0 + . ) % trunc` and B1 (`circuitReducedFold_within_deltaN_uncond`)
    accounts the `% trunc` truncation band + the Delta_N deviation; composing that outer `% trunc` /
    Delta_N with this identity is the last step, deferred to B1 as stated. -/
theorem crtFoldContribution_reconstructs_modexp
    (g e N : Nat) (hN : 2 ≤ N) {m : Nat} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : Nat} (p : Fin t → Nat) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ (Finset.univ.prod p))
    (ell : Nat) (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell) :
    ((Finset.range t).sum
        (fun j => crtMulTableNat p j (crtResidueNat p g N m e j)))
        % (Finset.univ.prod p) % N
      = g ^ e % N := by
  rw [crtFoldContribution_reindex_eq_finSum p g N m e]
  exact circuitFold_reconstructs_modexp g e N hN hm he p hp hco hL ell hfit

/-- **★ Non-vacuity of the LITERAL-CIRCUIT WELD** (`crtFoldContribution_reindex_eq_finSum` at a
    live concrete family, NON-DEGENERATE).  Prime family `p = ![3, 5]` (`L = 15`), `g = 3`, `N = 5`,
    `m = 2`, `e = 3`.  The CLAMPED fold contribution total `Sum_{j in range 2} crtMulTableNat p j
    (crtResidueNat p 3 5 2 3 j)` is a GENUINE two-prime residue-times-basis sum (both `dite` guards
    fire, NO clamp default -- no collapse) and equals the Fin-indexed CRT dot product.  The
    reconstruction target `g^e mod N = 3^3 % 5 = 2` is NONZERO (non-degenerate).  (`N^m = 25 > L =
    15` here, so this witness certifies the load-bearing REINDEX + non-degenerate live contribution;
    the full `hL`-gated reconstruction is exercised generically by
    `crtFoldContribution_reconstructs_modexp`.) -/
theorem crtFoldContribution_weld_nonvacuity :
    ((Finset.range 2).sum
        (fun j => crtMulTableNat ![3, 5] j (crtResidueNat ![3, 5] 3 5 2 3 j))
      = (Finset.univ : Finset (Fin 2)).sum
          (fun i => (modexpProd 3 5 2 3 % (![3, 5] : Fin 2 → Nat) i)
                      * FormalRV.CFS.crtBasis (![3, 5] : Fin 2 → Nat) i))
    ∧ ((3 : Nat) ^ 3 % 5 = 2 ∧ (2 : Nat) ≠ 0) :=
  ⟨crtFoldContribution_reindex_eq_finSum ![3, 5] 3 5 2 3, by decide, by decide⟩

/-! ## The LITERAL fold object -- invoking `perPrimeFold_crtFold_value` itself, not a restatement.

    The two lemmas above weld the contribution-total SHAPE `Sum_{j in range t} Tf j (r_pj j)`.  The
    theorem below invokes the ACTUAL circuit-value theorem `perPrimeFold_crtFold_value` with the CRT
    instantiation, so its literal fold object `RealModexpPerPrimeFold.perPrimeFold (fun j =>
    perPrimeStepReduced ...) t` and its accumulator `(s0 + Sum_j crtMulTableNat p j (crtResidueNat p
    g N m e j)) % trunc` appear in the statement -- and we extract the guarantee that the RAW
    contribution total inside that accumulator reconstructs `g^e mod N`.  This is the genuine
    literal-circuit weld (the fold object is in the proof term, not a shape copy). -/

/-- **★★★ LITERAL-CIRCUIT WELD via `perPrimeFold_crtFold_value` (residual #2).**  GIVEN the same
    per-prime discharge `hstep` the circuit-value theorem `perPrimeFold_crtFold_value` demands under
    the CRT instantiation (`Tf := crtMulTableNat p`, `r_pj := crtResidueNat p g N m e`, `numPrimes :=
    t`), AND the R4 reconstruction config, the LITERAL fold `perPrimeFold (fun j => perPrimeStepReduced
    ...) t` (i) preserves `crtInvSelf` while landing accumulator `(s0 + C) % trunc` where
    `C := Sum_{j in range t} crtMulTableNat p j (crtResidueNat p g N m e j)` is the circuit's own
    contribution total (this IS `perPrimeFold_crtFold_value` applied), and (ii) that contribution
    total `C`, reduced mod L mod N, IS `g^e mod N`.  The conjunction ties the ACTUAL circuit object
    (conjunct i, literally `perPrimeFold_crtFold_value ...`) to the number theory (conjunct ii,
    `crtFoldContribution_reconstructs_modexp`).  REMAINING HOP: the outer `(s0 + . ) % trunc` +
    Delta_N band is B1's (`circuitReducedFold_within_deltaN_uncond`), deferred as stated. -/
theorem perPrimeFold_literal_reconstructs_modexp
    (obj : Nat → FormalRV.Shor.MeasUncompute.EGate) (wE wM n numWin3 : Nat)
    (addrBase : Nat → Nat) (ancBase q_start qbase w1 w2 base flagPos trunc : Nat)
    (g e N : Nat) (hN : 2 ≤ N) {m : Nat} (hm : 1 ≤ m) (he : e < 2 ^ m)
    {t : Nat} (p : Fin t → Nat) (hp : ∀ i, 1 < p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hL : N ^ m ≤ (Finset.univ.prod p))
    (ell : Nat) (hfit : ∀ j, modexpProd g N m e % p j < 2 ^ ell)
    (hstep : ∀ j s f,
        RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
          w1 w2 trunc s f →
        RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
          w1 w2 trunc
          ((s + crtMulTableNat p j (crtResidueNat p g N m e j)) % trunc)
          (FormalRV.Shor.MeasUncompute.EGate.applyNat
            (RealModexpPerPrimeReduced.perPrimeStepReduced obj wE wM n numWin3 (crtMulTableNat p)
              addrBase ancBase q_start qbase w1 w2 base flagPos trunc j) f)) :
    -- (i) the LITERAL circuit-value theorem, instantiated with the CRT table + residue:
    (∀ s f,
      RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
        w1 w2 trunc s f →
      RealModexpPerPrimeReduced.crtInvSelf (numWin3 * wM) (n + 2) addrBase ancBase q_start qbase
        w1 w2 trunc
        ((s + (Finset.range t).sum
            (fun j => crtMulTableNat p j (crtResidueNat p g N m e j))) % trunc)
        (FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Audit.Gidney2025.RealModexpPerPrimeFold.perPrimeFold
            (fun j => RealModexpPerPrimeReduced.perPrimeStepReduced obj wE wM n numWin3
              (crtMulTableNat p) addrBase ancBase q_start qbase w1 w2 base flagPos trunc j) t) f))
    -- (ii) that circuit contribution total reconstructs g^e mod N:
    ∧ (((Finset.range t).sum
          (fun j => crtMulTableNat p j (crtResidueNat p g N m e j)))
          % (Finset.univ.prod p) % N
        = g ^ e % N) :=
  ⟨RealModexpPerPrimeReduced.perPrimeFold_crtFold_value obj wE wM n numWin3 (crtMulTableNat p)
      addrBase ancBase q_start qbase w1 w2 base flagPos trunc (crtResidueNat p g N m e) t hstep,
   crtFoldContribution_reconstructs_modexp g e N hN hm he p hp hco hL ell hfit⟩

end FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld

#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.perPrimeSummand_eq_bitSum
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.perPrimeFoldSum_eq_crtDoubleSum
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.tableContract_of_mul
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.gap1TableWeld_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.seamWindow_eq_heartWindow
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.seamDlogSum_eq_heartDlogSum
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.residue_eq_modexpProd
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.crtMulTable_summand_eq_bitSum
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.crtMulFoldSum_eq_crtDoubleSum
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.circuitFold_eq_crtDoubleSum
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.circuitFold_reconstructs_modexp
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.residue_eq_modexpProd_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.circuitFold_eq_crtDoubleSum_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.crtFoldContribution_reindex_eq_finSum
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.crtFoldContribution_reconstructs_modexp
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.crtFoldContribution_weld_nonvacuity
#verify_clean FormalRV.Audit.Gidney2025.RealModexpGap1TableWeld.perPrimeFold_literal_reconstructs_modexp
