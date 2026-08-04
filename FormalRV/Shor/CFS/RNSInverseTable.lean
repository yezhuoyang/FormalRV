/-
  FormalRV.Shor.CFS.RNSInverseTable — GENERIC construction of the RNS per-prime modular inverse
  table, discharging the carried `htable` existence hypothesis of `Gidney25AssumptionBridge`
  (Gidney 2025 / CFS Assumption-1 L1 layer).

  ## What was carried, and what this file constructs

  `gidney25TruncModexp_normalized_bound_of_assumption` (Gidney25AssumptionBridge) carries `htable` as a
  bare EXISTENCE hypothesis: for each RNS prime set `pset` (from a `SmallPrimeRNSModulusExists` witness)
  it asks for SOME inverse table `ainvss : ℕ → ℕ → ℕ` with, for every register `j` and window `k < m`,

        `ainvss j.val k < pset j`  ∧  `residueConst g N (pset j) e k * ainvss j.val k % (pset j) = 1`.

  This file CONSTRUCTS that table generically.  `residueConst g N pj e k = Mconst g N k ^ bit e k % pj`
  with `Mconst g N k = g ^ (2 ^ k) % N` (`ResidueGate`/`ResidueArith`), so the per-window residue
  constant is a genuine `Nat`; its inverse mod the prime `pj` is the FERMAT power `a ^ (pj - 2) % pj`
  (`natInvModP`) — a real, COMPUTABLE construction (no `Classical.choice`, no `ZMod.inv` field magic),
  so concrete instances reduce by `decide`.  Correctness (`natInvModP_spec`) is Euler/Fermat via
  `Nat.ModEq.pow_totient` + `Nat.totient_prime`.

  ## The coprimality side-condition — a HONEST minimal precondition, NOT derivable from the RNS setup

  The inverse exists iff `residueConst g N (pset j) e k` is a UNIT mod `pset j`, i.e.
  `Nat.Coprime (residueConst …) (pset j)`.  This is genuinely NOT implied by `SmallPrimeRNSModulusExists`
  (which only asserts pairwise-coprime `ℓ`-bit primes with product ≥ Nᵐ and small `Δ_N`), NOR by the
  small primes being coprime to `g`/`N`: because `Mconst` is REDUCED MOD `N` first, a small prime can
  divide the representative `g^(2^k) % N` while remaining coprime to both `g` and `N` (e.g.
  `g=2, N=9, k=2`: `2^4 % 9 = 7`, and `7 | 7 = residueConst 2 9 7 1 2`).  So the coprimality is carried
  as a CLEAN MINIMAL side-condition `hcopr` — it is the residue-invertibility CFS precondition the
  in-place uncompute needs (documented in `ResidueGate`), stated, not assumed away.  `rnsInverseTable`
  then constructs the table; `..._of_residueCoprime` discharges `htable` downstream, replacing the
  function-valued existence by this pure coprimality fact.

  ASCII-safe.  Kernel-clean (`#verify_clean`); no `sorry`/`native_decide`.
-/
import FormalRV.Shor.CFS.Gidney25AssumptionBridge

namespace FormalRV.CFS

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open scoped BigOperators

/-! ## The generic Fermat modular inverse. -/

/-- **Fermat modular inverse** of `a` modulo a prime `p`: `a ^ (p - 2) mod p`.  Fully computable — a
    genuine construction (not `Classical.choice`, not `ZMod.inv`), so concrete instances reduce by
    `decide`. -/
def natInvModP (a p : Nat) : Nat := a ^ (p - 2) % p

/-- The Fermat inverse is a valid residue `< p`. -/
theorem natInvModP_lt {a p : Nat} (hp : 0 < p) : natInvModP a p < p :=
  Nat.mod_lt _ hp

/-- **Correctness of the Fermat inverse.**  For a prime `p` and `a` coprime to `p`,
    `a * natInvModP a p ≡ 1 (mod p)` — Euler/Fermat (`Nat.ModEq.pow_totient` + `Nat.totient_prime`). -/
theorem natInvModP_mul {a p : Nat} (hp : p.Prime) (hcop : Nat.Coprime a p) :
    a * natInvModP a p % p = 1 := by
  have hkey : a * a ^ (p - 2) = a ^ (p - 1) := by
    have h2 := hp.two_le
    rw [mul_comm, ← pow_succ]
    congr 1
    omega
  have hpow : a * natInvModP a p ≡ 1 [MOD p] := by
    unfold natInvModP
    have step1 : a * (a ^ (p - 2) % p) ≡ a * a ^ (p - 2) [MOD p] :=
      Nat.ModEq.mul_left a (Nat.mod_modEq _ _)
    have step2 : a * a ^ (p - 2) ≡ 1 [MOD p] := by
      rw [hkey]
      have hfer := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hp] at hfer
    exact step1.trans step2
  have h1 : (a * natInvModP a p) % p = 1 % p := hpow
  rw [h1, Nat.mod_eq_of_lt hp.one_lt]

/-- The full inverse-table contract for one entry: `< p` and inverts. -/
theorem natInvModP_spec {a p : Nat} (hp : p.Prime) (hcop : Nat.Coprime a p) :
    natInvModP a p < p ∧ a * natInvModP a p % p = 1 :=
  ⟨natInvModP_lt hp.pos, natInvModP_mul hp hcop⟩

/-! ## The generic RNS inverse table and the `htable` discharge. -/

/-- **The generic RNS inverse table.**  For register `j` (modulus `P j`) and window `k`, the Fermat
    inverse of the per-window residue constant `residueConst g N (P j) e k` modulo the prime `P j`. -/
def rnsInverseTable (g N e : Nat) (P : Nat → Nat) : Nat → Nat → Nat :=
  fun j k => natInvModP (residueConst g N (P j) e k) (P j)

/-- **★ The carried `htable` existence, DISCHARGED by construction ★.**  Given only that each `pset j`
    is prime (already in the RNS witness) and the clean minimal side-condition that each residue
    constant is coprime to its prime (`hcopr`, the residue-invertibility CFS precondition), the
    CONSTRUCTED table `rnsInverseTable` witnesses the inverse-table existence.  The witness is a real
    function, not `Classical.choice`. -/
theorem rnsInverseTable_htable (g N e m numP : Nat) (pset : Fin numP → Nat)
    (hprime : ∀ i, (pset i).Prime)
    (hcopr : ∀ (j : Fin numP) (k : Nat), k < m →
      Nat.Coprime (residueConst g N (pset j) e k) (pset j)) :
    ∃ ainvss : Nat → Nat → Nat, ∀ j : Fin numP, ∀ k, k < m →
      ainvss j.val k < pset j ∧
      residueConst g N (pset j) e k * ainvss j.val k % (pset j) = 1 := by
  refine ⟨rnsInverseTable g N e (fun n => if h : n < numP then pset ⟨n, h⟩ else 1), ?_⟩
  intro j k hk
  have hPj : (if h : (j : Nat) < numP then pset ⟨(j : Nat), h⟩ else 1) = pset j := dif_pos j.isLt
  simp only [rnsInverseTable, hPj]
  exact natInvModP_spec (hprime j) (hcopr j k hk)

/-! ## Downstream: the L1 normalized bound with `htable` discharged.

  The Assumption-1 normalized bound no longer carries the function-valued inverse-table existence
  `htable`; instead it carries the pure number-theoretic coprimality `hcopr` (residues are units mod
  their primes), and the inverse table is CONSTRUCTED via `rnsInverseTable`. -/

/-- **★ L1 normalized bound, `htable` discharged to residue-coprimality ★.**  Identical to
    `gidney25TruncModexp_normalized_bound_of_assumption`, but with the carried inverse-table existence
    hypothesis `htable` REPLACED by the clean minimal side-condition `hcopr`: for the RNS prime set,
    every per-window residue constant is coprime to its prime.  The inverse table is then constructed
    generically (`rnsInverseTable_htable`), so no abstract `∃ ainvss` is carried. -/
theorem gidney25TruncModexp_normalized_bound_of_assumption_of_residueCoprime
    (w bits numWin g N e m accBits t f ℓ : Nat)
    (hw : 0 < w) (hbits : numWin * w = bits) (haccBits : 1 ≤ accBits)
    (hQfit : N / 2 ^ t ≤ 2 ^ accBits) (hNge : 2 ≤ N) (hm : 1 ≤ m) (he : e < 2 ^ m)
    (htf : 2 ^ t * 2 ^ f ≤ N) (hℓbits : ℓ + 1 ≤ bits)
    (hassume : SmallPrimeRNSModulusExists N m f ℓ)
    (hcopr : ∀ (numP : ℕ) (pset : Fin numP → ℕ),
      (∀ i j, i ≠ j → Nat.Coprime (pset i) (pset j)) → (∀ i, (pset i).Prime) →
      (∀ i, pset i < 2 ^ ℓ) → N ^ m ≤ ∏ i, pset i → modDev N (∏ i, pset i) 0 * 2 ^ f < N →
      ∀ (j : Fin numP) (k : ℕ), k < m →
        Nat.Coprime (residueConst g N (pset j) e k) (pset j)) :
    ∃ (numP : Nat) (P : Nat → Nat) (ainvss : Nat → Nat → Nat),
      ((modDev N (g ^ e % N)
          (gidney_target_val (accBits + 1)
              (Gate.applyNat
                (gidney25ApproxModexp P ainvss numP w bits numWin g N e m accBits
                  (N / 2 ^ t) ((truncSteps P numP N bits t).filter (fun s => s.2.2 != 0)))
                (gidney25Input accBits w bits numWin 0)) * 2 ^ t) : ℚ)) / N
        ≤ 2 * (numP * bits : ℚ) / 2 ^ f :=
  gidney25TruncModexp_normalized_bound_of_assumption w bits numWin g N e m accBits t f ℓ
    hw hbits haccBits hQfit hNge hm he htf hℓbits hassume
    (fun numP pset hcop hprime hbit hprod hdev =>
      rnsInverseTable_htable g N e m numP pset hprime
        (hcopr numP pset hcop hprime hbit hprod hdev))

/-! ## Committed non-vacuity (concrete prime + residue, checked by `decide`). -/

/-- The Fermat inverse of `3` mod `7` is `5` — checked by kernel `decide`. -/
example : natInvModP 3 7 = 5 := by decide

/-- The Fermat inverse genuinely inverts `3` mod `7`. -/
example : (3 : Nat) * natInvModP 3 7 % 7 = 1 := by decide

/-- On an ACTUAL residue constant `residueConst 2 15 7 1 0` (a unit mod `7`), the constructed inverse
    checks by `decide`. -/
example : residueConst 2 15 7 1 0 * natInvModP (residueConst 2 15 7 1 0) 7 % 7 = 1 := by decide

/-- The residue constant is coprime to its prime — the side-condition `hcopr` demands, `decide`-checked. -/
example : Nat.Coprime (residueConst 2 15 7 1 0) 7 := by decide

/-- The generic `htable` discharge is non-vacuous: at `numP = 1`, `pset = ![7]`, `g=2, N=15, e=1, m=1`
    the residues are units, so `rnsInverseTable_htable` yields the inverse table with all hypotheses
    discharged by `decide`. -/
example : ∃ ainvss : Nat → Nat → Nat, ∀ j : Fin 1, ∀ k, k < 1 →
    ainvss j.val k < (![7] : Fin 1 → Nat) j ∧
    residueConst 2 15 ((![7] : Fin 1 → Nat) j) 1 k * ainvss j.val k % ((![7] : Fin 1 → Nat) j) = 1 :=
  rnsInverseTable_htable 2 15 1 1 1 ![7] (by decide) (by decide)

#verify_clean natInvModP_spec
#verify_clean rnsInverseTable_htable
#verify_clean gidney25TruncModexp_normalized_bound_of_assumption_of_residueCoprime

end FormalRV.CFS

#verify_clean FormalRV.CFS.natInvModP_lt
#verify_clean FormalRV.CFS.natInvModP_mul
