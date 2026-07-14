/-
  FormalRV.Shor.CFS.DlogValueHeart -- GAP-2 Milestone 1 for the Gidney 2025 (2505.15917) CFS
  formalization: the "dlog value heart".

  This is a STANDALONE modular-arithmetic lemma (no circuit).  It proves that the paper's
  discrete-log post-processing method (main.tex:884-926) reconstructs the SAME pseudo-residue
  that the GAP-1 bridge already consumes -- namely  modexpProd g N m e % pj , the product of the
  controlled multipliers  M_k = Mconst g N k = g^(2^k) mod N  reduced modulo a small prime  pj .

  It is the exact point where an earlier attempt failed: it keyed the discrete-log table to
  g^E  instead of to the mod-N-reduced multiplier  M_k .  Here the table contract  hD  is keyed
  to  Mconst g N k  (paper eq main.tex:890), which is precisely modexpProd's factor, so the
  reconstruction lands on  modexpProd g N m e % pj .

  The dlog table  D  is modeled as DATA with its defining contract (this is HONEST: the paper
  precomputes  D  classically -- main.tex:914 -- it is a constant table, NOT a quantum oracle).

  Proof spine (all pure modular arithmetic, carried out inside  ZMod pj ):
    1. Fermat:  gp^(pj-1) = 1  in  ZMod pj  (gp coprime to pj, pj prime).
    2. Compression:  gp^(S mod (pj-1)) = gp^S  (mod pj),  S = sum_{k<m} D k * bit e k .
    3.  gp^S = prod_{k<m} (gp^(D k))^(bit e k)  (power of a sum).
    4. Each  (gp^(D k))^(bit e k) = (Mconst g N k)^(bit e k)  (mod pj) by the table contract  hD .
    5.  prod_{k<m} (Mconst g N k)^(bit e k) = modexpProd g N m e  (helper modexpProd_eq_prod).

  A SATISFIABILITY WITNESS (dlog_table_exists, dlog_generator_exists) shows the contract is
  provably NOT vacuous: for a prime  pj , the units mod  pj  are cyclic, so a generator  gp
  exists, and every nonzero residue then has a discrete log -- exactly the data the table needs.

  This file is ASCII-only (no Unicode anywhere, including comments): the Lean-syntax tokens use
  the ASCII forms  forall / exists / fun / <-  and the ASCII names  Ne / Dvd.dvd / Units , so
  lean_verify does not hit the Windows charmap decode crash.
-/
import FormalRV.Shor.CFS.ResidueArith

namespace FormalRV.CFS

/-! ## The headline lemma: the dlog value heart.

    (Uses `modexpProd_eq_prod` from its canonical home `ResidueArith` to peel `modexpProd` to the
    explicit `Finset.range` product; previously this file carried a duplicate copy.)

    Given a classically precomputed table  D  satisfying the paper's contract
    gp^(D k) = Mconst g N k (mod pj)  for every window  k < m , the discrete-log reconstruction

        gp ^ ( (sum_{k<m} D k * bit e k) mod (pj - 1) )   (mod pj)

    equals the pseudo-residue  modexpProd g N m e (mod pj)  that the GAP-1 bridge consumes.

    The  mod (pj - 1)  in the exponent is the paper's compression to the group order (Fermat);
    the table being keyed to  Mconst  (the mod-N-reduced multiplier) is what makes the two sides
    coincide -- this is the fix for the earlier  g^E -keyed mistake. -/
theorem dlog_value_heart
    (g N pj m e gp : Nat) (D : Nat -> Nat)
    (hpj : Nat.Prime pj)
    (hgp : Nat.Coprime gp pj)
    (hD  : forall k, k < m -> gp ^ (D k) % pj = Mconst g N k % pj)
    : gp ^ ((Finset.range m).sum (fun k => D k * bit e k) % (pj - 1)) % pj
        = modexpProd g N m e % pj := by
  haveI : Fact (Nat.Prime pj) := Fact.mk hpj
  -- Step 1: Fermat -- gp^(pj-1) = 1 in ZMod pj (gp is nonzero because coprime to the prime pj).
  have hferm : (gp : ZMod pj) ^ (pj - 1) = 1 := by
    have hne : Ne (gp : ZMod pj) 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hgcd : Dvd.dvd pj (Nat.gcd gp pj) := Nat.dvd_gcd hdvd (dvd_refl pj)
      rw [Nat.Coprime] at hgp
      rw [hgp] at hgcd
      exact Nat.Prime.one_lt hpj |>.ne' (Nat.eq_one_of_dvd_one hgcd)
    exact ZMod.pow_card_sub_one_eq_one hne
  -- Peel modexpProd to the explicit product, then move the whole  % pj  equality into ZMod pj.
  rw [modexpProd_eq_prod]
  rw [<- ZMod.natCast_eq_natCast_iff']
  push_cast
  -- Step 2: compression -- drop the  mod (pj-1)  in the exponent using Fermat.
  rw [show (gp : ZMod pj) ^ ((Finset.range m).sum (fun k => D k * bit e k) % (pj - 1))
        = (gp : ZMod pj) ^ ((Finset.range m).sum (fun k => D k * bit e k)) by
        conv_rhs =>
          rw [<- Nat.div_add_mod ((Finset.range m).sum (fun k => D k * bit e k)) (pj - 1)]
        rw [pow_add, pow_mul, hferm, one_pow, one_mul]]
  -- Step 3: power of a sum -- gp^(sum ...) = prod gp^(D k * bit e k).
  rw [<- Finset.prod_pow_eq_pow_sum]
  -- Steps 4-5: per-window, gp^(D k * bit e k) = (Mconst g N k)^(bit e k) via the table contract.
  apply Finset.prod_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [pow_mul]
  congr 1
  have hk' := hD k hk
  rw [<- ZMod.natCast_eq_natCast_iff'] at hk'
  push_cast at hk'
  exact hk'

/-! ## Satisfiability witness: the table contract is not vacuous.

    The contract  hD  demands, for each window, a natural number  d = D k  with
    gp^d = Mconst g N k (mod pj).  We first show such a  d  EXISTS for any nonzero residue
    once  gp  generates the nonzero residues mod  pj  (a primitive root), and then that such a
    generating  gp  provably exists for any prime  pj  (the units mod a prime are cyclic).
    Together these mean a table  D  satisfying  hD  can always be produced. -/

/-- **Existence of a discrete log.**  If  gp  generates the nonzero residues mod the prime  pj
    (paper: gp is a primitive root), then any residue  M  with  M % pj != 0  has a discrete
    log  d  with  gp^d = M (mod pj).  This is exactly the per-entry obligation of the table. -/
theorem dlog_table_exists
    (pj gp M : Nat) (hpj : Nat.Prime pj)
    (hgen : forall y : ZMod pj, Ne y 0 -> exists n : Nat, (gp : ZMod pj) ^ n = y)
    (hM : Ne (M % pj) 0)
    : exists d : Nat, gp ^ d % pj = M % pj := by
  haveI : Fact (Nat.Prime pj) := Fact.mk hpj
  have hMne : Ne (M : ZMod pj) 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff (b := pj)]
    intro hdvd
    exact hM (Nat.dvd_iff_mod_eq_zero.mp hdvd)
  have hex := hgen (M : ZMod pj) hMne
  refine Exists.intro hex.choose ?_
  rw [<- ZMod.natCast_eq_natCast_iff']
  push_cast
  exact hex.choose_spec

/-- **A generating  gp  provably exists** for any prime  pj : the unit group  Units (ZMod pj)  is
    cyclic, so it has a generator  g , and (the group being finite) every nonzero residue is a
    NATURAL-number power of  g 's residue representative.  Hence the hypothesis  hgen  of
    dlog_table_exists is satisfiable, so the whole table contract is non-vacuous. -/
theorem dlog_generator_exists (pj : Nat) (hpj : Nat.Prime pj) :
    exists gp : Nat, forall y : ZMod pj, Ne y 0 -> exists n : Nat, (gp : ZMod pj) ^ n = y := by
  haveI : Fact (Nat.Prime pj) := Fact.mk hpj
  haveI : NeZero pj := NeZero.mk hpj.pos.ne'
  -- The unit group is cyclic; take a generator g.
  have hgexists := (inferInstance : IsCyclic (Units (ZMod pj))).exists_generator
  set g := hgexists.choose with hgdef
  have hg := hgexists.choose_spec
  refine Exists.intro ((g : ZMod pj).val) ?_
  intro y hy
  -- y is a unit (nonzero in a field); pull back the corresponding unit hu.unit.
  have hu : IsUnit y := Ne.isUnit hy
  have hueq : (hu.unit : ZMod pj) = y := IsUnit.unit_spec hu
  -- The unit is a power of g; finiteness turns zpowers into (Nat) powers.
  have hmem := hg hu.unit
  rw [<- mem_powers_iff_mem_zpowers] at hmem
  have hn := hmem.choose_spec
  simp only at hn
  refine Exists.intro hmem.choose ?_
  -- Push everything back to ZMod pj: the representative of g casts back to g.
  have hval : ((g : ZMod pj).val : ZMod pj) = (g : ZMod pj) := by
    simp [ZMod.natCast_val, ZMod.cast_id]
  rw [hval]
  have hcast : ((g ^ hmem.choose : Units (ZMod pj)) : ZMod pj)
             = ((hu.unit : Units (ZMod pj)) : ZMod pj) := by rw [hn]
  push_cast at hcast
  rw [hcast, hueq]

/-! ## Axiom audit: the headline lemma and its satisfiability witnesses are axiom-clean
    (subset of {propext, Classical.choice, Quot.sound}).  Enforced (build-failing) via #verify_clean. -/

#verify_clean dlog_value_heart
#verify_clean dlog_table_exists
#verify_clean dlog_generator_exists

/-! ## Committed non-vacuity witness (re-checked every build).

    g = 3, N = 5, prime pj = 7, generator gp = 3 (a primitive root mod 7), table D = [1, 4]
    (each D k a genuine dlog of Mconst 3 5 k mod 7), m = 2, e = 3.  The first example discharges
    ALL hypotheses concretely -- so the table contract hD is jointly satisfiable, NOT vacuous -- and
    yields the value-heart equality; the second pins both sides to the concrete value 5 (= 12 % 7). -/
example :
    (3 : Nat) ^ ((Finset.range 2).sum (fun k => (if k = 0 then 1 else 4) * bit 3 k) % (7 - 1)) % 7
      = modexpProd 3 5 2 3 % 7 :=
  dlog_value_heart 3 5 7 2 3 3 (fun k => if k = 0 then 1 else 4)
    (by norm_num) (by decide) (by intro k hk; interval_cases k <;> decide)

example : modexpProd 3 5 2 3 % 7 = 5 := by decide

end FormalRV.CFS
