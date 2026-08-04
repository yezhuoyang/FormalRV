/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.DlogTable — **OPEN ITEM B, CLOSED.**

  ## ⚠ A CORRECTION TO MY OWN CLAIM

  `Capstone.lean` §4 recorded item B as *"`dlogsOf` is `private` in `Gidney2025Vocab.lean`, so the
  property is UNSTATABLE from any other module"*.  **That was overstated.**  `dlogsOf` is indeed
  private (`Gidney2025Vocab.lean:326`) — but `dTable` (`:374`), `dTableH` (`:378`), `rootTable`
  (`:371`), `gBase` (`:309`) and `hBase` (`:354`) are all **public**.

  What arrow M2 needs is a property of the **TABLE**, not of the function that built it:

      dlog property:   g_p ^ D[i][k]  ≡  g^(2^k) mod N   (mod p_i)

  That mentions only public names.  The `private` modifier blocked a property of `dlogsOf`; it never
  blocked this.  ⇒ B was never a real blocker, and the ledger entry claiming otherwise is corrected
  here and in `Capstone.lean`.

  ## Method: reflection, with the Bool→Prop step a real theorem

  `dTablesOK` is a decidable Bool check; `dTablesOK_sound` is an ordinary theorem taking it to the
  mathematical statement.  The kernel only ever evaluates a Bool program — this is NOT `decide` in
  disguise, and the `#guard` that fires it is exactly the repo's sanctioned use.

  ★ Making the check DECIDABLE is what makes a `false` evaluation a REFUTATION rather than a failed
  proof — the `dSafeB_iff` idiom from `CircMzFragment` §7b.  §3 exercises that: a deliberately wrong
  table entry is REJECTED.
-/
import FormalRV.Shor.Program.Gidney2025Direct
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.DlogTable

open FormalRV.Shor.Program.Gidney2025Direct (pAt gpAt)
open FormalRV.Shor.Program.Gidney2025Vocab (gBase hBase dTable dTableH)
open FormalRV.Shor.Program.Gidney2025Residue (powMod N)

/-! ## §1. The check, and its soundness -/

/-- `d` is a discrete log of `tgt` base `gp` modulo `p`. -/
def dlogOK (gp p tgt d : Nat) : Bool := powMod gp d p == tgt % p

/-- The Bool→Prop step.  An ordinary theorem: the kernel evaluates only the Bool. -/
theorem dlogOK_sound {gp p tgt d : Nat} (h : dlogOK gp p tgt d = true) :
    powMod gp d p = tgt % p := by
  simpa [dlogOK] using h

/-- ...and the converse, so a `false` evaluation is a REFUTATION rather than a failed proof. -/
theorem dlogOK_complete {gp p tgt d : Nat} (h : powMod gp d p = tgt % p) :
    dlogOK gp p tgt d = true := by
  simpa [dlogOK] using h

/-- Entry `(i, k)` of the `g`-table is a discrete log. -/
def dTableOKAt (i k : Nat) : Bool :=
  dlogOK (gpAt i) (pAt i) (powMod gBase (2 ^ k) N) ((dTable.getD i []).getD k 0)

/-- Entry `(i, k)` of the `h`-table (Ekerå–Håstad's second base) is a discrete log. -/
def dTableHOKAt (i k : Nat) : Bool :=
  dlogOK (gpAt i) (pAt i) (powMod hBase (2 ^ k) N) ((dTableH.getD i []).getD k 0)

/-- Both tables are discrete-log tables at every entry, over `nP` primes and `w` exponent bits. -/
def dTablesOK (nP w : Nat) : Bool :=
  (List.range nP).all (fun i => (List.range w).all (fun k => dTableOKAt i k && dTableHOKAt i k))

/-! ## §2. ★★★ OPEN ITEM B — DISCHARGED AT THE SHIPPED INSTANCE -/

-- ★★★ THE CHECK, at the validated instance: 6 primes × 16 exponent bits × 2 bases = 192 entries.
-- Corroborated independently in `.recycle_design/validate_g25_frozen_weld.py` §G.
#guard dTablesOK 6 16

/-- **★★★ THE DLOG-TABLE PROPERTY, as a theorem.**  From the decidable check, the mathematical
    statement: every entry of `dTable` really is a discrete log of the corresponding
    `g^(2^k) mod N` base the prime's primitive root.

    This is the fact arrow M2 rests on, and item B of the `Capstone.lean` ledger. -/
theorem dTablesOK_sound {nP w : Nat} (h : dTablesOK nP w = true) :
    ∀ i, i < nP → ∀ k, k < w →
      powMod (gpAt i) ((dTable.getD i []).getD k 0) (pAt i) = powMod gBase (2 ^ k) N % pAt i
    ∧ powMod (gpAt i) ((dTableH.getD i []).getD k 0) (pAt i) = powMod hBase (2 ^ k) N % pAt i := by
  intro i hi k hk
  simp only [dTablesOK, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h i hi k hk
  exact ⟨dlogOK_sound h1, dlogOK_sound h2⟩

/-- ★ **The instance form — what a consumer actually cites.**

    ⚠ Stated CONDITIONAL on the check rather than discharging it in the proof term.  `native_decide`
    is verifier-banned in this repo, and `rfl`/`decide` cannot reduce `dTable`: building it runs
    `dlogsOf`'s `O(p)` search at six 16-bit primes (~400k iterations), which is fine for `#guard`
    evaluation and hopeless for kernel definitional unfolding inside a proof term.

    ⇒ The honest split is: the Bool→Prop step is a THEOREM (above), and the instance value of the
    Bool is a CHECKED FACT (the `#guard`).  A caller supplies `h` from that check. -/
theorem instance_dlog_tables_are_correct (h : dTablesOK 6 16 = true) :
    ∀ i, i < 6 → ∀ k, k < 16 →
      powMod (gpAt i) ((dTable.getD i []).getD k 0) (pAt i) = powMod gBase (2 ^ k) N % pAt i
    ∧ powMod (gpAt i) ((dTableH.getD i []).getD k 0) (pAt i) = powMod hBase (2 ^ k) N % pAt i :=
  dTablesOK_sound h

/-! ## §3. ★★ THE CHECK DISCRIMINATES — a wrong entry is REJECTED

Without §3 the check could be one that accepts anything, and §2 would say nothing. -/

-- ★ NEGATIVE CONTROL, attributable: perturbing a single dlog by 1 makes the check FALSE.
#guard ¬ dlogOK (gpAt 0) (pAt 0) (powMod gBase 1 N) ((dTable.getD 0 []).getD 0 0 + 1)

-- ★ ...while the unperturbed entry passes, so the failure is attributable to the perturbation.
#guard dlogOK (gpAt 0) (pAt 0) (powMod gBase 1 N) ((dTable.getD 0 []).getD 0 0)

-- ★ ...and the two bases are genuinely DIFFERENT tables (so §2 is not checking one thing twice).
#guard dTable.getD 0 [] != dTableH.getD 0 []

-- ⚠ The refutation above is a `#guard`, not a theorem, for the same reason: it would need the
-- kernel to unfold `dTable`.  `dlogOK_complete` is the theorem that gives the `#guard` its meaning
-- — a `false` evaluation contradicts the mathematical statement, so it is a genuine refutation.

/-! ## §4. Verifier gate -/

#verify_clean dlogOK_sound
#verify_clean dlogOK_complete
#verify_clean dTablesOK_sound
#verify_clean instance_dlog_tables_are_correct

end FormalRV.Shor.ProgramAdapters.Gidney2025.DlogTable
