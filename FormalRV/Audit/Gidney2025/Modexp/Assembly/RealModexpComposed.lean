/-
  FormalRV.Audit.Gidney2025.RealModexpComposed
  ==============================================================================
  THE COMPOSED PER-SHOT GIDNEY-2025 MODEXP, and its Toffoli count.

  `RealModexpCircuit.lean` builds the paper's eight per-row `EGate` bodies out of the
  paper's real gadgets and proves a `tcount_*` theorem for each row.  Until 2026-07-25
  nothing sequenced those rows: `gidney2025RealModexp` was named in eight docstrings
  across the repo — including as "the repo's OWN paper-faithful object" whose count is
  "PROVEN … at 736656750" — but had no `def` anywhere, and every occurrence of that
  numeral sat inside a comment.  This module supplies the missing composition and turns
  the quoted numbers into theorems.

  ## Why this is a separate module

  `RealModexpCircuit` already elaborates close to the 8 GB per-process cap that
  `lakefile.toml` sets (`moreLeanArgs = ["-M", "8000"]`).  Adding the composition there
  made the KERNEL exceed its memory budget while checking the declaration.  A sibling
  module gets its own budget and imports the row theorems as opaque facts, so nothing is
  re-elaborated.

  ## Honest scope

  This is a RESOURCE result and nothing more.  The rows counted here are NOT the terms the
  Gidney-2025 value proofs are about — the arithmetic is proved for the `*Contig*` chain
  (`Modexp/Loop1/RealModexpLoop1Contig.lean`, `Loop4/RealModexpLoop4Contig.lean`,
  `Unloop/*`), whose objects (`contigWindowAddStep`, `rowLoop4Contig`, …) are different
  terms with a different parameterization, and no bridge theorem relates the two families.
  So `gidney2025RealModexp` carries the paper's COUNT; it is not proven to compute anything.
  Do not read these theorems as "the paper is implemented".

  No `sorry`, no `native_decide`, no new `axiom`, no new resource counter.
-/
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpCircuit
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.Gidney2025.RealModexpComposed

open FormalRV.Framework
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.WindowedComposed
open FormalRV.Audit.Gidney2025.ToffoliReproduction
open FormalRV.Audit.Gidney2025.RealModexpCircuit

noncomputable section

/-- **★ The composed per-shot Gidney-2025 modular exponentiation.**

    The paper's EIGHT rows (`main.tex` tbl:subroutine-tallies) in the schedule order of
    `detailed_example_code.py::approx_modexp` — the per-prime body
    `loop1 ; loop2 ; loop3 ; loop4 ; unloop3 ; unloop2`, with loop3 split into its startup
    lookup (the `lookup3c` shortcut, py:180-184) and its body, and unloop3 split into its
    body and its cleanup — with per-window RNS parameterization (`Tfam k`, `Pf k`, `Cf k`). -/
def gidney2025RealModexp (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) : EGate :=
  seqAll [ rowLoop1 Tfam, rowLoop2, rowLoop3Startup Tfam, rowLoop3Body Tfam,
           rowLoop4 Tfam Pf Cf, rowUnloop3Body Tfam Pf Cf, rowUnloop3Cleanup, rowUnloop2 ]

/-- **The generic 8-fold `seqAll` count law**, over OPAQUE gates.

    Stating it over variables is load-bearing, not stylistic: if the rows appear here as
    concrete terms, `simp`'s matching whnf's them, delta-unfolds `rowLoop1` into
    `seqAll (List.range 4630960 |>.map …)`, and the kernel dies trying to reduce that list.
    With variables there is nothing to unfold, and the instantiation below is free. -/
theorem tcount_seqAll_eight (a b c d e f g h : EGate) :
    EGate.tcount (seqAll [a, b, c, d, e, f, g, h])
      = EGate.tcount a + EGate.tcount b + EGate.tcount c + EGate.tcount d
        + EGate.tcount e + EGate.tcount f + EGate.tcount g + EGate.tcount h := by
  simp [seqAll, EGate.tcount, Gate.tcount]

/-- **STRUCTURAL step** — the composed object's T-count is the SUM of its eight rows'. -/
theorem tcount_gidney2025RealModexp_split (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) :
    EGate.tcount (gidney2025RealModexp Tfam Pf Cf)
      = EGate.tcount (rowLoop1 Tfam) + EGate.tcount rowLoop2
        + EGate.tcount (rowLoop3Startup Tfam) + EGate.tcount (rowLoop3Body Tfam)
        + EGate.tcount (rowLoop4 Tfam Pf Cf) + EGate.tcount (rowUnloop3Body Tfam Pf Cf)
        + EGate.tcount rowUnloop3Cleanup + EGate.tcount rowUnloop2 :=
  tcount_seqAll_eight _ _ _ _ _ _ _ _

/-- **ARITHMETIC step** — the eight proven row counts sum to `5156597250` T gates. -/
theorem tcount_gidney2025RealModexp (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) :
    EGate.tcount (gidney2025RealModexp Tfam Pf Cf) = 5156597250 := by
  rw [tcount_gidney2025RealModexp_split, tcount_rowLoop1, tcount_rowLoop2,
    tcount_rowLoop3Startup, tcount_rowLoop3Body, tcount_rowLoop4,
    tcount_rowUnloop3Body, tcount_rowUnloop3Cleanup, tcount_rowUnloop2]
  norm_num [loop4Pairs, addCost, addCostPlain, lookupCost, phaseupCost,
    rsa2048_P_actual, rsa2048_ell, rsa2048_w1, rsa2048_w3, rsa2048_w4, rsa2048_f,
    rsa2048_m, rsa2048_lenm, rsa2048_W1, rsa2048_W3, rsa2048_W4]

/-- **★ THE PER-SHOT TOFFOLI COUNT, PROVED ON THE OBJECT ITSELF: 736,656,750.**
    `EGate.toffoli` is `tcount / 7`, and `5156597250 = 7 * 736656750` exactly. -/
theorem toffoli_gidney2025RealModexp (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) :
    EGate.toffoli (gidney2025RealModexp Tfam Pf Cf) = 736656750 := by
  unfold EGate.toffoli
  rw [tcount_gidney2025RealModexp]

/-- The per-factoring headline `6,777,242,100` is the object's OWN per-shot count times the
    paper's expected shot count `E(shots) = 9.2 = 92/10`.  This is a MULTI-RUN expectation,
    not one circuit's `tcount`. -/
theorem gidney2025RealModexp_matches_headline (Tfam : Nat → Nat → Nat) (Pf Cf : Nat → Nat) :
    EGate.toffoli (gidney2025RealModexp Tfam Pf Cf) * 92 / 10 = 6777242100 := by
  rw [toffoli_gidney2025RealModexp]

end -- noncomputable section

#verify_clean FormalRV.Audit.Gidney2025.RealModexpComposed.tcount_gidney2025RealModexp_split
#verify_clean FormalRV.Audit.Gidney2025.RealModexpComposed.tcount_gidney2025RealModexp
#verify_clean FormalRV.Audit.Gidney2025.RealModexpComposed.toffoli_gidney2025RealModexp
#verify_clean FormalRV.Audit.Gidney2025.RealModexpComposed.gidney2025RealModexp_matches_headline

end FormalRV.Audit.Gidney2025.RealModexpComposed
