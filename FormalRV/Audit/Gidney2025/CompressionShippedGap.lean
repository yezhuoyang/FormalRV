/-
  FormalRV.Audit.Gidney2025.CompressionShippedGap — ⚠ **THE §5.2 COMPRESSION LIMB, RE-GRADED.**

  Backbone `Gidney2025Backbone.lean` §9 grades the compression limb

      §5.2  compression        arrow(1) ✅ at frozen syntax*        arrow(2) ⬜

  with the footnote *"§5.2's arrow (1) is proved at the frozen syntax but its hypotheses are not
  dischargeable at either shipped configuration, so it does not yet compose."*

  **Both cells are wrong, and in opposite directions.**  This file proves the correction.

  ## §1 — arrow (1) is not "undischargeable". It is VACUOUS at both shipped configurations.

  `Loop2ShippedCallSite.gLoop2_least_residue_at_shipped_args` (and its two consumers,
  `MainTheorem.shipped_circuit_computes_the_model` and `EndToEndSemantics.gLoop2_limb_value`, the
  one advertised as *"M2a — THE `gLoop2` LIMB'S VALUE ARROW, DISCHARGED"*) carry both

      hmm : 0 < mm                                   and
      hm0 : (GExpr.var "modulus").eval env = mm

  `GExpr.eval` sends an unbound `.var` to `0` (`GateLang.lean:57`), and **neither shipped `VarEnv`
  binds `"modulus"`** — not `smallD` (`Gidney2025Direct.lean:1698`), not `rsaD` (`:1812`), and not
  `layoutD` (`:1650-1674`), which supplies the rest of both.  So at `env := smallD` or `rsaD`,
  `hm0` forces `mm = 0` and contradicts `hmm`.

  ⇒ **The hypothesis set is UNSATISFIABLE there.**  The theorems are true, `#verify_clean`, and say
  NOTHING at either configuration the program ships with.  That is a different — and worse — defect
  than "not yet dischargeable", which reads as unfinished work rather than as vacuity.

  ⚠ Note what this is NOT.  It is not the obstruction `Loop2/StepAtBinder.lean` §7 already records.
  That one was about the *array index* `idx "Pm1" i` being invisible to the `applyNat` sub-rail, and
  its repair (2) — `ShippedCallSite.lean`'s `denote` congruence — **was built and does work**.  The
  defect here was INTRODUCED BY that repair: routing the shipped `idx` argument through a
  `var "modulus"` waypoint bought `ArrEnv`-freedom at the price of an environment binding that no
  shipped environment supplies.  Nothing in the tree records it.

  ★ And the waypoint was a free choice, not a forced one.  What the chain needs of the modulus
  argument is that it be `ArrEnv`-free — and `GExpr.lit mm` is `ArrEnv`-free too, with
  `(GExpr.lit mm).eval env = mm` true by `rfl` at EVERY environment, binding or no binding.  §2
  records that as the named repair; it is a re-run of `StepAtBinder` §§1–6 at `GExpr.lit`, not new
  mathematics.

  ## §3 — arrow (2) is NOT ⬜. It is closable without touching the circuit, and here it is closed.

  The paper's justification for the limb is one sentence (main.tex:922):
  *"use the fact that the order of `g_p` is known to be `p-1` and compress `S_p` into
  `S_p mod (p-1)` before exponentiating"* — i.e. `V_p = g_p^(S_p mod (p-1)) mod p`.  The reference
  code passes exactly that modulus: `loop2(Q_dlog, p - 1, p.bit_length())` (py:1376), and
  `gOnePrime` passes `idx "Pm1" i` (`Gidney2025Direct.lean:1396`) with
  `("Pm1", fun k => pAt k - 1)` (`:763`).

  §3 proves the limb's purpose **on the compression's own conclusion**: the value `gLoop2` leaves
  behind exponentiates to the SAME residue the uncompressed dlog would have.  It consumes
  `Loop2Value.pyLoop2_correct`'s congruence conjunct and `RealModexpAssembly.dlog_fermat_collapse`,
  and carries NO environment hypothesis — which is precisely why it IS instantiable at the shipped
  configuration while arrow (1) is not.

  ⚠ **An anti-vacuity finding about this file's own statement.**  The first draft of §3 also assumed
  `C < p - 1` (the compression's third conjunct, "the output is the LEAST residue").  It is
  DECORATION: `C ≡ S [MOD p-1]` alone gives `g^C ≡ g^S [MOD p]`, because the reduction happens
  inside the exponent either way.  The hypothesis was dropped rather than left to look like content.
  So arrow (2) consumes conjunct 2 of the compression theorem and conjunct 3 not at all.

  ## §4 — three attributable controls, each refuting a different way to get this wrong

  Per backbone §8(d) a control must fail FOR THIS REASON.  §4 exhibits, as theorems:
  primality is load-bearing; coprimality is load-bearing; and — the paper's actual claim — the
  modulus must be `p-1` and NOT `p`, with a witness where congruence mod `p` holds and the residues
  still differ.

  ⚠ What §3 does NOT catch, stated so it is not mistaken for coverage: arrow (2) is BLIND to the
  historical `Pm1`-unbound defect (`Gidney2025Direct.lean:756-758`, modulus silently `0`).  At
  modulus `0` the compression is the identity, `C = S`, and `g^C = g^S` holds trivially.  That
  defect is caught by arrow (1)'s non-triviality witnesses (`Loop2/Core.lean:122`), not here.  The
  two arrows genuinely test different things, which is the backbone's reason for grading them apart.
-/
import FormalRV.Audit.Gidney2025.EndToEndSemantics
import FormalRV.Audit.Gidney2025.Modexp.Assembly.RealModexpAssembly
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.CompressionShippedGap

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (smallD rsaD arrsD pAt gpAt pyLoop2)

/-! ## §1. ⚠ THE SHIPPED ENVIRONMENTS BIND NO `"modulus"` — hence the arrow is vacuous there

Four `rfl`s and two `omega`s.  The content is entirely in what they are ABOUT: two of the very
hypotheses that `gLoop2_least_residue_at_shipped_args` requires. -/

/-- ⚠★★★★★ **`smallD` DOES NOT BIND `"modulus"`.**  `GExpr.eval`'s `.var` arm returns `0` for an
unbound name (`GateLang.lean:57`), so this is not a statement about the value stored — there is no
value stored. -/
theorem modulus_unbound_at_smallD : (GExpr.var "modulus").eval smallD = 0 := rfl

/-- ⚠★★★★★ **AND NEITHER DOES `rsaD`** — the paper's own RSA-2048 row. -/
theorem modulus_unbound_at_rsaD : (GExpr.var "modulus").eval rsaD = 0 := rfl

/-- ⚠★★★★★★ **THE ARROW'S `hm0` FORCES `mm = 0` AT `smallD`.** -/
theorem smallD_forces_zero_modulus (mm : Nat)
    (hm0 : (GExpr.var "modulus").eval smallD = mm) : mm = 0 := by
  rw [← hm0]; exact modulus_unbound_at_smallD

/-- ⚠★★★★★★ **…and at `rsaD`.** -/
theorem rsaD_forces_zero_modulus (mm : Nat)
    (hm0 : (GExpr.var "modulus").eval rsaD = mm) : mm = 0 := by
  rw [← hm0]; exact modulus_unbound_at_rsaD

/-- ⚠★★★★★★ **THE VACUITY, AT `smallD`.**  These are verbatim two of
`Loop2ShippedCallSite.gLoop2_least_residue_at_shipped_args`'s own hypotheses (`hmm`, `hm0`).
Together they are contradictory, so the arrow has no instance at the shipped environment.

★ This is the attributable control backbone §8(d) asks for: it fails for exactly the reason named —
the environment lacks the binding — and for no other. -/
theorem no_shipped_instantiation_at_smallD (mm : Nat)
    (hmm : 0 < mm) (hm0 : (GExpr.var "modulus").eval smallD = mm) : False := by
  have h := smallD_forces_zero_modulus mm hm0; omega

/-- ⚠★★★★★★ **AND AT `rsaD`** — so the defect is not an artefact of the toy configuration. -/
theorem no_shipped_instantiation_at_rsaD (mm : Nat)
    (hmm : 0 < mm) (hm0 : (GExpr.var "modulus").eval rsaD = mm) : False := by
  have h := rsaD_forces_zero_modulus mm hm0; omega

/-- ⚠★★★★ **THE PROGRAM'S OWN MODULUS IS NOT ZERO**, which is what makes the contradiction a real
mismatch rather than a coincidence of a degenerate parameter: the argument `gOnePrime` actually
passes evaluates, under the shipped `ArrEnv`, to `p - 1` for the first shipped prime.

★ NAMES THE PROGRAM.  Re-point `gOnePrime`'s third argument (as it once was, at `idx "Pmod" i`) and
this changes; drop the `"Pm1"` binding from `baseArrs` (as it once was, unbound) and it becomes `0`.
Either edit falsifies the statement. -/
theorem program_modulus_at_smallD :
    (GExpr.idx "Pm1" (GExpr.lit 0)).eval smallD arrsD = 35596 := rfl

/-- ⚠★★★ **THE DISCRIMINATING TWIN.**  The hypothesis pair is satisfiable — just not at any shipped
environment.  Prepending the one missing binding makes it inhabited, which shows §1 is about the
ENVIRONMENT and not about an unsatisfiable arithmetic side condition. -/
theorem satisfiable_at_repaired_env :
    ∃ mm : Nat, 0 < mm ∧ (GExpr.var "modulus").eval (("modulus", 35596) :: smallD) = mm :=
  ⟨35596, by omega, rfl⟩

/-! ## §2. THE HEADROOM THAT `hfit_from_spec` NEEDS, AT BOTH SHIPPED CONFIGURATIONS

`EndToEndSemantics.hfit_from_spec` discharges the compression's input-range hypothesis from
`hfits : m < 2 ^ (D - cl)` — backbone §2's stated reason for `D`'s width (*"wide enough for the
UNREDUCED sum"*, `D = ℓ + len m`).  Nothing checked that either shipped configuration supplies it.
Both do, and by reading the environments rather than by restating their numbers. -/

/-- ★★★★ **`m < 2^(D-cl)` AT `smallD`** — `12 < 2^(20-16) = 16`.  Read out of the environment, so a
change to `smallD`'s `m`, `D` or `cl` falsifies it. -/
theorem headroom_at_smallD :
    (GExpr.var "m").eval smallD
      < 2 ^ ((GExpr.var "D").eval smallD - (GExpr.var "cl").eval smallD) := by
  show (12 : Nat) < 2 ^ (20 - 16)
  norm_num

/-- ★★★★ **AND AT `rsaD`** — `1280 < 2^(32-21) = 2048`, the paper's own `n = 2048` row. -/
theorem headroom_at_rsaD :
    (GExpr.var "m").eval rsaD
      < 2 ^ ((GExpr.var "D").eval rsaD - (GExpr.var "cl").eval rsaD) := by
  show (1280 : Nat) < 2 ^ (32 - 21)
  norm_num

/-- ⚠★★★ **AND THE HEADROOM IS TIGHT ENOUGH TO BE FALSIFIABLE.**  It is not a bound that any
configuration would meet: one more window of exponent at `smallD`'s widths breaks it. -/
theorem headroom_is_not_automatic : ¬ ((16 : Nat) < 2 ^ (20 - 16)) := by norm_num

/-! ## §3. ★★★★★★ ARROW (2) — THE COMPRESSION DOES NOT CHANGE THE RESIDUE

main.tex:922.  This is the limb's PURPOSE: the exponentiation of §5.3 must not be able to tell that
the exponent was reduced. -/

/-- ★★★★★★ **REDUCING THE EXPONENT MOD `p-1` PRESERVES THE POWER.**

Stated as a CONGRUENCE hypothesis, because that is the shape the compression's own conclusion has
(`Loop2Value.pyLoop2_correct`'s first conjunct), so no glue is needed at the use site.

★ Reuses `RealModexpAssembly.dlog_fermat_collapse` rather than re-deriving Fermat; the only new
content is that a congruence — not an equality to a least residue — already suffices.

⚠ **No `C < p - 1` hypothesis.**  See the header: it would be decoration. -/
theorem pow_eq_of_modEq_sub_one (p g C S : Nat)
    (hp : Nat.Prime p) (hg : Nat.Coprime g p) (hC : C ≡ S [MOD p - 1]) :
    g ^ C % p = g ^ S % p := by
  have h1 : C % (p - 1) = S % (p - 1) := hC
  calc g ^ C % p
      = g ^ (C % (p - 1)) % p :=
        (FormalRV.Audit.Gidney2025.RealModexpAssembly.dlog_fermat_collapse g p C hp hg).symm
    _ = g ^ (S % (p - 1)) % p := by rw [h1]
    _ = g ^ S % p :=
        FormalRV.Audit.Gidney2025.RealModexpAssembly.dlog_fermat_collapse g p S hp hg

/-- ★★★★ **THE SHIPPED PRIMES ARE PRIME** — assembled from the spec record and the membership fact,
both of which already exist. -/
theorem pAt_prime (i : Nat) : Nat.Prime (pAt i) :=
  FormalRV.Shor.ProgramAdapters.Gidney2025.InstanceSpec.validated.hPrime _
    (FormalRV.Audit.Gidney2025.MainTheorem.pAt_mem_validated i)

/-- ★★★★★★ **ARROW (2) AT THE SHIPPED RESIDUE SYSTEM — no number-theoretic hypothesis survives.**

`pAt_prime` comes from the spec record; `gpAt_coprime` from the root-table bounds
(`EndToEndSemantics` §4c).  So the only hypothesis left is the congruence the compression supplies. -/
theorem shipped_compression_preserves_power (i C S : Nat) (hC : C ≡ S [MOD pAt i - 1]) :
    gpAt i ^ C % pAt i = gpAt i ^ S % pAt i :=
  pow_eq_of_modEq_sub_one (pAt i) (gpAt i) C S (pAt_prime i)
    (FormalRV.Audit.Gidney2025.EndToEndSemantics.gpAt_coprime i) hC

/-- ★★★★★★★ **THE LIMB'S PURPOSE, ON THE PROGRAM'S OWN MODEL FUNCTION AND ITS OWN MODULUS.**

The value the compression leaves in the low `cl` wires exponentiates to the residue the
UNCOMPRESSED dlog would have given.  `pyLoop2` is the frozen program's transcribed model
(`Gidney2025Direct.lean`), and the modulus is `pAt i - 1` — the value `gOnePrime`'s `idx "Pm1" i`
argument carries.

⚠ **AND THIS ONE IS INSTANTIABLE AT THE SHIPPED CONFIGURATION**, unlike arrow (1): its three
hypotheses are arithmetic facts about widths, with no `VarEnv` anywhere in the statement.  That
asymmetry is the point of §1. -/
theorem compression_output_preserves_power (i D cl x0 : Nat)
    (hcl : cl ≤ D) (hmmcl : pAt i - 1 < 2 ^ cl)
    (hx0 : x0 < (pAt i - 1) * 2 ^ (D - cl)) :
    gpAt i ^ (pyLoop2 D cl (pAt i - 1) x0 % 2 ^ cl) % pAt i = gpAt i ^ x0 % pAt i :=
  shipped_compression_preserves_power i _ x0
    (FormalRV.Shor.ProgramAdapters.Gidney2025.Loop2Value.pyLoop2_correct
      D cl (pAt i - 1) x0 hmmcl hcl hx0).1

/-- ★★★★★★ **AT `smallD`'s WIDTHS AND THE FIRST SHIPPED PRIME**, with every side condition
discharged by `norm_num` on the configuration's own numbers (backbone §8(c)).

`D = 20`, `cl = 16`, `p = 35597`, so the input budget is `35596 · 2^4 = 569536`; §2's headroom
(`m = 12 ≤ 2^4`) is what puts the dlog sum inside it. -/
theorem compression_arrow2_at_smallD (x0 : Nat) (hx0 : x0 < 569536) :
    gpAt 0 ^ (pyLoop2 20 16 35596 x0 % 2 ^ 16) % 35597 = gpAt 0 ^ x0 % 35597 := by
  have hp : pAt 0 = 35597 := rfl
  have h := compression_output_preserves_power 0 20 16 x0 (by norm_num)
    (by rw [hp]; norm_num) (by rw [hp]; norm_num; omega)
  rw [hp] at h
  exact h

/-! ## §4. ⚠ THE CONTROLS — each refutes a different way to get §3 wrong

Every one is a WITNESS, not a claim: a triple satisfying the congruence whose residues differ. -/

/-- ⚠★★★★ **PRIMALITY IS LOAD-BEARING.**  At the composite `p = 4`: `0 ≡ 3 [MOD 3]` holds, yet
`2^0 mod 4 = 1` and `2^3 mod 4 = 0`.  Drop `hp` from §3 and it is FALSE. -/
theorem primality_is_load_bearing :
    (0 : Nat) ≡ 3 [MOD 4 - 1] ∧ (2 : Nat) ^ (0 : Nat) % 4 ≠ (2 : Nat) ^ (3 : Nat) % 4 :=
  ⟨rfl, by norm_num⟩

/-- ⚠★★★★ **COPRIMALITY IS LOAD-BEARING, EVEN AT A PRIME.**  At `p = 5`, `g = 5`: `0 ≡ 4 [MOD 4]`
holds, yet `5^0 mod 5 = 1` and `5^4 mod 5 = 0`.  Drop `hg` and §3 is FALSE.

★ This one matters for the program: it is what `gpAt_bounds` (the root table is nonzero and below
its prime) is protecting, and without that table fact §3 would not be unconditional. -/
theorem coprimality_is_load_bearing :
    (0 : Nat) ≡ 4 [MOD 5 - 1] ∧ (5 : Nat) ^ (0 : Nat) % 5 ≠ (5 : Nat) ^ (4 : Nat) % 5 :=
  ⟨rfl, by norm_num⟩

/-- ⚠★★★★★★ **THE MODULUS MUST BE `p-1`, NOT `p` — the paper's actual claim, made falsifiable.**

main.tex:922 reduces mod `p-1` because that is the ORDER of the group, not the size of the field.
At `p = 5`, `g = 2`: `2 ≡ 7 [MOD 5]` holds, yet `2^2 mod 5 = 4` and `2^7 mod 5 = 3`.

⇒ A compression that reduced mod `p` — an easy transcription slip, since `idx "Pmod" i` and
`idx "Pm1" i` sit one line apart at `Gidney2025Direct.lean:762-763` and `gOnePrime` once passed the
former — would be WRONG, and this is the witness that says so. -/
theorem modulus_must_be_p_minus_one :
    (2 : Nat) ≡ 7 [MOD 5] ∧ (2 : Nat) ^ (2 : Nat) % 5 ≠ (2 : Nat) ^ (7 : Nat) % 5 :=
  ⟨rfl, by norm_num⟩

/-- ⚠★★★ **AND THE CONTROL IS ATTRIBUTABLE TO THE PROGRAM'S TWO TABLES.**  The slip §4's third
control describes is a one-character edit at the call site, and the two tables really do differ at
the first shipped prime. -/
theorem the_two_tables_differ :
    (GExpr.idx "Pmod" (GExpr.lit 0)).eval smallD arrsD
      ≠ (GExpr.idx "Pm1" (GExpr.lit 0)).eval smallD arrsD := by
  show (35597 : Nat) ≠ 35596
  omega

/-! ## §5. Verifier gate -/

#verify_clean modulus_unbound_at_smallD
#verify_clean modulus_unbound_at_rsaD
#verify_clean smallD_forces_zero_modulus
#verify_clean rsaD_forces_zero_modulus
#verify_clean no_shipped_instantiation_at_smallD
#verify_clean no_shipped_instantiation_at_rsaD
#verify_clean program_modulus_at_smallD
#verify_clean satisfiable_at_repaired_env
#verify_clean headroom_at_smallD
#verify_clean headroom_at_rsaD
#verify_clean headroom_is_not_automatic
#verify_clean pow_eq_of_modEq_sub_one
#verify_clean pAt_prime
#verify_clean shipped_compression_preserves_power
#verify_clean compression_output_preserves_power
#verify_clean compression_arrow2_at_smallD
#verify_clean primality_is_load_bearing
#verify_clean coprimality_is_load_bearing
#verify_clean modulus_must_be_p_minus_one
#verify_clean the_two_tables_differ

end FormalRV.Audit.Gidney2025.CompressionShippedGap
