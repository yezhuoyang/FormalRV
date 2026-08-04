#!/usr/bin/env python3
"""
GE2021 (Gidney-Ekera 2019/2021, arXiv:1905.09749) Toffoli-headline audit --
NUMERICAL PRE-VALIDATION for FormalRV/Audit/GidneyEkera2021/EHOracleResourceVectorAudit.lean.

Purpose: bind the RSA-2048 schedule into BOTH the repo's correctness-oracle Toffoli
formula and the paper's several Toffoli formulas, fix the inequality DIRECTION used in
the Lean audit, and flag any inconsistency between the paper's own formulas (a genuine
audit finding, reported rather than papered over).

Paper claims (main.tex line numbers):
  * abstract / table headline   : 0.3 n^3 + 0.0005 n^3 lg n Toffolis   (:78, :214)
  * Cuccaro n-bit adder         : 2 n Toffolis per addition            (:593)
  * Babbush QROM read lookup    : 2^(g_mul + g_exp) Toffolis           (:594)
  * measurement-based uncompute : 2 sqrt(2^(g_mul+g_exp)) (sqrt-cheap) (:595)
  * reference-impl leading term : (2 lenexp n)/(g_mul g_exp) (2n + 2^(g_mul+g_exp))  (:601)
  * with g = 1/2 lg n           : leading term 24 lenexp n^2 / lg^2 n  (:602)

Repo correctness oracle (EHOracleTCount, PROVEN closed form):
  toffoliCount = (nY+nX) * 2 * mulNumWin * (4 (wE+wM) 2^(wE+wM) + 2 bits)
  -- window count (nY+nX)*2*mulNumWin == 2 lenexp n / (wE wM) matches the paper,
  -- addition 2*bits == 2n matches Cuccaro,
  -- BUT lookup 4 (wE+wM) 2^(wE+wM) is a factor 4 (wE+wM) LARGER than Babbush 2^(wE+wM),
  --     AND both reads are charged at FULL cost (paper's 2nd read is sqrt-cheap).
"""
import math

n = 2048
lg = math.log2(n)                       # = 11 exactly for n=2048
lenexp = 2 * n                          # Shor/EH exponent-register length ~ 2n

print(f"n = {n},  lg n = {lg}")
print("=" * 72)

# ---- 1. The headline number the paper advertises -----------------------------
head_full = 0.3 * n**3 + 0.0005 * n**3 * lg
head_lead = 0.3 * n**3
print("PAPER HEADLINE")
print(f"  0.3 n^3            = {head_lead:.4e}   <- this is the advertised 2.58e9")
print(f"  0.3 n^3 + 5e-4...  = {head_full:.4e}")
assert abs(head_lead / 2.58e9 - 1) < 0.01, "0.3 n^3 must be ~2.58e9"
print("  => the '2.58e9' figure rides the 0.3 n^3 term (leading coefficient 0.3).")
print()

# ---- 2. The paper's OWN leading-term formula (:601-602) ----------------------
g = 0.5 * lg                            # g_mul = g_exp = 1/2 lg n
lookup_full = 2 ** (2 * g)              # 2^(g_mul+g_exp)
add = 2 * n
window_factor = (2 * lenexp * n) / (g * g)
lead_601 = window_factor * (add + lookup_full)          # both-reads-full? no: paper folds one read
lead_602 = 24 * lenexp * n**2 / lg**2                   # the g=1/2 lg n simplification
coeff_602 = lead_602 / n**3                             # coefficient of n^3
print("PAPER LEADING-TERM FORMULAS (lenexp = 2n)")
print(f"  (:601) (2 lenexp n/g^2)(2n + 2^2g) = {lead_601:.4e}")
print(f"  (:602) 24 lenexp n^2 / lg^2 n      = {lead_602:.4e}   coeff of n^3 = {coeff_602:.4f}")
print(f"  ratio  (:602 leading coeff)/(0.3 headline) = {coeff_602/0.3:.4f}")
print()

# ---- 3. GENUINE AUDIT FINDING: the paper's formulas are NOT face-value equal --
print("AUDIT FINDING -- paper-internal formula inconsistency:")
print(f"  * headline coefficient of n^3            : 0.300")
print(f"  * (:602) coefficient of n^3 (lenexp=2n)  : {coeff_602:.3f}")
print(f"  * headline is {0.3/coeff_602:.3f}x the (:602) leading term (i.e. SMALLER).")
print("  The gap is reconciled by TWO paper-stated optimizations NOT in the crude")
print("  (:602) formula:")
lookup_unc = 2 * math.sqrt(2 ** (2 * g))   # measurement-based uncompute (:595)
print(f"    (a) sqrt-cheap uncompute (:595): 2nd lookup costs 2 sqrt(2^2g) = {lookup_unc:.1f}")
print(f"        instead of full 2^2g = {lookup_full:.1f}  (~{lookup_full/lookup_unc:.0f}x cheaper).")
print("    (b) a finer optimization of g_mul,g_exp than exactly 1/2 lg n.")
print("  => '0.3 n^3' is a FITTED/OPTIMIZED coefficient, not the (:602) formula")
print("     evaluated.  The three Toffoli expressions in the paper (headline 0.3n^3,")
print("     general (:601), simplified (:602)) are consistent only up to these")
print("     optimizations; taken literally they disagree by ~1.30x.")
print()

# ---- 4. The repo correctness oracle at a matched schedule --------------------
# Match window structure to the paper: pick wE+wM = lg n (so 2^(wE+wM)=n), and let the
# window count reproduce the paper's 2 lenexp n/(wE wM).  Here we only need the PER-LOOKUP
# comparison, which is schedule-free.
print("REPO CORRECTNESS ORACLE per-lookup Toffoli vs paper Babbush (schedule-free):")
for wsum in (2, 6, 11, 22):
    babbush = 2 ** wsum - 1               # BabbushQROMResource: 2^nAddr - 1
    paper   = 2 ** wsum                    # main.tex:594 per-lookup figure
    repo    = 4 * wsum * 2 ** wsum         # EHOracleTCount lookup term
    ok1 = babbush <= paper                 # Lean: babbush_lookup_matches_paper
    ok2 = babbush <= paper <= repo         # Lean: correctness_oracle_lookup_exceeds_babbush
    print(f"  wE+wM={wsum:2d}: babbush 2^w-1={babbush:<8} <= paper 2^w={paper:<8} "
          f"<= repo 4w2^w={repo:<10}  [{'OK' if ok1 and ok2 else 'FAIL'}]")
print()
print("INEQUALITY DIRECTION for the Lean audit (0 < wE+wM):")
print("   2^(wE+wM) - 1  <=  2^(wE+wM)  <=  4(wE+wM) 2^(wE+wM)")
print("   (Babbush read)     (paper per-lookup)   (repo correctness-oracle lookup)")
print("   => the correctness oracle is provably COSTLIER per lookup than a Babbush")
print("      oracle; the paper's 2.58e9 requires the Babbush read, which exists and")
print("      is counted (BabbushQROMResource) but is NOT yet welded into a")
print("      correctness-proven full modexp oracle. That same-object weld is the gap.")
