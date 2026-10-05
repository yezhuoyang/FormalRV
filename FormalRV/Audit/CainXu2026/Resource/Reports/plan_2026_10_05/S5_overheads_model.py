# MODEL for S5 (non-merge overheads) on CainXu2026, from COMPILED constants of the
# 2026-10-05 gap report (sections 4.2, 4.3) and attribution_verify.md.  ms throughout.
T0_days = 64_133_806
round_ms = 0.951          # surfaceRound
prep = 24 * round_ms      # |+> port reencode, 24 rounds  (L3911166)
ro_cat = 24 * 1.131 + 24 * round_ms   # port Z readout as a merged1 (cat rounds + rounds)
ro_tr = 0.400 + 1.0       # transversal readout: one readout layer + one decode latency
zz = 758.2; xx = 736.1    # merges (COMPILED)
cx = 1576.4               # lookup CX leaf (COMPILED)
cz = 1589.408             # phase fix-up CZ (COMPILED), slot pitch = 2*cz
toff = 7030.9; toff_core = 2306.8   # qclaPLevel trip; CCZ part ends at 2306.8
shares = dict(cz_slot=0.6095, cx_slot=0.3023, adder=0.0849)
adder_toff_frac = 130_244 * toff / 928_798e3   # Toffoli slots in the declared adder

save_leg = prep + ro_cat - ro_tr          # fold + transversal readout, per fused CX/CZ
print(f"per fused CX/CZ: fold {prep:.1f} ms, readout {ro_cat:.1f} -> {ro_tr:.1f} ms; saves {save_leg:.1f} ms")
d_cz = shares['cz_slot'] * (2 * save_leg) / (2 * cz)
d_cx = shares['cx_slot'] * save_leg / cx
for batch_ms in (100.0, 200.0):
    toff_tw = toff_core + batch_ms
    d_add = shares['adder'] * adder_toff_frac * (1 - toff_tw / toff)
    tot = d_cz + d_cx + d_add
    print(f"NOW (compiled costs), twisted batch {batch_ms:.0f} ms: Toffoli {toff:.0f} -> {toff_tw:.0f} ms (x{toff/toff_tw:.2f}); "
          f"CZ -{100*d_cz:.2f}%, CX -{100*d_cx:.2f}%, adder -{100*d_add:.2f}% => x{1/(1-tot):.3f}, {T0_days*(1-tot):,.0f} d")

# after S1-S4 (merge = 24 rounds of r ms, r = 1.0..1.5; port readout as a merged1 = 24 r)
for r in (1.0, 1.25, 1.5):
    M = 24 * r; R = 24 * r
    leg = prep + 2 * M + R + 9.3            # CX/CZ leg incl. 9.3 ms misc (COMPILED residue)
    leg5 = 2 * M + ro_tr + 9.3
    tof = 3 * M + R + 3 * (prep + 2 * M + R)   # core + CCZ readouts (one overlapped) + 3 fix-up arms
    tof5_b = 3 * M + 1.2 * M                    # twist + batch: one batched rounds loop ~1.2 M
    tof5_t = 3 * M + 3 * M                      # twist only, readouts serial (shared blocks)
    for adder_share in (0.80, 0.85):
        rest = 1 - adder_share
        f_b = 1 / (adder_share * tof5_b / tof + rest * leg5 / leg)
        f_t = 1 / (adder_share * tof5_t / tof + rest * leg5 / leg)
        print(f"post-S4 r={r}: leg {leg:.0f}->{leg5:.0f} (x{leg/leg5:.2f}); Toffoli {tof:.0f}->{tof5_b:.0f} batch (x{tof/tof5_b:.2f}) / "
              f"{tof5_t:.0f} twist only; adder share {adder_share}: S5 x{f_b:.2f} (twist+batch), x{f_t:.2f} (twist only)")
