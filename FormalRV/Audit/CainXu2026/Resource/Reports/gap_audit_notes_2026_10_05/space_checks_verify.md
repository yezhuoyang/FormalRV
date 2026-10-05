# Verification of space_checks (CainXu2026 full listing), 2026-10-05

Paths: `R` = `FormalRV/Audit/CainXu2026/Resource`, `F` = `R/System/Full`, `LST` = scratch `final3/CainXu2026/CainXu2026.sysprog`,
`W` = `scratchpad/report2/space_checks_work`. Read-only; no compile, lake or VM.

## What I re-derived

- Layout (F/CainXu2026.paper_point.inputs:7-25; CainXu2026.prog/CainXu2026.prog:79,81,215; main.prog): p 0..4172, w 4173..8345,
  ancZone 8346..12518, addrZone 12519..47630 (= 418 x 84), acc 47631..49716 (2,086), add 49717..51803 (2,087), exp 51804..54833,
  rec 54834..57863, ctrl 57864. Total 57,865. Blocks = (ctrlWire+1480)/1480 = 40 -> 211,120 (report.txt:6). Counterfactuals
  22,837 -> 16 blocks -> 84,448; 18,664 -> 13 blocks -> 68,614. All reproduce.
- acc/add: only cosetPrepFromZero-family units take accBase/addBase (grep); main.prog never passes them to cxModExp/cxIQFT. Idle after prep: confirmed.
- cxLaAt.prog: each window k uses zone addrZone + k*84, XOR-copies in and out, lookup + unlookup inside cxLaRunwayAt; cxMultiplyAdd loops k sequentially.
- Spec blocks LST:169-174: maintenance block 5278 / measure 3822 / round 951,000 ns; factory_ccz output 15,834 + workspace 257, latency 1000 ns.
- Helpers (streamed count over LST 2033334-3197417): surfaceRound and surfaceRoundLogicalAncilla each 3,822 request_ancilla at 0 and
  3,822 releases at 951,000; logicalLadderZ has no allocation (1,051,482 CZ, 1,480 routes). encodeYPlus has no request (caller requests 5,278).
- live_sim.py re-run: cuccaroUMA 34,879; qclaInitG n=3 24,029; also new points: cuccaroUMA/MAJ with operands in different blocks
  (a=0,b=1500,cin=3000) 34,879 / 29,357; synthItemZZ6 across blocks 12,923; unaryQROMSegCoh d=5 W=8 29,197. Reproducible.
  Caveat: the simulator sorts a release before a request at the same instant (optimistic tie-break); no `if` blocks exist in the
  authored part (grep count 0), so skipped conditionals do not hide allocations.
- header_eval.out matches the headers (e.g. qclaInitG `ancilla: 2515940*n`, frame/peak = 2,515,940/24,029 = 105).
- request_magic: 13 sites in the whole listing (LST 3197930 synthItemZ7, 3200502 synthItemZZ6, and 11 at 3862035..3913310).
- C5 lines report.txt:8-20 (only 12 of the 40 open items printed); C5 timings in final_compile_run3.stderr.log:274-277. No search
  log of the run-3 listing in F/ (c5dump_compile and replay_C5 are 2026-10-03, before run 3). The "searched, no violation" claim rests
  on docs/maintenance/QEC_TO_SYS_FORMALIZATION_HANDOFF_2026-10-02.md:270 (line 229 is about the earlier 61 items).
- stderr.log:481 "unbindable table reads: T, Tbar, synthAnc, synthBits": confirmed.
- Lean: grep of *.lean for CainXu2026.qec/.sysprog gives only QParamSys/Parser.lean:827 and QParamSpecSys/Core/Spec.lean:253 (comments).
  `top_requires_holds` (PaperPointRequires.lean:183) is not used anywhere: no point instantiation of cx_top_semantic.
- Stale files: R/System/CainXu2026.vm.json source `../cainxu-sys-20260926/te/sw/pk20_m1234/cx.sysprog`, status LOCATION_COUNT_ONLY;
  R/System/CainXu2026.inputs bits=2077 cm=29; R/README.md:12 links the Kernel stages. git: `?? FormalRV/Audit/CainXu2026/CainXu2026.sysprog/`.
  compiler_dirty.txt: 48 lines, 1 untracked; one of the 47 is a deletion (lib/qppm_inline.ml).

## Corrections

- Paper line citations are wrong: main.tex:782 is `\vspace{1cm}`, 788 is `\\`, 784 is the acknowledgments. The processor-count rule
  (GE2019/Babbush count + n - 2 log n, divided by r; one basis counted) is main.tex:774; the 98k-130k range is main.tex:780; the
  factory-block packing (5 blocks of P logicals) is main.tex:776. 8,215 is not printed in the paper: it is our evaluation of the cited
  GE2019 count 3n + 0.002 n lg n plus n - 2 lg n at n = 2048 (MODEL from PAPER).
- SC-5: "every authored loop runs at the period of its full body" is too strong: inner round and gate loops are pipelined
  (`every 0 ns` sweeps, 68 in LST; `every 1000 ns` frame loops). It holds for the loops whose trips hold a CCZ request. 13, not 11,
  request_magic sites (2 in synthItemZ7/ZZ6). In the QCLA rounds the period is even the LARGEST level's length for every level
  (qclaGRounds `every 7030869000*(n/2)`, qclaPRoundsInv `every 7030869000*(n - 1)`, qclaGRoundsInv `every 7030869000*n`).
- SC-6: the lower end (365k) leaves out the CCZ patch, which cannot overlap data-block maintenance: data 211,120 + bands 152,880 +
  CCZ 15,834 + 257 >= 380k; so about 380k-400k. And the paper's 102,000 counts one stabilizer basis (main.tex:774), while 3,822 is a
  full extraction band: in the paper's convention the same estimate is about 287k + 20k-31k = 307k-318k (3.0-3.1x). Both are MODEL;
  whether the VM's background maintenance also charges the live CCZ patch blocks is not established.
- SC-8: numbers right; the point-search evidence for the 40 run-3 items is a doc statement only (handoff :270), no log in F/.

## Missed

1. p and w registers are regWidth = 2*pieceLen + 1 = 4,173 each (CainXu2026.prog:79), about 2x the 2,086-bit value; with ancZone the
   three registers take 12,519 logicals vs the paper's 3n + (n - 2 lg n) = 8,215 for the whole processor. Not explained in the notes.
2. Span looseness (time, OURS compiler/program loop form): at n = pieceLen = 2086, lg = 11 the QCLA carry rounds have 56,290 Toffoli
   slots of 7.03 s declared vs 8,298 by level sizes (P 5.0x, G 5.5x, C 5.5x, PInv 11.1x, GInv 12.0x). The declared span is the listing's
   own fixed schedule (C6 proves ends inside it), so the waste is in the schedule, not in the bound. qclaRunwayAddC declared 10.75 d
   reproduced from its span formula.
3. One LP24 block per |Y+> state as well (hadamards, synth items: request 5,278 + encodeYPlus, 4.07 s unitary encoder, 453,389 gates).
4. The live-ancilla figures are MODEL with an optimistic tie-break and not run at the exact unaryQROMSegCoh point (d=5, W=2048).
