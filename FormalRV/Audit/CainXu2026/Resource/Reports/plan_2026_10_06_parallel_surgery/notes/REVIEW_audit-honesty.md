# Review (audit honesty) of `DESIGN_parallel_surgery.md`

Date 2026-10-06. Read-only review; nothing was compiled or run. Short names: D = `../DESIGN_parallel_surgery.md`;
R3, R4 = the notes in this folder; CX = `Library/2603.28627/source/main.tex`; H = `Library/2510.08523/source/main.tex`;
L = `Library/2607.28605/source/main_PRX.tex`; MACH = `Resource/System/Full/CainXu2026.machine`;
M3 = `Resource/System/Milestones/M3_fanout_fan_s3_minarms/runtime_breakdown_at_paper_point.UNACCEPTED.txt`;
FULL = `Resource/System/Full/runtime_breakdown_at_paper_point.txt`.

## What was checked and holds

- The CX quotations of D section 1.1 match the source (CX:435, :439, :753, :755, :763, :764, :766, :778).
- H:911, H:920, H:928, H:935-938, H:570, H:1813 and L:1487-1500 say what D says they say, with the exceptions in findings 5 and 9.
- R4's read values match the breakdown files: M3 lines 26-34 (lookup 79,030.629 s, adder 28,319.154 s, unlookup
  1,219,499.746 s, copy 1.441 s, IQFT 3,281.13 d, coset 174.4355 d), program end 7,783,793.6 d; FULL lookup
  3,323,953 s, adder 928,798 s, unlookup 6,683,662 s, copy 7.837 s.
- R4's derived Toffoli unit: (28,319.15 - 8,339 x 0.2883) / 20,758 = 1.2485 s. Correct arithmetic.
- The size table of D section 2.6 follows from the formula of D:466 (for example X, t = 64, m = 8: 8 x 273 + 7 x 335 = 4,529).
- Fault tolerance is stated as outside scope, with wording for the report (D:449-457). The M3 base is labelled unaccepted (D:487).
- The scope fact (97 days is for unnamed d = 20 codes, not LP24) is stated (D:87-89; CX:758, :766, :774).

## Findings

1. **blocker. The VM "charges" are not binding on the CainXu machine, so "reaction time derived" is in effect a uniform 1 ms.**
   - Evidence: D:427 and D:472, D:523 say the VMs charge qubits, gate layers, decoders and bandwidth and derive the
     reaction time. MACH line 1 has `qubits: 1000000000000`, `max_parallel_gates: 1000000000000`,
     `decoders: 1000000000000`, `classical_data_bandwidth: 1000000 bits/us`, `decoder_latency_ns: 1000000`,
     `magic_state_latency_ns: 1000`. R3:341-342 reads the same from the listing header. D never names the machine.
   - Effect: a merged window of 10^5 to 10^6 syndrome bits is decoded in the same 1 ms as a single base round, on
     an unlimited number of decoders. That is a uniform reaction time under another name (owner rule 2026-09-29).
   - Change: add a section "machine of every figure". State that on MACH the decode and reaction terms are a
     fixed latency and no limit binds. Add a table of syndrome bits per window and per second for each row of
     section 2.6 (formula D:473). Require a finite machine file (decoders, classical bandwidth, classical memory,
     a decoder latency that grows with the merged code's size) as its own fixed-spec folder before any figure is
     called VM-validated. Remove "No uniform reaction time is assumed" (D:427) until then.

2. **blocker. The headline sizes are not sizes of any window the program or the paper needs.**
   - Evidence: D:35-39 and D:497-500 quote 273 to 819 ancilla qubits at t = 64. The script computes single-type
     prefix sets of one block (`D_support_hypergraph_size.py:44-47`). Every adder PPM is two-body, data logical
     times a logical of a port block that is a whole fresh LP24 block (R4:66, R4:122-123; R3:364). A t = 64 window
     therefore binds 1 data block and 64 port blocks. Its Q contains 64 port rows (182 qubits each for logZ[0],
     R3:350), its E contains the port blocks' anticommuting checks, and it has 64 bridge logical checks of unknown
     weight (D:147-148). None of this is in the table. D:201-202 admits it, but item 5 of the one-page summary and
     section 5 use the table as the cost.
   - Change: mark the 2.6 table "single-type, single-block prefix sets; not a program window". Remove the gamma
     conclusion from D:38-39 and D:499-500 until experiment X1 gives two-body windows with ports and bridges. Add a
     lower-bound row now: |Q| >= |Q_data| + 64 x 182 for a t = 64 Z teleport window.

3. **major. R4's adder model does not reduce to the compiled figure at t = 1, and D inherits the gain.**
   - Evidence: R4:235 charges a Toffoli step 3 tau and a CX step 2 tau. At t = 1 that is
     (30,970 x 3 + 5,920 x 2) tau = 104,750 tau = 3,771 to 15,084 s (tau from R4:228-229). The compiled M3 adder is
     28,319 s (M3 line 32). The model is 1.9 to 7.5 times below the compiled serial figure with no parallel
     surgery at all. Causes: a compiled Toffoli is 15 PPMs (R4:72), the model keeps 3 layers and drops the CCZ
     readouts, the fix-up readouts and the reaction (R4:236-237); it also assumes cross-block parallelism that
     today's compiler does not emit.
   - Effect: "x630 to 2,570 on the adder" (R4:51) and "x4.8 to x8.3 at t = 8" (D:488) mix parallelism with dropped
     operations. Charging the compiled 1.2485 s per step at t = 8 gives about 4,900 s for the adder against the
     model's 477 to 1,903 s; the lookup-addition moves from 3.9-6.9 k s to roughly 8-10 k s.
   - Change: calibrate so that t = 1 reproduces 28,319 s, or split the gain into three stated factors (cross-block
     scheduling, fewer charged operations per Toffoli, same-block windows). Recompute D:481-491 and item 6 of the
     summary.

4. **major. The mixed-type gap is partly our program's choice, and D attributes it to the paper.**
   - Evidence: CX:763 teleports by "a single layer of parallel ZZ PPMs between the factory codes and the processor
     codes". Our Toffoli teleports with ZZ, ZZ, XZ (R4:66). The "78 of 84 layers mixed" count (R4:104, D:179) comes
     from that X factor. Only the fix-up layers are mixed in the paper ("ZZ or ZX", CX:764). D:539-540 lists the
     difference under "Concrete findings" of the gap statement, and gap (c)(2) at D:526 charges the extra windows
     to the paper.
   - Change: report in two parts. Ours: the X-basis target in the teleport, removable by a basis-change pass
     (name it, estimate it). The paper's: the ZX fix-up layers only. State how many extra windows each part costs.

5. **major. D 1.3 item 2 overstates CX:439.**
   - Evidence: D:77 says "CX:439 says none is known at low overhead". CX:439 says that no construction is known
     "that can measure an arbitrary set ... for any code with a guaranteed low overhead", and in the same paragraph
     cites `cowtan2025parallel` as a general mixed-type scheme with a proved bound O~(k omega), and expects
     structured codes to approach the goal. The paper states an open problem; it does not hide it.
   - Change: quote the full sentence. Word the gap as "the time-efficient estimate assumes gamma = 1-3 for layers
     that include ZX products (CX:764, :778), while the only cited scheme for mixed types has ancilla O~(k omega),
     not O~(n) (CX:439)". Same correction at D:179 and D:517.

6. **major. The construction costed is not the authors'. The m >= d figures are the cost of our substitution.**
   - Evidence: the paper's gamma of 1-2 is attributed to H (CX:778) and to `zhang2025time` (CX:753). H's algorithm
     reaches its distance by steps 5-7, sampled distance and added qubits or layers (H:939-941). D drops these
     (D:98) and substitutes the thickening of L (D:97), a paper that the bibliography does not identify as the
     cited "in preparation" reference (D:69-70). D:37-39, D:538 and gap (c)(1) at D:524-525 then set "2.7 to 28 n"
     against the paper's gamma <= 3.
   - Change: say in the summary and in (c)(1) that the paper's figure rests on sampled distances at d about 10 and
     an extrapolation to d = 20 and P = 1,160 (CX:778), and that 2.7 to 28 n is the cost of the one rule we can
     check, not a cost implied by H. Offer the owner a `sampled(n)` run of H steps 5-7 as a third fixed-spec point,
     so that the authors' construction is followed at least once.

7. **major. `zhang2025time` is unread and carries the "1-2x" claim.**
   - Evidence: D:68 (not in `Library/`); CX:753. `gu2026qgpuparallellogicquantum` is also cited in CX:439 for
     O(n) ancilla (`main.bbl:732`), is not in `Library/`, and is missing from D:68-72 and from decision 11.
   - Change: add it to the missing list. Every gap sentence about ancilla size must carry "subject to the unread
     references". The report cannot say the paper's gamma is unsupported until those are read.

8. **major. Routing of surgery gates is left open with no charged default.**
   - Evidence: D:374-376 and decision 9 (D:628-629) ask whether a merged window over several blocks is one patch.
     The owner decision of 2026-10-04 exempts a patch's own rounds because they use its own couplers, and names
     lattice surgery as the routed case (memory note `rounds-inside-patch-unrouted-decision-2026-10-04`). The
     gates between system ancillas and data qubits, and between layers of a thickened system, are surgery gates.
   - Change: default to routed for every gate that touches a system ancilla. Present "one patch" as the cheaper
     option and give both costs. Note that the OCaml VM does not check routes (commit 99c0bb0c).

9. **major. The round-time formula assumes an unproven schedule.**
   - Evidence: D:470-471 sets the layers to the maximum degree by edge colouring and T_round(merged) =
     T_round(base) + 20 us. An arbitrary edge colouring is not a valid extraction order for anticommuting-site
     pairs of X-type and Z-type rows; the base 0.951 ms is a read value for a different circuit (R3:363). D:476-477
     turns this into "23 to 25 ms", which is below R4's range (0.036 s at R4:229), not "at the low end" of it.
   - Change: mark the formula "lower bound, schedule not constructed". State that R4's tau comes from a fan-ladder
     merge and is not the cost of a merged round. Give the window time as a range with the serial-by-row schedule
     as the upper end.

10. **major. The frame solve is charged as a syndrome decode.**
    - Evidence: D:167-169 describes a run-time GF(2) linear solve over the ancilla boundary (up to 1,911 unknowns
      per block before thickening, D:195). D:369 lowers it to a `decode` of the split band, which the machine
      charges as 1 ms on one decoder (MACH line 1).
    - Change: either prove that the solve reduces to a precomputed parity (then print the parities as rows of the
      system and charge record parities), or add a classical-processing term with its own size-dependent cost.

11. **major. The magic-state side of a window is not charged.**
    - Evidence: a step at t = 64 consumes 87 CCZ states at once (R4:140). R4:287-288 leaves production out; MACH
      gives `magic_state_latency_ns: 1000` and `factory_ccz` latency 1000 ns. The paper charges 8 x 15 x n_batch
      cycles per batch (CX:763). D section 5 has no term for it.
    - Change: add the factory time and qubits per window as a row of the cost model, or state in the summary that
      the runtime table assumes free CCZ supply and is therefore flattering to both us and the paper.

12. **major. The one-page summary states gains without their conditions.**
    - Evidence: D:40-42 "about x5 to x10 on the program". The base is M3 (compiled, unaccepted, 4,753 C6 trip items
      unverified, not VM-replayed; R4:19-20) plus two unbuilt proposals, S2 and S1 phase 2 (D:487), with unit costs
      derived by identities and a scale factor because the M3 listing was not read (R4:352-353).
    - Change: rewrite item 6 as "MODEL on an unaccepted listing, two unbuilt passes assumed, free CCZ supply, no
      reaction between teleport and fix-ups". Use three labels throughout: MODEL, COMPILED (unaccepted),
      VM-VALIDATED. D:507-510 defines only the first two.

13. **minor. Qubit figures use two bases inconsistently.**
    - Evidence: D:502 says a port block is 5,278 qubits plus a 3,822 check band and then uses G x 31,668 =
      6 x 5,278 (no check band). The paper counts data plus one basis of check qubits (CX:213, :774). The gamma
      comparison at D:499 uses a(S, m) alone, while D:469 gives the zone as (2m - 1)(|Q| + |E| + |B|), about twice
      that.
    - Change: state one convention (data plus one basis, the paper's) and give every figure in it, with the
      two-basis figure beside it.

14. **minor. "Steps 1-4 are deterministic GF(2) linear algebra" is not what H says.**
    - Evidence: D:97. H step 3 optimizes logical checks "through a distance estimation algorithm in GAP" (H:937);
      H step 4 implements Z-logicals "if one can find a low-weight basis" (H:938). D's own step 4 is a bounded
      search (D:149).
    - Change: say "our deterministic variant of steps 1-4; the logical-check choice differs from H:937".

15. **minor. The paper's justification of 2d/3 rounds is omitted.**
    - Evidence: D:81-82 sets 2d/3 against the cited proofs. CX:452 and CX:489 give a numerical justification
      (tau_s = 15 on one bb18 gadget) and CX:435 requires only tau_s = Theta(d).
    - Change: add both. The gap is "justified numerically for one single-operator gadget; not for a parallel
      layer", which is narrower than D's wording.

16. **minor. `distance=theorem(NAME)` can be read as verified.**
    - Evidence: D:238-239, D:456-457. The theorem is unformalized, unread by us in proof (D:205-206) and
      phenomenological.
    - Change: spell it `distance=cited(NAME)` in the artifact.

17. **minor. LP24 stands in for the unnamed processing codes.**
    - Evidence: CX:758 and :774 use unnamed codes at r = 20 % or 30 % and d = 20; D runs windows on LP24 at
      r = 24 rounds. D:87-89 says so in section 1 but D:492 still prints "231 to 340 times the paper's 97 days".
    - Change: wherever the 97 days appear, add that the paper's figure is an adder proxy (CX:751) on other codes,
      with the lookup uncosted, so the ratio is not a like-for-like comparison.

18. **minor. "Both VMs unchanged" is a hypothesis.**
    - Evidence: D:371, D:574. A generated helper with 10^4 to 10^5 rows has never been replayed; full CainXu
      replays take about 30 GB; a VM soundness defect is open (commit 77df9441).
    - Change: list it under risks (section 7.5) with the memory estimate required before T6.

19. **minor. The ratio ranges pair opposite ends of correlated ranges.**
    - Evidence: D:488 divides 213-222 k by 26.6-44.0 k as an outer envelope; the S1 phase 2 range is common to
      numerator and denominator (R4:240-242).
    - Change: quote the ratio at fixed S1 value (about x5.0 to x8.0 at t = 8) or say it is an envelope.
