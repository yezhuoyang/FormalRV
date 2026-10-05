# Review of the S5_overheads design (2026-10-05, read-only)

Verdict: NEEDS_CHANGES. The facts are right and the safety story (the staged refusals) holds. Two pieces need
a stated mechanism or a stated verification before they can count in the audited figure: the fold (B) and
the twist (C). The model is somewhat optimistic.

## Facts checked against the code (all confirmed)
- sysc_expand.ml:257-258 refuses `lsel`; :1341-1342 refuses a destructive readout at k≠1; :1763 refuses
  MergeBatch; :1503-1507 PFresh |+> ends in `reencode ~port:true`, and PLogical is refused at k≠1.
- sysc_listing.ml:663 (PFresh demands the reencode census) and :665 (a port readout demands nothing).
- rules1.ml:735/1259/1355/1478 gate on `k = 1 || port_read_any_k`. :1544-1545 are lower_h's two-selector
  CondFrames. :1560-1600 hold ccz-twist and batch (`rv_batch`). autoccz_supports requires k = 1;
  reset-read requires k = 1.
- qec_lowering.ml r1_only = ccz_twist, autoccz, batch, parallel_toffoli, reset_read, fuse_fanout,
  pipeline_carry.
- spacelike_pass.ml: `apply`'s walk catches only its own Unsupported. record_need (:183) catches all three.
- `shallow-prep` is a staged opt (sysc.ml:213/258). It is checked by Css_prep.verify_y_plus at
  sysc_expand.ml:1461 and by L1 at sysc_listing.ml:377.
- Installed CainXu .qec: 0 `prepare |0>`, 343 `prepare |+>`, no transversal `measure`, no `rv_fan`.
- The _scratch twist scripts exist: compiler/_scratch/qopt/tests/{ccz,toffoli}_twist_identity.py.
- The report numbers used (7,030.9 / 2,306.8 ms; S5 ≈ 1.9, the fork's 1.26 × 1.42) match
  CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md:269, 292, 302-304.

## Required changes
1. **(B) fold-port-rounds: the frame mechanism is missing.**
   - Without the reencode, P's Z checks are random in round 1 of the merge. The merge record is correct only
     if the merge's decode turns P's first-round Z syndrome into a frame and XORs that frame's parity into the
     product outcome. Today that frame comes from the reencode's own Decode (sysc_expand.ml `reencode`).
   - The design changes only the prep and L2, and says "as today". It must state where the frame now comes
     from. Either the merge's parent decode already yields it (show where), or the merge lowering must change
     too.
   - The C2 fold case must simulate the listing's actual decode/record arithmetic, not an assumed XOR.
     Otherwise C2 and the listing can disagree silently, or C2 certifies a step the listing does not do.
2. **(B) the syntactic rule must be exact.**
   - Same straight-line sequence: the merge must not sit under a Guard, in another loop trip, or in a
     different call.
   - The merge must extract all of P's checks, X and Z, for at least Code.rounds rounds.
   - Scheduling opts (pipeline-loops, independent-trips, P6 list scheduling) must not move anything that
     touches P between the H layer and that merge.
   - L2's copy of the rule must be written independently, as L2 already does for spans.
3. **(C) Twist and batch are not "verified" under the owner's rule yet.**
   - Both remove work (the 3 fix-up arms, about 67 % of the Toffoli). Their only check is a numerical script:
     3 random input states, equality up to phase, all 64 outcome branches. That checks the gadget identity,
     not R1's emission.
   - R1-only output is not chain-validated: r1_corpus_oracle covers only inputs the chain also compiles.
   - Before the twist counts in the audited figure, it needs one of the following:
     - (i) the Lean proof plus the chain port;
     - (ii) a per-instance translation validator for the twisted fused-CCZ/Toffoli pattern in the .qec;
     - (iii) at minimum, an exact symbolic or stabiliser proof in the dune test, not random states. The
       design should say which and label the result accordingly.
   - The dune test should also check the CCX variant's frames, as in toffoli_twist_identity.py.
4. **(C) the staged lsel lowering must account for frames.** If a frame on block y (a Frame op) precedes a
   twisted product with Z_y^{mc}, the outcome correction must be conditioned on mc too. Confirm that the
   ideal Frame semantics applies the Pauli (then nothing is needed), and include a preceding frame in the C2
   selector cases.
5. **(C) coordinate with S4.**
   - The guarded ladder segment is defined against today's serial single-ancilla ladder. S4 replaces that
     ladder with cat or parallel measurement.
   - Specify lsel and batch in terms of whatever PPM lowering S4 lands, or land C after S4. Otherwise the
     work is done twice.
   - A batch's ladders also share blocks across products, x and y in different products. That is the same
     shared-block family case as S1, so the C2 batch template must handle shared blocks; it is not avoided.
6. **(A) check the port invariant on the staged side.**
   - The readout argument needs "the port's other logicals are product states, never named". Today that is
     only an invariant of R1 and the chain.
   - The staged expand_measure (or C5) should refuse any LogicalAncilla factor or frame with logical ≠ 0 in
     the scope, and require that the read block was prepared by PFresh or Magic in this scope.
   - Note that the twist turns the CCZ X readouts into merges. Transversal readout then saves only on fused
     CX/CZ patches (and on untwisted CCZ reads), which the model already assumes.
7. **pipeline-carry wording.**
   - A data `MeasLogical` and a PLogical reset at k>1 are well-defined in the .qec's logical semantics. The
     problem is that no physical lowering exists, and the staged compiler refuses it. So the problem is
     "unimplementable", not "an unsound .qec".
   - The k=1 / no-other-live-logical guard is still right, and so is catching all three exceptions.
8. **Option B (move CainXu to the chain)** must drop autoccz as well as reset-read; both are r1_only. The
   installed .qec has no fan-out family, so fuse-fanout is not active. But the README command at
   Resource/System/Full/README.md:14 still lists `--opt fuse-fanout`, while the text at :21-25 says it was
   dropped. Fix that README before editing the command.
9. **Effect.**
   - The "now" model's batch of 100–200 ms is optimistic. By the same compiled unit costs (about 1.13 ms per
     round for one logical-0 ladder, 0.95 ms per round), three 3-factor products with serial ladders come to
     about 10–11 ms per round × 24, i.e. about 250–300 ms. A reserved guarded arm may make it larger.
   - Toffoli: about 2,550–2,600 ms (×2.7). The total stays about ×1.10 (6.41e7 → about 5.8e7 d), so the
     conclusion holds.
   - Post-S1–S4 at ×2.9–3.2 rests on the batch span of 1.2 M and on an adder share of 80–85 %. The share is
     plausible: after S1·S2·S3 the adder is about 80 % by the report's factors. Report a range of 1.9–3.2,
     not "the report's ×1.9 is the low end".
10. **Effort is optimistic.**
    - C: staged lsel, mergebatch, C2 selector and batch templates, L2/L3 rules, plus a VM replay of guarded
      ladders. Expect 5–7 d, not 3–4.
    - Lean: an LFactor selector and mergebatch semantics in the shared QParamQEC.Syntax ripple into the
      readers and matchers. Expect 6–10 d, not 4–6.
    - A and B look right.
11. **Owner.** `git log --follow` on rules1.ml shows its last substantive edits are a snapshot commit
    (d53e7457, "no live session claims") and the cold-storage lane (f3439200). Every commit is "John ye". So
    rules1.ml has no clear lane owner: get the owner's go-ahead for the lower_h and pipeline-carry edits, as
    the design already proposes.

## Rule compliance
- No pruning and no .prog change, so no Lean semantic proof breaks. The passes are general, and
  fold-port-rounds is not paper-specific.
- The new syntax is already OCaml .qec syntax approved 2026-09-27. The Lean shared-syntax change is correctly
  flagged for approval.
- Leaving out PLUS_PREFETCH and parallel-toffoli is right. Never enabling fuse-h under R1 before the lower_h
  fix is right.
- The fold drops reencode rounds. That is sound in ideal semantics (the verification scope), and it is
  standard surgery initialisation. Report the fault-distance consequence as unclaimed, as the design does.
