# Streamed decoding: a derived reaction time

Status (2026-09-29, 20:43): INSTALLED in `compiler/lib` and `ftq_vm/ocaml`. Found by formalrv-11; the
installer is `compiler/_scratch/port_final`, and the pre-install copies are in `pre_install_backup/`.

- **R2.** Every streamed decode prints `decode_syndrome rounds=R bits=N streamed window_ns=W ns`:
  - `N` is the syndrome volume of the decoded region (rounds × checks of each block, from the code
    declaration, plus the outcome records);
  - `W` is the span of the rounds that wrote the records;
  - readouts and masked family merges are batch decodes.
  Test: `test/stream_decode_input.ml`.
- **VM (stage SD).**
  - A streamed decode needs `window_ns=`, or else rounds × the listing's `spec maintenance`
    round; with neither it is refused (DECODE_INPUT).
  - It holds k = ⌈N·1000/(W·bw)⌉ decoders over [t − W, t + dur].
  - A window that starts before the frame is refused (DECODE_WINDOW).
- **GE2021.** The figures are unchanged: 1.515e15 ns and 13,077 decoders on the paper machine. With
  k chosen to keep up, a decode lasts `decoder_latency_ns`. The decoder count stays within the
  machine's limit, so no decode would queue.
- **Correction to the section below.** Every GE2021 listing checked declares a maintenance
  `round: 1025 ns`. Windowless listings in scratch therefore mostly still validate under the
  fallback: 149 of 201. The other 52 are refused.
- **Still open.** R2 does not queue decodes, or any other service, against machine capacities. For
  GE2021 this shows only with AutoCCZ (see `DECLARED_TRIP_CLOCKS.md`).
- **The staged compiler (2026-10-10, owner decision; formalrv-e1).** `qec_sys_staged --opt stream-decodes`
  emits the streamed form for every decode of a literal syndrome band over literal rounds
  (`Sysc_schedule.stream_decodes`). Its window is the rounds times the shortest round-helper span of the
  compile. That is a lower bound of the rounds' time only while no rounds loop runs its trips faster than
  its round helper's span: then a shorter window charges more decoders, never fewer. Nothing checks this
  (the VM checks only that the window lies inside the decode's frame); in Gidney2025's listing all 490
  rounds loops have a period at least their helper's span (measured 2026-10-10). The window depends on
  the round helpers already scheduled when the decode is; a decode placed before any is a batch decode.
  Record and readout decodes stay batch.
- **A job's own rounds (2026-10-12, `cell-decode`, QEC_TO_SYS_PASSES.md F73).** Where the expansion
  names the round helper whose calls wrote a decode's records (the jobs `cell-decode` makes of an
  extraction's decode, one per parent block or per cell), the window is the rounds times that helper's
  span instead of the shortest round helper's. The calls of a round helper on one block act on the
  same qubits, so they run one after another and the product is a lower bound of the time those rounds
  took; it is nearer to R2's `W`, the span of the rounds that wrote the records. The VM checks only
  that the window lies inside the decode's frame, as above; in the compiler the trip-order check (C6
  trips) compares the trips of a rounds loop, and two calls of a helper on one block share the block's
  data qubits, so trips that start less than a call's span apart are reported there. In Gidney2025 a cold
  block's rounds take 2,425 ns and the shortest round 1,075 ns: a job of one of the block's patches
  (a last window of 1,200 bits, 11,923 ns) keeps pace with one decoder, where the shortest round's
  window charged it two, and 289 such jobs did not fit the machine's decoders beside maintenance.
- **Windows that open before their statement (2026-10-18, QEC_TO_SYS_PASSES.md F82).** The VM charges a
  streamed decode's decoders over [t - W, t + dur], so its window overlaps what the statements before it
  still hold. With `derive-contracts` the compiler now charges those holds too (`Sysc_schedule.holds`,
  `window_holds`): before, GE2021 with `stream-decodes,cell-decode` printed `cPrepMasked` one decoder below
  the VM's measure. That listing is now VM-validated with `--require-specs` at 12.396 days (the paper
  point's recipe: 14.235 days).
- **The latency as a function of the input (2026-10-10).** With the machine's `decoder_latency_model`
  (`MachineSpectable.md` §7h) a batch decode lasts F(its bits), and a streamed one F of its last job of
  `decoder_window_rounds` rounds, holding enough decoders for the jobs to keep pace. This answers point 1
  below (a uniform reaction time) for any model the machine states; without the field the rule is the
  one below, unchanged.

## The rule today

`decode_syndrome rounds=R … streamed` (`ftq_vm/ocaml/resource_vm.ml` ~2790–2860; emitted by R2
under `FORMALRV_STREAM_DECODE=1`, `compiler/lib/rules2.ml` 1252, 1342, 1388):

- the job charges no classical transfer (the measurements already sent the bits);
- it lasts `decoder_latency_ns`, plus `max(0, need − W)` where `need` is the job's bits at
  `decoder_bandwidth` and `W` is `window_ns` or `rounds × maintenance_round`;
- with neither a window nor a machine `maintenance_round` (the case in every GE2021 listing),
  `W` is absent and the job lasts exactly `decoder_latency_ns`;
- it holds one decoder for that duration only.

No unit test covers `streamed`, and the literal VM (`ftq_vm/sysprog.py`) has no `streamed`.

## What is wrong with it

1. **A uniform reaction time.** Without a window, every streamed decode reacts exactly
   `decoder_latency_ns` after its last round, whatever it decodes. That is the paper's assumption
   ("10 µs including decoding"), which the audit exists to test, not a derived figure.
2. **The decoder is not busy while it consumes the stream.** It is charged only for the final
   latency, so the decoder count never limits streaming.
3. **The input is not the syndrome.** A streamed merge decode reads only its merge-outcome records
   (for example `c[rv_recbase:rv_recbase + 53]` for `rounds=27`), not the `syndrome[…]` bits its
   rounds wrote. Its `need` is about 54 bits (75 ns at 728 bits/µs), far inside any window, so even
   a correct window rule would not make the reaction time depend on the syndrome volume.

## The rule proposed

A streamed decode declares its input window and its input volume, and the VM derives the rest.

- **R2 emits** `decode_syndrome rounds=R bits=N streamed window_ns=W`, where `W` is the span of the
  rounds it just emitted (`rounds × period` in the idle-maintenance path, the merge rounds' span for
  a coupled decode) and `N` is the syndrome volume of the decoded region (`rounds × checks` of every
  patch in it).
- **The VM** refuses a streamed decode without a window; refuses a window that starts before the
  decode's frame (a summary cannot charge a reservation before its own start); and, with
  `k = ⌈N / (W · decoder_bandwidth)⌉` decoders, reserves `k` decoders over `[t − W, t + dur]` with
  `dur = decoder_latency_ns + max(0, ⌈N / (k · decoder_bandwidth)⌉ − W)`. The classical transfer
  stays charged once, at the measurements.
- **Queueing** stays in the compiler: the VM validates a schedule and refuses one whose peak
  decoders exceed the machine's; R2 must delay a decode that would exceed them. That is the step
  that makes the reaction time depend on the decoder count.
- **Verification**: the VM can check that every record the decode reads was written inside
  `[t − W, t]` (it already records write times for its dataflow checks), so the declared window is
  checked, not trusted.

## Effect on published figures

Every GE2021 runtime measured with `FORMALRV_STREAM_DECODE` so far (including the 18.4-day and
17.5-day parity-unlookup rows in `DECLARED_TRIP_CLOCKS.md`) uses the uniform rule and is
provisional until this is implemented and GE2021 is rerun.
