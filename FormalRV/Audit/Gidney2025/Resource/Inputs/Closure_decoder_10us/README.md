# Machine with a flat 10-µs decoder (F31)

[Feature closure](../../../../../../docs/maintenance/FEATURE_CLOSURE_2026-11-01.md)

The [strict machine](../Strict_q1054k_shares/local_q1054k.machine) without `decoder_latency_model: 10000 + 1000*n/624 ns`, so every decoding job takes `decoder_latency_ns`. **This is an assumption**: the paper says the control system reacts in 10 µs and counts no decoder limit; neither it nor this audit shows a decoder that does.

Check on `powerProduct` alone under a one-call program, compile level: 707,248 ns on the strict machine, 669,608 ns here. The VM refuses this reduced listing on both machines, before reading the decoder (`MAINTENANCE_INPUT`: `inputs.maintenance` of the yoked block differs from the period the reduced program derives).
