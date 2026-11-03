# Jacinto, Gouzien and Sangouard 2026: the recycled-window driver, proved

[Semantic guide](../README.md) · [Compilation](../Compilation/README.md) · [Audit guide](../../README.md)

`jcRecycled` is pinned statement by statement to its parse (`driver_body`): the flip of `aBase`, the
two coset initialisers, the window loop over the `numFullExp` full exponent windows, each the
multiplication `jcMultiplication(m, wExp, …)` and the semiclassical readout of its bits, and the last
window of the remaining bits. These modules prove that the parsed program meets its row
`jacinto2026`, outcome clause included:

    Pr[ ehRecoverable(…) ]  ≥  1 − ehTail − 2^{−ehB}

`jc_top_semantic` proves it from two contracts of Jacinto's own gadgets (`JcContracts`);
`jc_top_semantic_full` discharges both (`jc_coset_contracts`, `jc_mult_contract`) and keeps as
premises only the top `requires` and the context's and the program's arrays agreeing on `T`, `KC`
and `KCbar`. The declarations are in the namespace `FormalRV.Audit.Jacinto2026.Driver`. The
[Compilation](../Compilation/README.md) modules carry the row to the stored `.qppm`.

## The argument

With the callees as their contracts state, the program lowers to the flip, the two initialisers and
the shared window loop (`prog_lower`). The initialisers leave the branch family before any window
(`jc_prefix`); each multiplication acts as GE2021's runway word map at one piece (`jcMul_word`), so
the shared recycled-window phase estimation
([Shared/Readout/Semiclassical/Recycled](../../../Semantic/Shared/Readout/Semiclassical/Recycled))
gives the final family (`qpe_loop`) and the bound (`qpe_bound` at `P = 1`, where the runway wrap
condition holds outright; it reads GE2021's parsed inverse QFT, in
[GidneyEkera2021/Semantic/Readout/Semiclassical](../../../GidneyEkera2021/Semantic/Readout/Semiclassical)). The coset initialiser lowers to the shared semiclassical coset
preparation ([Shared/Preparation/SemiCoset](../../../Semantic/Shared/Preparation/SemiCoset)). The
multiplication's lookup additions are the shared split lookup, measured adder and measured unlookup
composed on pairs of basis labels ([Shared/Lookup/LookupAdd](../../../Semantic/Shared/Lookup/LookupAdd.lean)).

## Modules

| Module | Statement |
|---|---|
| [Requires](Requires.lean) | The clauses of the top `requires` the source proof reads, decoded with GE2021's clause decoders (`jc_req_of_requires`), and the converse decoder. |
| [Lower](Lower.lean) | The driver's body is the parsed statements (`driver_body`); the program lowers to the flip, the two initialisers and the shared window loop of `numMults` windows (`prog_lower`). |
| [Contracts](Contracts.lean) | The named premises `JcContracts`: the coset initialiser's contract (`JcCosetContracts`, the uniform coset superposition with its records forgotten) and the windowed multiplication's; the branch family before any window (`jc_prefix`). |
| [Top](Top.lean) | The final state (`jc_final_family`) and the row: `jc_top_semantic` from `JcContracts`, `jc_top_semantic_of_cosets` from the coset contract and the table `T`, `jc_top_semantic_full` with both contracts discharged. |
| [TopCompl](TopCompl.lean) | The same final state, read through the complement: a recoverable outcome with probability at least `1 − (√ehTail + √(2K/2^cm))²` (`jc_recoverable_compl`, `jc_recoverable_compl_full`), with no padding guard. |
| [CosetLower](CosetLower.lean) | The coset initialiser's gadgets lower to the shared semiclassical preparation and constant-carry adder (`uncompute_lower`, `ctrlAdd_lower`, `cmp_lower`, `coset_lower`). |
| [CosetContract](CosetContract.lean) | The coset initialisers' contracts discharged (`jc_coset_contracts`): each call's action on admitted words, its records forgotten, is the coset superposition (`jc_coset_action`), and the second never touches the first's records. |
| [Words](Words.lean) | The multiplication by window `k` at one runway piece (`jcMulOut`, GE2021's `rmPN`/`rmWN` at `P = 1`), its admitted words and frame, and its action on the recycled-window words (`jcMul_word`). |
| [AdderLower](AdderLower.lean) | The placed measured adder `jcAdder` (MeasAdder's members placed by `jcTri` on three registers, plus the carry tail) lowers to the shared separate-register adder command (`adder_lower`). |
| [LookupLower](LookupLower.lean) | `jcQROM` is the shared unary-iteration lookup with the address map `jcAw` (`qrom_lower`), and `jcLookup` its split form (`lookup_lower`). |
| [UnlookupLower](UnlookupLower.lean) | The measured unlookup lowers to the `X`-measurement, the unary encoding and its measured release, with the AND ladder and the flat sweep between (`unl_lower`). |
| [LookupAddLower](LookupAddLower.lean) | `jcLookupAdd` is the lookup, the measured adder and the measured unlookup (`la_lower`), whose channel is the shared `laCom`'s. |
| [Window](Window.lean) | One lookup addition on Jacinto's layout (`JcWin`) meets the shared geometry, so it adds the entry at its address into the target (`jc_window_mix`). |
| [PassLower](PassLower.lean) | The multiplication lowered: the full lookup additions (`maf_lower`), the pass with its last window (`madd_lower`), and `jcMultiplication` as the Hadamards then the two passes (`mul_lower`). |
| [Pass](Pass.lean) | A pass as a measuring relabelling: its windows admit and keep clear scratch, their records in their own stretch of the band, and the pass applies its windows' additions in turn (`jc_pass_mix`). |
| [MulValue](MulValue.lean) | What a pass adds: the lookup's address word (`jc_addr_word`) and the target's word plus each window's table entry modulo `2^W` (`jc_pass_value`). |
| [MulContract](MulContract.lean) | The two passes compose (`jc_mul_mix`), leave GE2021's `rmPN`/`rmWN` at one piece, and with the records forgotten are `jcMulOut` (`jc_mul_marg`); the multiplication's contract (`jc_mult_contract`). |

At the paper's monolithic point the parsed `requires` holds and the row is instantiated there
([Validation/PaperPointRequires](../Validation/PaperPointRequires.lean)).

Check: `lake build FormalRV.Targets.Jacinto2026`
