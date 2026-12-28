# Beverland2022: Semantic/Composition

[Back to semantic index](../README.md)

[SourceSuccess](SourceSuccess.lean): a state holding the final branch family reads an outcome recoverable by Ekerå's lattice step with probability at least `1 − (√ehTail + √(2K/2^cm))²` (`bv_source_success_of_family`), `0.9958` at the assumed point (`bound_at_assumed`). The family equation is a hypothesis here, discharged in Chain from the statements' actions.

[Chain](Chain.lean): the final branch family from the actions of the statements: at one piece the coset preparation's action is the runway preparation's (`bv_prZ0N`, `bv_prOut`, `bv_prep_pairAction`), so Zhou2025's `Driver.zh_chain` gives Beverland's family (`bv_chain`), and with it the source success of `SourceSuccess` with the family equation discharged (`bv_source_success_of_actions`).

[Lower](Lower.lean): `bvRecycled`'s body pinned to the parse statement by statement (`bv_driver_body`); a window lowers to its Hadamards, its multiplication and the shared readout window `qpeRead` (`bv_win_lower`, through the shared `rdRead_lower`/`rdRead_qpe`); the program, one call of the driver through the identity placement (`MapExpr.gen (.var "#i")` is `MapExpr.idM`), lowers to the two coset preparations, the flip and the shared `qpeLoop` with `wE = 5`, every callee a `Block` of its row (`bv_prog_lower`).

[Program](Program.lean): the parsed program's source success (`bv_source_success`): the rows give the callees' actions (`coset_rowAction` under `CosetGeom`, from the point by `bv_cosetGeom`; `had_rowAction`; `rm_rowAction` with `rm_req`, as Zhou2025's top row does), and the lowered channel reads a recoverable outcome with probability at least `1 − (√ehTail + √(2K/2^cm))²`. Left as hypotheses: the point's values, layout, arithmetic and tables, and the factoring facts (`N = p·q`, the logarithm, the period guard).

[Point](Point.lean): the point read off the parsed `requires` (`bv_point_fields` for the arithmetic clauses; the layout through `Readout/Geometry.beverland_multiplication_fields`, the geometry, window count, record span, table identity, word bounds and phase tables through the existing Beverland decoders): `bv_source_success_of_requires`, its premises only the paper instance's (`N = p·q` with the logarithm `d`, the period guard, the cutoffs, `5 ≤ nA`) and the program's declared register `dim = ctrl + 1 + recSlots`; at the assumed point (`cm = 44`, `nA = 2048`, `ehL = 1024`, cutoffs `2^1031`, `2^1017`) at least `0.9958` (`bv_source_success_at_assumed`), the premises RSA-2048's factorisation, its logarithm and the period guard.

[SharedLoop](SharedLoop.lean): the parsed cycle's body is the shared recycled-window loop's window: Beverland's readout window is the shared `qpeRead` (`bvWindowCom_eq_qpeRead`) and its width `min 5 (nA + ehL − 5m)` is `qpeW 5 (nA + ehL) m` (`bv_cycle_is_qpe_window`).
