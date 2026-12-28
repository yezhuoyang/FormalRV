# Shared gadgets: FullState/Top/Recycled

[Back to the shared gadgets' semantic index](../../../README.md)

A recycled-window driver prepares the runway registers once and then repeats one window: Hadamards on the window
wires, GE2021's runway multiplication by the window's power, and the semiclassical readout, which frees the wires
for the next window. These modules hold what such a driver needs before its own parse is read. Zhou2025's
`zhRecycled` and Beverland2022's driver are instances.

- [Window](Window.lean): one window's start, width, records and wires (`zStart`, `zWidth`, `zRec`), its environment
  and its lowered commands (`zWinCells`, `zLoopCom`).
- [MulFrame](MulFrame.lean): GE2021's multiplication row framed for the loop: its admitted words and its output
  outside the registers (`mulCells_pre`, `mulOut_off`, `mulOut_clrN`, `mulOut_band`).
- [Word](Word.lean): the driver's words, `zhWord = qpeWord (2^ctrl) …`, their layout (`zh_layout`) and the
  multiplication row on them (`zhWord_pre`, `zhWord_cells`, `zhWord_mult`).
- [Chain](Chain.lean): the lowered loop is the shared recycled-window loop (`loopCom_eq`, onto `qpeLoop`); the
  prefix (`prefix_state`) and the final family (`zh_chain`), for any preparations, Hadamards and multiplications
  with the rows' actions.

The argument is the shared recycled-window phase estimation in
[Semantic/Shared/Readout/Semiclassical/Recycled](../../../../../Semantic/Shared/Readout/Semiclassical/Recycled).
