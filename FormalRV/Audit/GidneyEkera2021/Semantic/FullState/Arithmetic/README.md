# GidneyEkera2021: FullState/Arithmetic

[Back to semantic index](../../README.md)

These rows lift arithmetic facts to the full state. The caller receives both the intended register update and preservation/cleanup of everything outside it.

Adders, constant addition, multiply-accumulate, the register swap, `mulFromLowConst`, `mulInPlaceConst`, `holdCtrl` and the runway add, each from its callees' parsed rows. Modules form one import chain in checked order; they read the paper source [GE2021.prog](../../../GE2021.prog).

- [Cascade](Cascade.lean)
- [ConstAdd](ConstAdd.lean)
- [HoldCtrl](HoldCtrl.lean)
- [Maj](Maj.lean)
- [MajChain](MajChain.lean)
- [MulAcc](MulAcc.lean)
- [MulFromLow](MulFromLow.lean)
- [MulInPlace](MulInPlace.lean)
- [PrepConst](PrepConst.lean)
- [RelocAdder](RelocAdder.lean)
- [RunwayAdd](RunwayAdd.lean)
- [Uma](Uma.lean)
- [UmaChain](UmaChain.lean)
