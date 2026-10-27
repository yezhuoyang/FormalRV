import FormalRV.Shor.VerifiedShor.WindowedSwapLoaderWithDataClear.MultiWindowFoldCorrect
import FormalRV.Shor.VerifiedShor.WindowedSwapLoaderWithDataClear.LoaderAdapterBitExtraction
import FormalRV.Shor.VerifiedShor.WindowedSwapLoaderWithDataClear.LoadedStateEncoding
import FormalRV.Shor.VerifiedShor.WindowedSwapLoaderWithDataClear.SourceIndexArithmetic

/-!
# Multi-window multiply-add and the windowed SWAP loader

This module imports the parts that assemble the window-size-2 multi-window multiply-add and its
loaders: `MultiWindowFoldCorrect` (fold correctness and the arithmetic aggregation to
`acc + a * x`), `LoaderAdapterBitExtraction` (the multiply-add spec and the bit-extracting loader),
`LoadedStateEncoding` (the loaded-state encoding and the SWAP loader) and `SourceIndexArithmetic`
(readbacks and data clearing of the SWAP loader). All parts share the namespace
`FormalRV.Shor.VerifiedShor.Windowed`, so importers get every declaration from this one module.
-/
