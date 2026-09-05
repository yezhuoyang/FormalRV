(** Verification boundary for the emitted canonical-product protocol.

    Executable lowering lives in Rules2.merge_circuit. The former, unused
    OCaml matrix builder and split-fixup convention have been removed: neither
    described or certified that circuit. *)
let coverage_note (_ : Code.block) (_ : int) (_ : int list) : string option =
  Some
    "FORMALIZATION BOUNDARY: Compile/CanonicalProduct.lean proves the generic CSS check construction; Compile/MergedRank.lean proves the independent-support rank result; QEC/Semantics/CanonicalSurgery.lean proves the ideal Hermitian-P measurement instrument. These do not yet certify the full OCaml lowering, emitted artifact linkage, decoding, or fault tolerance."
