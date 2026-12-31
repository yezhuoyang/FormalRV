(* A quantum error-correcting code as the user declares it.  Every number that the compiler derives from a code
   (the rounds of an extraction, the width of a syndrome band, the ancillas of a merge, the [[n,k,d]] of a merged
   block) is a function of this record. *)

include Pauli_operator
include Code_block
include Surface_blocks
include Code_checks
include Code_registry
