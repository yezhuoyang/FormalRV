(* The Lean witness of a residue system: its modules, by file name.

     ChunkNNN       some hundred Lucas certificates each
     Primes         the primes, their primitive roots, and the bounds of their product
     Distinct       an index is determined by its prime
     Multipliers    the window products and the windowed prime condition
     Logs           the window discrete-log table

   The theorem names of each module are its own: two modules of different instances state different facts about different
   constants. *)

let modules (s : Residue_system.t) : (string * string) list =
  List.init (Array.length s.chunks) (fun i -> (Residue_system.chunk_name i, Chunk_module.text s i))
  @ [
      ("Primes", Primes_module.text s);
      ("Distinct", Distinct_module.text s);
      ("Multipliers", Multipliers_module.text s);
      ("Logs", Logs_module.text s);
    ]
