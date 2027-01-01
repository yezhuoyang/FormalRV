(* Linear forms for sound disjointness tests of symbolic addresses.

   An index is split as `sig + c`: `c` a literal, `sig` a canonical sum of
   `coefficient * atom`.  An atom is a variable, or any subexpression that is
   not addition or multiplication by a literal.  In particular a truncated
   subtraction is an atom: reading `n - 1` as n minus one would claim
   `n - 1 <> n - 2`, which is false at n = 0.

   Two addresses with the same `sig` differ by exactly the difference of their
   constants.  Addresses with different `sig`s may be equal; callers must treat
   them as possibly overlapping. *)

open Linear_terms
open Linear_facts
open Farkas_certificates
open Linear_bounds
open Address_separation
open Exact_forms
open Polynomial_forms

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  Address_separation.reset ();
  Conditional_facts.reset ();
  Exact_forms.reset ();
  Farkas_certificates.reset ();
  Linear_bounds.reset ();
  Linear_facts.reset ();
  Linear_terms.reset ();
  Polynomial_forms.reset ()

(* SYSC_P5_STATS=1: the sizes of this module's memos and the heap, for a long pass's memory *)
let memo_stats () =
  let st = Gc.quick_stat () in
  Printf.sprintf
    "heap %d MB; poly %d exact %d fact %d simp %d split %d atom_expr %d monus_parts %d node_ids %d div %d \
     prod %d monus_atoms %d tf %d ge %d geq %d farkas %d along %d separated %d gen_parent %d cert %d sig %d"
    (st.Gc.heap_words * 8 / 1048576)
    (PhysMemo.length poly_memo) (PhysMemo.length exact_memo) (PhysMemo.length fact_memo)
    (PhysMemo.length simp_memo) (Hashtbl.length split_memo) (Hashtbl.length atom_expr)
    (Hashtbl.length monus_parts) (Phys.length node_ids) (Hashtbl.length div_atoms) (Hashtbl.length prod_atoms)
    (Hashtbl.length monus_atoms) (Hashtbl.length tf_memo) (Hashtbl.length ge_memo) (Hashtbl.length geq_memo)
    (Hashtbl.length farkas_memo) (Hashtbl.length along_memo) (Hashtbl.length separated_memo)
    (Hashtbl.length gen_parent) (Hashtbl.length cert_seen) (Hashtbl.length sig_terms_memo)

(* SYSC_P5_STATS=2: the memory each large memo reaches (a value shared with the program is counted in
   each table that reaches it), and the bytes of the string keys of the atom tables *)
let memo_sizes () =
  let mb x = Obj.reachable_words (Obj.repr x) * 8 / 1048576 in
  let key_bytes t = Hashtbl.fold (fun k _ n -> n + String.length k) t 0 in
  Printf.sprintf
    "MB: poly %d exact %d fact %d simp %d atom_expr %d (keys %d) monus_parts %d (keys %d) node_ids %d opaque \
     %d split %d sig %d geq %d farkas %d along %d separated %d tf %d ge %d"
    (mb poly_memo) (mb exact_memo) (mb fact_memo) (mb simp_memo) (mb atom_expr)
    (key_bytes atom_expr / 1048576)
    (mb monus_parts)
    (key_bytes monus_parts / 1048576)
    (mb node_ids) (mb opaque_ids) (mb split_memo) (mb sig_terms_memo) (mb geq_memo) (mb farkas_memo)
    (mb along_memo) (mb separated_memo) (mb tf_memo) (mb ge_memo)
