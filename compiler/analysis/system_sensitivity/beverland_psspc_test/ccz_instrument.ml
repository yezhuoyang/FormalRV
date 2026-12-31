(* The four-T CCZ on ancillas, as a source program with one switch per correction. *)

open Formalrv_compile
open Gexpr

(* Exact coherent columns use the existing shared source instrument engine
   and the actual Jones body, not another state-vector evaluator. The source
   parity probe spells out nondestructive ZZ; the emitted helper below is
   independently checked for its matching three parity/correction slots. *)
let ccz_source ?(negative = 0) ~copy_correction ~data_correction ~jones_correction () =
  let open Prog in
  let seq = Jones_toffoli.seq and q i = Lit i in
  let coupling i =
    seq
      [
        CCXg (q i, q 7);
        CCXg (q (3 + i), q 7);
        CMeasure (q 7, q i);
        CCif (q i, CX_ (q 7));
        (if copy_correction then CCif (q i, CX_ (q (3 + i))) else CSkip);
        (if negative land (1 lsl i) <> 0 then CX_ (q (3 + i)) else CSkip);
      ]
  in
  let jones = Jones_toffoli.body ~a:(q 3) ~b:(q 4) ~target:(q 5) ~scratch:(q 6) ~record:(q 3) in
  let rec mutate = function
    | CCif (_, CCtrl _) when not jones_correction -> CSkip
    | CSeq (a, b) -> CSeq (mutate a, mutate b)
    | c -> c
  in
  let release i =
    seq
      [
        CH (q (3 + i));
        CMeasure (q (3 + i), q (4 + i));
        (if data_correction then CCif (q (4 + i), CRz (q i, q 0)) else CSkip);
        CCif (q (4 + i), CX_ (q (3 + i)));
      ]
  in
  seq
    (List.init 3 (fun i -> CH (q (3 + i)))
    @ List.init 3 coupling
    @ [ CH (q 5); mutate jones; CH (q 5) ]
    @ List.init 3 release)

let exact = ccz_source ~copy_correction:true ~data_correction:true ~jones_correction:true ()
