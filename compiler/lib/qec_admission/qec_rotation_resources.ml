(* Resource metadata of opaque rotation services. Symbolic band ordering remains
   a certificate obligation; this gate rejects contradictions visible statically. *)
open Qec_ast
open Gexpr

let ordered_band name (band : band) =
  (* A positive normalized difference also detects uniformly reversed symbolic
     intervals, such as [n+1,n). Unknown order still needs certification. *)
  match fold (Sub (norm (fold band.lo), norm (fold band.hi))) with
  | Lit n when n > 0 -> Error ("rotation " ^ name ^ " workspace has reversed endpoints")
  | _ -> Ok ()

let bands anc bits =
  match ordered_band "ancilla" anc with Error _ as error -> error | Ok () -> ordered_band "record" bits

let validate ~code file =
  let statement = function
    | PpmRot r ->
        if fold r.rrounds <> Lit (Code.rounds code) then
          Error "rotation extraction rounds must equal the declared code rounds"
        else bands r.ranc r.rbits
    | _ -> Ok ()
  in
  let bodies = List.map (fun g -> g.gbody) file.gadgets @ [ file.body ] in
  List.fold_left
    (fun valid s -> Result.bind valid (fun () -> statement s))
    (Ok ()) (List.concat_map statements bodies)
