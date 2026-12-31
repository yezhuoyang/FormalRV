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
  let rec scan = function
    | Skip | Call _ -> Ok ()
    | Seq (a, b) -> ( match scan a with Ok () -> scan b | Error _ as e -> e)
    | ForRange (_, _, _, body) | Guard (_, body) -> scan body
    | Stmt (PpmRot r) ->
        if fold r.rrounds <> Lit (Code.rounds code) then
          Error "rotation extraction rounds must equal the declared code rounds"
        else bands r.ranc r.rbits
    | Stmt _ -> Ok ()
  in
  let rec gadgets = function
    | [] -> scan file.body
    | g :: rest -> ( match scan g.gbody with Ok () -> gadgets rest | Error _ as e -> e)
  in
  gadgets file.gadgets
