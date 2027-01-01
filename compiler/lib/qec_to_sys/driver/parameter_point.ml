(* The parameter point of a compile (`--point`): the obligations a symbolic check leaves open are decided there.
   The caller sets it before a compile. *)

open Gexpr

let point : (string * int) list option ref = ref None

(* the point's tables given entry by entry (`T=[a, b, ...]`), for `set-bits`; the caller sets it before a compile *)
let point_tables : (string * int array) list ref = ref []

(* the point's other entries as written (a certificate's digest, `TcertMd5=<hex>`, for `table-cert`) *)
let point_texts : (string * string) list ref = ref []

(* the value of an index at a point; None: it reads a name the point does not give *)
let value (pt : (string * int) list) (e : idx) : int option =
  try Some (idx_eval (fun x -> List.assoc x pt) (fold e)) with _ -> None
