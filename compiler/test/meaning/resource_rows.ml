(* The `resource` row of a unit says how many measurements, frame updates and magic states it takes at most, and the
   largest synthesis error.  Here they are counted in the statements that run at some sizes, together with those of
   the arm of an `if` that is not taken. *)
open Formalrv_compile
open Gexpr
open Qppm_ast

type row = { unit_ : string; counts : (string * gexpr) list; exact : bool }

let sum_sign = "(\xce\xa3 "

(* A bounded sum `(Σ v < n . e)` is no index, so the reader of indices does not know it. *)
let rec expression (text : string) : gexpr =
  match Factory_rate.find_sub sum_sign text with
  | None -> Qppm_parse.parse_expr text
  | Some start ->
      let from i s = String.sub s i (String.length s - i) in
      let rest = from (start + String.length sum_sign) text in
      let close = Option.get (Qppm_parse.match_close rest) in
      let cut mark s =
        match Qppm_parse.split_top_str mark s with [ a; b ] -> (a, b) | _ -> failwith ("not a sum: " ^ s)
      in
      let v, range = cut " < " (String.sub rest 0 close) in
      let bound, term = cut " . " range in
      let name = Printf.sprintf "sum%d" start in
      let around = expression (String.sub text 0 start ^ name ^ from (close + 1) rest) in
      Prog.subst_e [ (name, Sum (v, expression bound, expression term)) ] around

(* `resource   { meas: 6·n, frame: n, magicT: 0, synthEps: 0, bound: exact }` *)
let row unit_ line : row =
  let first = String.index line '{' + 1 in
  let field text =
    match String.index_opt text ':' with
    | Some i -> (String.trim (String.sub text 0 i), String.sub text (i + 1) (String.length text - i - 1))
    | None -> failwith ("not a field of a resource row: " ^ text)
  in
  (* the names of the compiler's own variables, which a source may not use *)
  let plain = Str.global_replace (Str.regexp_string "rv_") "v_" in
  let fields =
    List.map field (String.split_on_char ',' (String.sub line first (String.rindex line '}' - first)))
  in
  let label, counts = List.partition (fun (key, _) -> key = "bound") fields in
  {
    unit_;
    counts = List.map (fun (key, e) -> (key, expression (plain e))) counts;
    exact = List.exists (fun (_, value) -> String.trim value = "exact") label;
  }

(** The rows in the text of a `.qppm` file. *)
let rows (text : string) : row list =
  let _, rows =
    List.fold_left
      (fun (unit_, rows) line ->
        match String.split_on_char ' ' (String.trim line) with
        | [ "spec"; name ] -> (String.sub name 0 (String.length name - 1), rows)
        | "resource" :: _ -> (unit_, row unit_ line :: rows)
        | _ -> (unit_, rows))
      ("", []) (String.split_on_char '\n' text)
  in
  List.rev rows

(* what the statements take, under the keys of a row *)
let taken (statements : Statements.statement list) : (string * int) list =
  let sum f = List.fold_left (fun n (s : Statements.statement) -> n + f s.what) 0 statements in
  let value = Index_range.value ~tables:Statements.tables [] in
  [
    ("meas", sum (function Meas _ | MeasP (_ :: _, _) -> 1 | _ -> 0));
    ("frame", sum (function FrameP _ | FrameC _ -> 1 | _ -> 0));
    ( "magicT",
      sum (function PrepMagic (species, _) when species <> YPlus -> 1 | PpmRot r -> value r.pmagic | _ -> 0)
    );
    ("synthEps", sum (function PpmRot r -> value (Arr ("synthEps", r.pexp)) | _ -> 0));
  ]

(* No loop or call in a loop: then nothing has a number of trips that depends on a loop around it, and the compiler
   has no reason to say more than is taken. *)
let rec flat ?(in_loop = false) = function
  | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) ->
      (not in_loop) && flat ~in_loop:true b
  | Call _ -> not in_loop
  | App (a, b) | Ite (_, a, b) -> flat ~in_loop a && flat ~in_loop b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> flat ~in_loop b
  | _ -> true

(** What is wrong with a row of the compiled [text], whose program is [file]: the program's row at [params],
    and the rows of its gadgets at a few values of their own parameters. *)
let wrong ~params (text : string) (file : qppm_file) : string option =
  let gadgets_flat = List.for_all (fun g -> flat g.gbody) file.gadgets in
  let check r env body =
    let exact = r.exact || (gadgets_flat && flat body) in
    let said = List.map (fun (key, e) -> (key, Index_range.value ~tables:Statements.tables env e)) r.counts in
    List.find_map
      (fun (key, n) ->
        match List.assoc_opt key said with
        | Some m when m = n || (m > n && not exact) -> None
        | Some m -> Some (Printf.sprintf "the row of %s says `%s: %d`, and it is %d" r.unit_ key m n)
        | None -> Some (Printf.sprintf "the row of %s has no `%s`" r.unit_ key))
      (taken (Statements.run ~every_arm:true ~params { file with prog_body = Some body }))
  in
  List.find_map
    (fun r ->
      if r.unit_ = "program" then check r params (Option.get file.prog_body)
      else
        let g = Option.get (find_gadget file r.unit_) in
        List.find_map
          (fun first ->
            let values = List.mapi (fun i v -> (v, (first + i) mod 4)) g.gparams in
            check r (values @ params) (Call (g.gname, List.map (fun (_, n) -> Lit n) values, MapId)))
          [ 0; 1; 2; 3 ])
    (rows text)
