(* Every name of a source file, so that a new one captures nothing. *)

open Gexpr
open Prog

type t = { used : (string, unit) Hashtbl.t; mutable next : int }

let is_used names v = Hashtbl.mem names.used v
let add names v = Hashtbl.replace names.used v ()

let rec add_expr names = function
  | Var v -> add names v
  | Lit _ -> ()
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) ->
      List.iter (add_expr names) [ a; b ]
  | Arr (table, e) | TableMax (table, e) ->
      add names table;
      add_expr names e
  | IfLt (a, b, c, d) -> List.iter (add_expr names) [ a; b; c; d ]
  | RecBand (a, b, c) -> List.iter (add_expr names) [ a; b; c ]
  | Sum (v, n, b) ->
      add names v;
      List.iter (add_expr names) [ n; b ]

(* The names a statement binds or calls, its expressions and its bodies. *)
let parts = function
  | CSkip -> ([], [], [])
  | CX_ q | CH q -> ([], [ q ], [])
  | CCXg (a, b) | CRz (a, b) | CMeasure (a, b) -> ([], [ a; b ], [])
  | CCCX (a, b, c) -> ([], [ a; b; c ], [])
  | CSeq (a, b) -> ([], [], [ a; b ])
  | CCtrl (e, b) | CEmbed (e, b) | CCif (e, b) -> ([], [ e ], [ b ])
  | CCifPar (v, n, s, p, b) -> ([ v ], n :: s :: Prog_check.pred_exprs p, [ b ])
  | CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) -> ([ v ], [ lo; hi ], [ b ])
  | CForRangeDown (v, hi, b) -> ([ v ], [ hi ], [ b ])
  | CIte (p, a, b) -> ([], Prog_check.pred_exprs p, [ a; b ])
  | CCall (callee, actuals, map) -> ([ callee ], actuals @ Prog_check.map_exprs map, [])

let rec add_body names body =
  let own, exprs, bodies = parts body in
  List.iter (add names) own;
  List.iter (add_expr names) exprs;
  List.iter (add_body names) bodies

(** The names of [file], those of its sums included. *)
let of_file (file : prog_file) =
  let names = { used = Hashtbl.create 128; next = 0 } in
  List.iter (add names) file.fparams;
  List.iter
    (fun g ->
      List.iter (add names) (g.dname :: g.dparams);
      List.iter (add_expr names) [ g.dwidth; g.dcwidth ];
      add_body names g.dbody)
    file.fgadgets;
  List.iter
    (fun p ->
      List.iter (add_expr names) [ p.pqubits; p.precords ];
      add_body names p.pbody)
    file.fprograms;
  names

(** A binder's new name, `mapLocal0`, `mapLocal1`, …: the next that the file does not use. *)
let rec fresh names =
  let v = "mapLocal" ^ string_of_int names.next in
  names.next <- names.next + 1;
  if is_used names v then fresh names
  else begin
    add names v;
    v
  end

(** The name of a gadget made from [stem]. *)
let fresh_gadget names stem =
  let rec choose i =
    let candidate = stem ^ "_" ^ string_of_int i in
    if is_used names candidate then choose (i + 1) else candidate
  in
  let name = choose 0 in
  add names name;
  name
