(* The names that the indices of a listing read. *)

open Gexpr
open Sys_ast

(* The names of an index, each in the order of its first use: its scalars and its tables. A table's name is not a
   scalar: an index reads `t[k]`, and a witness that gives `t` a number gives nothing. *)
module Nodes = Gexpr.BoundedIndexMemo

type t = {
  mutable free : string list; (* the scalars that no formal and no loop binds, the latest first *)
  seen : (string, unit) Hashtbl.t;
  tables : (string, unit) Hashtbl.t;
  binders : (string, unit) Hashtbl.t; (* of the loops *)
  visited : (string list * string list) Nodes.t;
      (* the names of an index do not depend on its scope: clocks that many loops share are walked once.  The memo is
         bounded, and emptied for each gadget: similar clocks of other gadgets would only make its chains long *)
}

let union left right = left @ List.filter (fun name -> not (List.mem name left)) right

let rec of_index (t : t) (e : idx) : string list * string list =
  match Nodes.find_opt t.visited e with
  | Some names -> names
  | None ->
      let names =
        match e with
        | Lit _ -> ([], [])
        | Var v -> ([ v ], [])
        | Arr (table, e) | TableMax (table, e) ->
            let scalars, tables = of_index t e in
            (scalars, union [ table ] tables)
        | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
            let sa, ta = of_index t a and sb, tb = of_index t b in
            (union sa sb, union ta tb)
        | Sum (v, n, body) ->
            (* the binder is bound in the body only *)
            let sn, tn = of_index t n and sb, tb = of_index t body in
            (union sn (List.filter (fun x -> x <> v) sb), union tn tb)
        | IfLt _ | RecBand _ -> Gexpr.no_index_image e
      in
      Nodes.add t.visited e names;
      names

let index (t : t) (bound : string list) (e : idx) : unit =
  let scalars, tables = of_index t e in
  List.iter
    (fun v ->
      if (not (List.mem v bound)) && not (Hashtbl.mem t.seen v) then begin
        Hashtbl.replace t.seen v ();
        t.free <- v :: t.free
      end)
    scalars;
  List.iter (fun name -> Hashtbl.replace t.tables name ()) tables

let operation (t : t) bound (o : op) : unit =
  let index = index t and indices = List.iter (index t bound) in
  List.iter (fun (binder, e) -> index (Option.to_list binder @ bound) e) (kind_indices o.kind);
  index bound o.at;
  List.iter (fun s -> indices (site_indices s)) (o.sites @ o.work @ o.consumes);
  List.iter (fun b -> indices (band_indices b)) (o.writes @ o.reads)

let rec program (t : t) bound : prog -> unit = function
  | Skip -> ()
  | Op o -> operation t bound o
  | Seq (a, b) ->
      program t bound a;
      program t bound b
  | ForRange (v, lo, hi, period, body) ->
      (* the period is the clock's step, which may read the binder *)
      Hashtbl.replace t.binders v ();
      index t bound lo;
      index t bound hi;
      index t (v :: bound) period;
      program t (v :: bound) body
  | Guard (bands, body) | GuardNot (bands, body) ->
      List.iter (fun b -> List.iter (index t bound) (band_indices b)) bands;
      program t bound body
  | Case (selector, arms) ->
      index t bound selector;
      List.iter (fun (_, body) -> program t bound body) arms
  | Call (_, arguments, at) ->
      List.iter (index t bound) arguments;
      index t bound at

let totals (t : t) bound (x : totals) : unit = List.iter (index t bound) [ x.t_data; x.t_anc; x.t_c; x.t_syn ]

let of_file (f : sys_file) : t =
  let t =
    {
      free = [];
      seen = Hashtbl.create 64;
      tables = Hashtbl.create 8;
      binders = Hashtbl.create 32;
      visited = Nodes.create 128;
    }
  in
  List.iter
    (fun (g : gadget) ->
      Nodes.clear t.visited;
      Compile_profile.stage ("SysProg free names " ^ g.gname) (fun () ->
          totals t g.gformals g.gtotals;
          index t g.gformals g.gspan;
          program t g.gformals g.gbody))
    f.gadgets;
  Nodes.clear t.visited;
  totals t [] f.ftotals;
  program t [] f.body;
  t
