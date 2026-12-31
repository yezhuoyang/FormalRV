(* What the round-block check (L2b) reads: the listing, the `.qec` it was lowered from, and the tables it fills. *)

open Gexpr
open Listing_walk
module S = Sys_ast
module M = Sysc_machine

type t = {
  machine : M.t;
  code : Code.block; (* the file's code: every logical-ancilla block has it *)
  q : Qec_ast.qec_file;
  f : S.sys_file;
  families : Data_register.family list;
  register_width : idx Lazy.t;
  header_prints_width : bool Lazy.t (* B3: the program header prints the data width of the `.qec` layout *);
  goals : Block_goals.t;
  gadgets : (string, S.gadget) Hashtbl.t;
  bodies : (string, S.prog) Hashtbl.t;
  site_literals : (string, (string * idx) list) Hashtbl.t Lazy.t;
  summaries : (string, (idx * idx) list option) Hashtbl.t (* what a call may give back (`Given_back`) *);
  reserved_name : string option;
  (* a name of L2b's reserved form in the listing *)
  (* the windows proved apart from an operation in space, and the trips proved in sequence *)
  apart : (string, bool) Hashtbl.t;
      (* the side (below or above a window) an operation was last proved on, and the side of the attempt before *)
  side_of : (int * string, bool) Hashtbl.t;
  mutable side_last : bool;
  mutable names_made : int; (* names made for loops, and how many of them were not new *)
  names_taken : int ref;
  trace : bool;
}

(* A formal every call of its gadget passes one literal, as an equality (G25 F30: a call that the streaming pass
   moved into a hot family, `cx(2, 4, 1) @ shift(4)`, names its window through its formals and its data base).
   A gadget runs only through its calls (`S.Call`, the listing's one way of running a gadget), so the fact holds
   wherever the unit runs; a gadget with no call reads none. *)
let site_literals (f : S.sys_file) : (string, (string * idx) list) Hashtbl.t =
  let sites : (string, idx list) Hashtbl.t = Hashtbl.create 64 in
  let rec walk = function
    | S.Skip | S.Op _ -> ()
    | S.Seq (a, b) ->
        walk a;
        walk b
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> walk b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> walk b) arms
    | S.Call (n, args, _) -> Hashtbl.add sites n (List.map fold args)
  in
  walk f.S.body;
  List.iter (fun (g : S.gadget) -> walk g.S.gbody) f.S.gadgets;
  let values = Hashtbl.create 64 in
  List.iter
    (fun (g : S.gadget) ->
      match Hashtbl.find_all sites g.S.gname with
      | [] -> ()
      | calls ->
          let fixed =
            List.filteri (fun i _ -> i < List.length g.S.gformals) g.S.gformals
            |> List.mapi (fun i x -> (i, x))
            |> List.filter_map (fun (i, x) ->
                   match List.map (fun args -> List.nth_opt args i) calls with
                   | Some (Lit v) :: rest when List.for_all (( = ) (Some (Lit v))) rest -> Some (x, Lit v)
                   | _ -> None)
          in
          Hashtbl.replace values g.S.gname fixed)
    f.S.gadgets;
  values

(* N5: a name of L2b's reserved form anywhere in the listing: a file parameter, the program
   header, and of every gadget its formals, its header's frame and span, its loop binders,
   and every numeric field of its body (times, counts, sites, workspaces, record bands, loop
   bounds and periods, selectors, call arguments: Sys_ast.map_indices visits them all).  L2b
   reads callees' spans, frames and bodies, so the guard is on the whole listing: with such
   a name no unit proves anything. *)
let reserved_name (f : S.sys_file) : string option =
  let hit = ref None in
  let name v = if !hit = None && Expand_env.has_prefix "rv_l2b" v then hit := Some v in
  let ex (e : idx) = List.iter name (Sysc_ir.expr_vars e) in
  let rec binders = function
    | S.ForRange (v, _, _, _, b) ->
        name v;
        binders b
    | S.Seq (a, b) ->
        binders a;
        binders b
    | S.Guard (_, b) | S.GuardNot (_, b) -> binders b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> binders b) arms
    | _ -> ()
  in
  let unit_names (formals : string list) (tot : S.totals) (span : idx) (body : S.prog) =
    List.iter name formals;
    List.iter ex [ tot.S.t_data; tot.S.t_anc; tot.S.t_c; tot.S.t_syn; span ];
    binders body;
    ignore
      (S.map_indices
         (fun e ->
           ex e;
           e)
         body)
  in
  List.iter name f.S.params;
  List.iter (fun (g : S.gadget) -> unit_names g.S.gformals g.S.gtotals g.S.gspan g.S.gbody) f.S.gadgets;
  unit_names [] f.S.ftotals (Lit 0) f.S.body;
  !hit

let create ~(machine : M.t) ~(code : Code.block) (q : Qec_ast.qec_file) (f : S.sys_file) : t =
  let gadgets = Hashtbl.create 64 in
  List.iter (fun (g : S.gadget) -> Hashtbl.replace gadgets g.S.gname g) f.S.gadgets;
  {
    machine;
    code;
    q;
    f;
    families = Data_register.families q;
    register_width = lazy (Data_register.width q);
    header_prints_width = lazy (Data_register.header_prints_width q f);
    gadgets;
    goals = Block_goals.create ();
    bodies = Hashtbl.create 64;
    site_literals = lazy (site_literals f);
    summaries = Hashtbl.create 16;
    reserved_name = reserved_name f;
    apart = Hashtbl.create 256;
    side_of = Hashtbl.create 256;
    side_last = false;
    names_made = 0;
    names_taken = ref 0;
    trace = Sys.getenv_opt "SYSC_L2B_TRACE" = Some "1";
  }

let gadget (env : t) (callee : string) : S.gadget =
  match Hashtbl.find_opt env.gadgets callee with
  | Some g -> g
  | None -> refusal "a call of `%s`, which the listing does not define" callee

let body_of (env : t) (g : S.gadget) : S.prog =
  match Hashtbl.find_opt env.bodies g.S.gname with
  | Some b -> b
  | None ->
      let b = Sys_census.gadget_body_for_export ~gadgets:env.f.S.gadgets g in
      Hashtbl.replace env.bodies g.S.gname b;
      b

(* a callee's formals bound to a call's arguments *)
let bind (g : S.gadget) (args : idx list) : (string * idx) list =
  if List.length g.S.gformals <> List.length args then
    refusal "a call of `%s` passes %d arguments for %d formals" g.S.gname (List.length args)
      (List.length g.S.gformals);
  List.combine g.S.gformals args

let span_at (env : t) (callee : string) (args : idx list) : idx =
  let g = gadget env callee in
  fold (subst_idx (bind g args) g.S.gspan)
