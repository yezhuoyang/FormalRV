(* Structural parameter and call admission. This walk never evaluates a witness
   or unrolls a loop: a zero-trip witness cannot hide an ill-scoped body. Storage
   disjointness and numerical bounds remain the separate SSA/resource checks. *)
open Gexpr
open Sys_ast

exception Invalid of string

module Names = Set.Make (String)

module Expressions = Hashtbl.Make (struct
  type t = idx

  (* The cached name set and exact syntax interning depend only on syntax.
     Coalesce copied subexpressions as well as physically shared DAG nodes. *)
  let equal = Gexpr.equal_shared

  (* Sample both children. The generic bounded structural hash may spend its
     entire budget in a common left clock prefix, putting every right offset
     into one collision chain despite their different immutable expressions. *)
  let hash = function
    | Add (a, b) -> Hashtbl.hash (0, Hashtbl.hash a, Hashtbl.hash b)
    | Sub (a, b) -> Hashtbl.hash (1, Hashtbl.hash a, Hashtbl.hash b)
    | Mul (a, b) -> Hashtbl.hash (2, Hashtbl.hash a, Hashtbl.hash b)
    | Pow (a, b) -> Hashtbl.hash (3, Hashtbl.hash a, Hashtbl.hash b)
    | Div (a, b) -> Hashtbl.hash (4, Hashtbl.hash a, Hashtbl.hash b)
    | Mod (a, b) -> Hashtbl.hash (5, Hashtbl.hash a, Hashtbl.hash b)
    | e -> Hashtbl.hash e
end)

let reject where fmt = Printf.ksprintf (fun message -> raise (Invalid (where ^ ": " ^ message))) fmt

let unique where names =
  let rec go seen = function
    | [] -> ()
    | name :: rest ->
        if List.mem name seen then reject where "duplicate declaration `%s`" name;
        go (name :: seen) rest
  in
  go [] names

(* A conservative whole-body name test for newly inserted wrappers. Inner binders
   are included: even an unused nested declaration must not be shadowed. The work
   list handles long sequence spines without using the OCaml call stack. *)
let mentions_name name body =
  let index = mention_test name in
  let band b = index b.rbase || index b.rlen in
  let site s = index s.sidx || Option.fold ~none:false ~some:index s.shi in
  let kind = function
    | Gate1q _ | Gate2q _ | Measure _ | Route | RequestMagic _ | PauliFrameUpdate | PauliFrameTable
    | Premise _ ->
        false
    | RequestAncilla n | ReleaseAncilla n | DecodeSyndrome n -> index n
    | DecodeSyndromeInput (n, input) -> index n || index input
    | DecodeSyndromeStreamed (n, b, w) -> index n || index b || index w
    | IdleExtract (n, r) -> index n || index r
    | PpmRotate r -> List.exists index [ r.pexp; r.pmagic; r.prounds; r.pbits ]
    | ParityRecord (v, n, m, bd, bits) ->
        v = name || List.exists index ([ n; m; bits ] @ List.concat_map (fun b -> [ b.rbase; b.rlen ]) bd)
  in
  let rec walk = function
    | [] -> false
    | Skip :: rest -> walk rest
    | Seq (a, b) :: rest -> walk (a :: b :: rest)
    | ForRange (v, lo, hi, period, body) :: rest ->
        v = name || List.exists index [ lo; hi; period ] || walk (body :: rest)
    | (Guard (bands, body) | GuardNot (bands, body)) :: rest -> List.exists band bands || walk (body :: rest)
    | Case (sel, arms) :: rest -> index sel || walk (List.map snd arms @ rest)
    | Call (_, args, at) :: rest -> List.exists index (at :: args) || walk rest
    | Op op :: rest ->
        index op.at || kind op.kind
        || List.exists site (op.sites @ op.work @ op.consumes)
        || List.exists band (op.reads @ op.writes)
        || walk rest
  in
  walk [ body ]

let validate (file : sys_file) =
  Compile_profile.snapshot "FORMALRV_SYSTEM_SCOPE_INPUT" file;
  unique "parameters" file.params;
  unique "witness" (List.map fst file.witness);
  List.iter
    (fun (name, value) ->
      if not (List.mem name file.params) then reject "witness" "undeclared parameter `%s`" name;
      if value < 0 then reject "witness" "negative value for `%s`" name)
    file.witness;
  unique "gadgets" (List.map (fun g -> g.gname) file.gadgets);
  let expressions = BoundedIndexMemo.create 256 in
  let rec required where expression =
    match BoundedIndexMemo.find_opt expressions expression with
    | Some names -> names
    | None ->
        let names =
          match expression with
          | Lit n ->
              if n < 0 then reject where "negative natural-number literal %d" n;
              Names.empty
          | Var name -> Names.singleton name
          | Arr (_, index) | TableMax (_, index) -> required where index
          | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
              Names.union (required where a) (required where b)
          | Sum (w, n, b) -> Names.union (required where n) (Names.remove w (required where b))
          | IfLt _ | RecBand _ -> Gexpr.no_index_image expression
        in
        BoundedIndexMemo.add expressions expression names;
        names
  in
  let expr where scope expression =
    (* The immutable free-name set is scope-independent. Check its containment
       at every use, including zero-trip bodies; never cache an acceptance from
       a different gadget or loop. This avoids walking shared clocks again for
       every enclosing scalar scope. Negative literals are still inspected. *)
    Names.iter
      (fun name -> if not (Names.mem name scope) then reject where "unbound parameter `%s`" name)
      (required where expression)
  in
  let band where scope b =
    expr where scope b.rbase;
    expr where scope b.rlen
  in
  let totals where scope t =
    (* This existing library marker is an unresolved width obligation, never an
       executable parameter. It is permitted only as an entire register bound. *)
    List.iter
      (function Var "rv_datawidth" -> () | e -> expr where scope e)
      [ t.t_data; t.t_anc; t.t_c; t.t_syn ]
  in
  let rec program where scope = function
    | Skip -> ()
    | Seq (a, b) ->
        program where scope a;
        program where scope b
    | ForRange (binder, lo, hi, period, body) ->
        List.iter (expr (where ^ "/loop bounds") scope) [ lo; hi ];
        expr (where ^ "/loop step") (Names.add binder scope) period;
        if Names.mem binder scope then reject where "loop binder `%s` shadows an active parameter" binder;
        program (where ^ "/" ^ binder) (Names.add binder scope) body
    | Guard (reads, body) | GuardNot (reads, body) ->
        List.iter (band where scope) reads;
        program (where ^ "/guard") scope body
    | Case (sel, arms) ->
        (* a record case's selector is its arms' band, checked with them (Sys_lines.record_case) *)
        if Sys_lines.record_case sel arms = None then expr where scope sel;
        List.iter (fun (k, b) -> program (where ^ "/case " ^ string_of_int k) scope b) arms
    | Call (name, args, at) ->
        (match List.find_opt (fun g -> g.gname = name) file.gadgets with
        | None -> reject where "unknown gadget `%s`" name
        | Some g ->
            if List.length args <> List.length g.gformals then
              reject where "call `%s` has %d arguments, expected %d" name (List.length args)
                (List.length g.gformals));
        List.iter (expr (where ^ "/call " ^ name) scope) (at :: args)
    | Op op -> (
        let index = expr where scope in
        index op.at;
        List.iter
          (fun site ->
            index site.sidx;
            Option.iter index site.shi)
          (op.sites @ op.work @ op.consumes);
        List.iter (band where scope) (op.reads @ op.writes);
        match op.kind with
        | Gate1q _ | Gate2q _ | Measure _ | Route | RequestMagic _ | PauliFrameUpdate | PauliFrameTable
        | Premise _ ->
            ()
        | RequestAncilla n | ReleaseAncilla n | DecodeSyndrome n -> index n
        | DecodeSyndromeInput (n, input) ->
            index n;
            index input
        | DecodeSyndromeStreamed (n, b, w) ->
            index n;
            index b;
            index w
        | IdleExtract (n, r) ->
            index n;
            index r
        | PpmRotate r -> List.iter index [ r.pexp; r.pmagic; r.prounds; r.pbits ]
        | ParityRecord (v, n, m, bd, bits) ->
            index n;
            index bits;
            if Names.mem v scope then reject where "parity binder `%s` shadows an active parameter" v;
            List.iter (expr where (Names.add v scope)) (m :: List.concat_map (fun b -> [ b.rbase; b.rlen ]) bd)
        )
  in
  List.iter
    (fun gadget ->
      Compile_profile.stage ("system scope " ^ gadget.gname) (fun () ->
          (* Each definition is an independent scalar environment. Retaining every
       earlier definition's structurally similar clocks only grows identity
       hash collision chains; no acceptance is transported across definitions. *)
          BoundedIndexMemo.clear expressions;
          unique gadget.gname gadget.gformals;
          let scope = Names.of_list (gadget.gformals @ file.params) in
          expr (gadget.gname ^ "/span") scope gadget.gspan;
          totals (gadget.gname ^ "/bounds") scope gadget.gtotals;
          program gadget.gname scope gadget.gbody))
    file.gadgets;
  let scope = Names.of_list file.params in
  BoundedIndexMemo.clear expressions;
  totals "program/bounds" scope file.ftotals;
  program "program" scope file.body
