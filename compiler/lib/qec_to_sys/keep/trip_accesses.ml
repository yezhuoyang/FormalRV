(* C6, trips: the cells that one trip of a loop reads and writes, as forms in the loop's index. *)

open Gexpr
module S = Sys_ast
open Canonical_keys
open Operation_keys
open Scope_order
open Trip_proofs
open Trip_times

(* an access of a loop's trip *)
type access = {
  space : string;
  key : string;  (** the space and the terms free of every index *)
  rest : (string * int) list;  (** those terms *)
  coef : int;  (** the literal part of the index's coefficient *)
  sym_coef : idx option;  (** its symbolic part *)
  inner_coefs : (string * int) list;  (** the coefficients of the nested loops' indices *)
  patch : (int * string) option;  (** a block's size and its index, injective in the loop's index *)
  first : int;
  past : int;  (** the constant range is `first` up to `past`, `past` not included *)
  writes : bool;
  exact : bool;
      (** exactly these cells on every trip (not a guarded, dispatched, nested or footprint
          over-approximation) *)
}

(* an operation, a call or a nested loop's operation over all its trips *)
type item = { label : string; starts : idx; ends : idx; accesses : access list }

(* the reading of the trips of the loop over `index` *)
type reader = {
  reading : unit_reading;
  index : string;
  mutable unread : string option;  (** the first reason for which the body cannot be compared *)
  mutable opaque : string option;
      (** the first address that the check cannot read (an index through a quotient, a remainder, a product):
          the access is never exact, the loop is listed as not compared, and its other accesses are still
          compared for a definite conflict *)
}

let reader (reading : unit_reading) (index : string) : reader =
  { reading; index; unread = None; opaque = None }

let fail (r : reader) (why : string) : unit = if r.unread = None then r.unread <- Some why

(* an atom's name mentions u as an identifier (an opaque atom, a truncated subtraction or any form
   `exact` keeps whole, is named by its printed expression) *)
let name_mentions (u : string) (x : string) : bool =
  let n = String.length x and m = String.length u in
  let ident c =
    (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '\''
  in
  let rec from i =
    i + m <= n
    && ((String.sub x i m = u && (i = 0 || not (ident x.[i - 1])) && (i + m = n || not (ident x.[i + m])))
       || from (i + 1))
  in
  from 0

(* the atom `x` reads an index of `vs` other than as itself (a product, a quotient) *)
let rec reads (vs : string list) (x : string) : bool =
  List.mem x vs
  || List.exists (fun u -> name_mentions u x) vs
  || (match Hashtbl.find_opt Linear_facts.prod_atoms x with
     | Some (a, b) -> reads vs a || reads vs b
     | None -> false)
  || (match Hashtbl.find_opt Linear_facts.div_atoms x with
     | Some (a, b) -> List.exists (fun u -> Gexpr.mentions u a || Gexpr.mentions u b) vs
     | None -> false)
  ||
  match Hashtbl.find_opt Polynomial_forms.atom_expr x with
  | Some e -> List.exists (fun u -> Gexpr.mentions u e) vs
  | None -> false

(* the expression that an atom stands for *)
let rec atom_idx (x : string) : idx =
  match Hashtbl.find_opt Linear_facts.prod_atoms x with
  | Some (a, b) -> Mul (atom_idx a, atom_idx b)
  | None -> ( match Hashtbl.find_opt Polynomial_forms.atom_expr x with Some e -> e | None -> Var x)

(* `u`, an argument that is injective in v: v + c, or W - (v + c) where W >= v + c (the subtraction
   exact on the loop's range) *)
let injective_arg ~context (v : string) (u : idx) : bool =
  match fold u with
  | Var x when x = v -> true
  | (Add (Var x, Lit _) | Add (Lit _, Var x)) when x = v -> true
  | Sub (w, ((Var x | Add (Var x, Lit _) | Add (Lit _, Var x)) as vc)) when x = v && not (Gexpr.mentions v w)
    ->
      proved_ge ~context w vc
  | _ -> false

(* `g`, injective in v: k^u (k >= 2), or a (u % m) + b (u / m) with a >= 1, m >= 1 and
   b >= a (m - 1) + 1 (two arguments with different quotients differ by at least b - a (m - 1); with
   the same quotient, by a nonzero multiple of a) *)
let injective ~context (v : string) (g : idx) : bool =
  match summands (fold g) with
  | [ Pow (Lit k, u) ] -> k >= 2 && injective_arg ~context v u
  | ss -> (
      let part = function
        | Mod (u, m) -> Some (`M (Lit 1, u, m))
        | Mul (a, Mod (u, m)) | Mul (Mod (u, m), a) -> Some (`M (a, u, m))
        | Div (u, m) -> Some (`Q (Lit 1, u, m))
        | Mul (b, Div (u, m)) | Mul (Div (u, m), b) -> Some (`Q (b, u, m))
        | _ -> None
      in
      match List.map part ss with
      | [ Some (`M (a, u, m)); Some (`Q (b, u', m')) ] | [ Some (`Q (b, u', m')); Some (`M (a, u, m)) ] ->
          u = u' && m = m'
          && (not (Gexpr.mentions v a))
          && (not (Gexpr.mentions v b))
          && (not (Gexpr.mentions v m))
          && injective_arg ~context v u && proved_ge ~context m (Lit 1) && proved_ge ~context a (Lit 1)
          && proved_ge ~context b (Add (Mul (a, Sub (m, Lit 1)), Lit 1))
      | _ -> false)

(* M F + off with literal M >= off + len and F = R + G, R reading no index and G reading v alone and
   injectively: the cells of trip v lie in block R + G(v) of M cells.  Gives M, G, R and off. *)
let patch_of ~context (v : string) (inner : string list) (e : idx) (len : int) :
    (int * string * string * int) option =
  let rec peel e off = match e with Add (x, Lit c) | Add (Lit c, x) -> peel x (off + c) | _ -> (e, off) in
  let core, off = peel (fold e) 0 in
  (* M F, the literal on either side *)
  match core with
  | (Mul (Lit m, f) | Mul (f, Lit m)) when m > 0 && off >= 0 && off + len <= m ->
      let mentions_any us s = List.exists (fun u -> Gexpr.mentions u s) us in
      let g, r = List.partition (mentions_any (v :: inner)) (summands f) in
      if g <> [] && (not (List.exists (mentions_any inner) g)) && injective ~context v (add_all g) then
        Some (m, pp (fold (add_all g)), pp (fold (add_all r)), off)
      else None
  | _ -> None

(* the access of `len` cells from `e` on, inside nested loops over `inner` *)
let access_at (r : reader) (inner : string list) (space : string) (e : idx) (len : int) (writes : bool) :
    access =
  let v = r.index in
  let terms, c = exact_of e in
  let coef u = Option.value ~default:0 (List.assoc_opt u terms) in
  let vs = v :: inner in
  let rest = List.filter (fun (x, _) -> not (List.mem x vs)) terms in
  (* v times a factor free of every index: a symbolic part of v's coefficient *)
  let sym, rest =
    List.partition
      (fun (x, _) ->
        match Hashtbl.find_opt Linear_facts.prod_atoms x with
        | Some (a, b) -> (a = v && not (reads vs b)) || (b = v && not (reads vs a))
        | None -> false)
      rest
  in
  let sym_coef =
    match sym with
    | [] -> None
    | _ ->
        Some
          (fold
             (List.fold_left
                (fun acc (x, k) ->
                  let a, b = Hashtbl.find Linear_facts.prod_atoms x in
                  Add (acc, Mul (Lit k, atom_idx (if a = v then b else a))))
                (Lit 0) sym))
  in
  let rest = List.sort compare rest in
  let linear =
    {
      space;
      key = space ^ ":" ^ String.concat "+" (List.map (fun (x, k) -> string_of_int k ^ "*" ^ x) rest);
      rest;
      coef = coef v;
      sym_coef;
      patch = None;
      inner_coefs = List.filter (fun (_, k) -> k <> 0) (List.map (fun u -> (u, coef u)) inner);
      first = c;
      past = c + len;
      writes;
      exact = true;
    }
  in
  if not (List.exists (fun (x, _) -> reads vs x) rest) then linear
  else
    match patch_of ~context:r.reading.pre v inner e len with
    | Some (m, g, block, off) ->
        {
          linear with
          key = space ^ ":patch " ^ string_of_int m ^ " " ^ block;
          rest = [];
          coef = 0;
          sym_coef = None;
          patch = Some (m, g);
          inner_coefs = [];
          first = off;
          past = off + len;
        }
    | None ->
        if r.opaque = None then
          r.opaque <- Some (Printf.sprintf "an address `%s` that reads an index other than linearly" (pp e));
        { linear with exact = false }

let of_site (r : reader) (inner : string list) (st : S.site) : access =
  let space = match st.S.sreg with S.RData -> "data" | _ -> "ancilla" in
  let len =
    match st.S.shi with
    | None -> 1
    | Some h -> (
        match Listing_walk.lit_diff h st.S.sidx with
        | Some d -> d + 1
        | None ->
            fail r (Printf.sprintf "a symbolic length `%s - %s`" (pp h) (pp st.S.sidx));
            1)
  in
  access_at r inner space st.S.sidx len true

let of_records (r : reader) (inner : string list) (writes : bool) (bd : S.rec_band) : access =
  let space =
    match bd.S.rreg with
    | S.CSyn -> "syndrome"
    | S.CRec -> "c"
    | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r
  in
  let len = fold bd.S.rlen in
  (* a length written hi + 1 - lo: its literal difference *)
  match match len with Lit n -> Some n | Sub (a, b) -> Listing_walk.lit_diff a b | _ -> None with
  | Some n -> access_at r inner space bd.S.rbase n writes
  | None ->
      fail r (Printf.sprintf "a symbolic length `%s`" (pp len));
      access_at r inner space bd.S.rbase 0 writes

let of_op (r : reader) (inner : string list) (o : S.op) : item =
  let writes_its_reads =
    match o.S.kind with
    | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ | S.DecodeSyndromeStreamed _ -> true
    | _ -> false
  in
  {
    label = Sys_lines.op_line o;
    starts = fold o.S.at;
    ends = fold (Add (o.S.at, r.reading.dur o));
    accesses =
      List.map (of_site r inner) (S.held_sites o @ o.S.work)
      @ List.map (of_records r inner true) o.S.writes
      @ List.map (of_records r inner writes_its_reads) o.S.reads;
  }

(* a call: from its time over the span it charges, on its callee's footprint (every entry written:
   the footprint does not tell reads apart) *)
let of_call (r : reader) (inner : string list) (n : string) (args : idx list) (at : idx) : item list =
  let footprint =
    Option.bind (call_span n args) (fun (g, bind, span) ->
        Option.map (fun fps -> (fps, bind, span)) (footprint_of g))
  in
  match footprint with
  | None ->
      fail r "a callee without a footprint";
      []
  | Some (fps, bind, span) ->
      let cells (space, formal, first, past) =
        match List.assoc_opt formal bind with
        | Some base ->
            Some
              {
                (access_at r inner space (fold (Add (base, Lit first))) (past - first) true) with
                exact = false;
              }
        | None ->
            fail r "a footprint on a formal the call does not bind";
            None
      in
      [
        {
          label = "call " ^ n;
          starts = fold at;
          ends = fold (Add (at, span));
          accesses = List.filter_map cells fps;
        };
      ]

let inexact : item list -> item list =
  List.map (fun it -> { it with accesses = List.map (fun a -> { a with exact = false }) it.accesses })

(* the cells of an access over the trips lo .. hi - 1 of a nested loop over `v` *)
let widen (v : string) (lo : int) (hi : int) (a : access) : access =
  match List.assoc_opt v a.inner_coefs with
  | None -> a
  | Some k ->
      let x = k * lo and y = k * (hi - 1) in
      {
        a with
        inner_coefs = List.remove_assoc v a.inner_coefs;
        first = a.first + min x y;
        past = a.past + max x y;
      }

(* The items of a body: a guarded body and every arm of a dispatch as if they ran (more items only
   add comparisons); an item of a nested loop as the hull of its trips (from its first start to its
   last end, the times never decreasing in the nested index), over literal bounds on its cells over
   every nested index, over symbolic bounds only where no address reads the nested index. *)
let rec items (r : reader) (inner : string list) (p : S.prog) : item list =
  match p with
  | S.Skip -> []
  | S.Seq _ -> List.concat_map (items r inner) (s_items p)
  | S.Op o -> [ of_op r inner o ]
  | S.Call (n, args, at) -> of_call r inner n args at
  | S.Guard (_, b) | S.GuardNot (_, b) -> inexact (items r inner b)
  | S.Case (_, arms) -> inexact (List.concat_map (fun (_, b) -> items r inner b) arms)
  | S.ForRange (v, lo, hi, _, b) when at_most_one lo hi -> items r inner (Serial_loops.only_trip v lo b)
  | S.ForRange (v, _, _, per, _) when S.declared_step v per ->
      fail r "a nested loop with a declared step";
      []
  | S.ForRange (v, lo, hi, per, b) -> nested_loop r inner v lo hi per b

and nested_loop r inner v lo hi per b =
  let its = Linear_bounds.with_facts ~ge:(range_facts v lo hi) (fun () -> items r (v :: inner) b) in
  let at i e = fold (subst_idx [ (v, i) ] e) in
  let monotone time e =
    if Monotone.nondecreasing v e then time e
    else (
      fail r "a nested time that decreases in its index";
      e)
  in
  let first = monotone (at lo) in
  let last =
    monotone (fun e -> fold (Add (at (fold (Sub (hi, Lit 1))) e, Mul (Sub (Sub (hi, Lit 1), lo), per))))
  in
  let hull cells =
    inexact
      (List.map
         (fun it ->
           { it with starts = first it.starts; ends = last it.ends; accesses = List.map cells it.accesses })
         its)
  in
  match (fold lo, fold hi) with
  | Lit l, Lit h -> if h <= l then [] else hull (widen v l h)
  | _ ->
      if List.exists (fun it -> List.exists (fun a -> List.mem_assoc v a.inner_coefs) it.accesses) its then (
        fail r "a nested loop of symbolic bounds whose addresses read its index";
        [])
      else hull Fun.id

(* how a report names an access of the loop over `v` *)
let pretty (v : string) (a : access) : string =
  Printf.sprintf "%s%s %s"
    (if a.writes then "write " else "read ")
    a.key
    (match a.patch with
    | Some (m, g) -> Printf.sprintf "block %s of %d + [%d, %d)" g m a.first a.past
    | None ->
        Printf.sprintf "%d*%s%s + [%d, %d)" a.coef v
          (match a.sym_coef with Some e -> " + (" ^ pp e ^ ")*" ^ v | None -> "")
          a.first a.past)
