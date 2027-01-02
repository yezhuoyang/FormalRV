(* Allocation: the state of a lowering, and the block, patch or slot of an operand. *)

open Gexpr
open Qec_ast
module L = Lower_ssa

type callee = {
  summary : Call_summary.t;
  self_rank : string option;
  drops : Drops.t;
  band_of : L.def -> band * int;
  patch_of : L.pdef -> idx * int;
      (** What allocation needs from a lowered callee: its summary, and its own definitions' bands and blocks
          in its frame. *)
}

type loop_info = { v : string; base : idx; last : idx; depth : int }
type call_info = { callee : callee; cr : idx; lab : idx; cenv : (string * idx) list; depth : int }

type tables = {
  leaves : (int, band * int) Hashtbl.t;
  loops : (int, loop_info) Hashtbl.t;
  calls : (int, call_info) Hashtbl.t;
  preps : (int, (idx * idx) list * int) Hashtbl.t;
      (** The bands and blocks a unit's labels received, shared by its sub-contexts. *)
}

type state = {
  code : Code.block;
  layout : Code_layout.t option;
  data_family : string;
  logical_family : string;
  mutable syn_next : idx;
  mutable anc_next : idx;
  mutable lanc_next : idx;
  mutable c_next : idx;
  mutable blk_next : int;
  depth : int;
  tables : tables;
  find : string -> callee option;
}

let cursors (st : state) : Resource_frame.t =
  {
    syndrome = st.syn_next;
    physical = st.anc_next;
    logical = st.lanc_next;
    records = st.c_next;
    source = Lit 0;
  }

let set_cursors (st : state) (r : Resource_frame.t) =
  st.syn_next <- r.syndrome;
  st.anc_next <- r.physical;
  st.lanc_next <- r.logical;
  st.c_next <- r.records

(* Definitions *)

(** The band a definition names, and the loop depth of its tag: R1's operations, in order. *)
let rec band_of (t : tables) (d : L.def) : band * int =
  match d with
  | L.Leaf l -> Hashtbl.find t.leaves l
  | L.Lift (l, final, d) ->
      (* R1 [lift_exports] *)
      let b, _ = band_of t d in
      let info = Hashtbl.find t.loops l in
      let lifted = { lo = fold (Add (info.base, b.lo)); hi = fold (Add (info.base, b.hi)) } in
      ((if final then Record_exports.subst_band [ (info.v, info.last) ] lifted else lifted), info.depth)
  | L.At (sigma, d) | L.Rename (sigma, d) ->
      (* R1 [export_selector], [protect_export_binder] *)
      let b, depth = band_of t d in
      (Record_exports.subst_band sigma b, depth)
  | L.Via (k, d) ->
      (* R1's call arm *)
      let info = Hashtbl.find t.calls k in
      let b, _ = info.callee.band_of d in
      let inst (w : idx) : idx = fold (subst_idx info.cenv w) in
      ({ lo = fold (Add (info.cr, inst b.lo)); hi = fold (Add (info.cr, inst b.hi)) }, info.depth)

let rec patch_of (t : tables) (pd : L.pdef) : idx * int =
  match pd with
  | L.PLeaf (l, i) ->
      let bindings, depth = Hashtbl.find t.preps l in
      (snd (List.nth bindings i), depth)
  | L.PVia (k, pd) ->
      let info = Hashtbl.find t.calls k in
      let p, _ = info.callee.patch_of pd in
      (fold (Add (info.lab, fold (subst_idx info.cenv p))), info.depth)

(** A read's selector. A read that needs a register not kept requests it and refuses, here, where R1's walk
    reaches it. *)
let selector (st : state) : L.read -> csel = function
  | L.Def d ->
      let b, depth = band_of st.tables d in
      SelBits (CRec, b, depth)
  | L.Src (reg, i) -> SelSrc (reg, i)
  | L.Need (reg, message) ->
      if not (List.mem reg !Record_exports.store_wanted) then
        Record_exports.store_wanted := reg :: !Record_exports.store_wanted;
      raise (Lowering_context.Refuse1 message)
  | L.Fail e -> raise e

let operand (st : state) : L.operand -> lfactor = function
  | L.Data (f, sel) -> { f with lsel = Option.map (selector st) sel }
  | L.Port (pd, kind, sel) ->
      let lsel = Option.map (selector st) sel in
      let patch, bound_depth = patch_of st.tables pd in
      { lfam = st.logical_family; patch; logical = Lit 0; lkind = kind; bound_depth; lsel }
  | L.Bad r ->
      ignore (selector st r);
      assert false

let store (dst : Qppm_ast.csite) (store : bool) (slot : idx) (sel : csel) (p : prog) : prog =
  if store then
    match sel with
    | SelSrc (r, i) when r = dst.creg && i = slot -> p
    | _ -> Seq (p, Stmt (StoreSrc (dst.creg, slot, sel)))
  else p

let slot_or_raise : L.slot -> idx = function Ok i -> i | Error e -> raise e

(* The codes of the blocks *)

(** The covering codes this lowering declared (`cover-gates`), by name: the file's `codes:` holds them beside
    the layout's. *)
let covers : (string, Code.block) Hashtbl.t = Hashtbl.create 4

let reset_covers () = Hashtbl.reset covers
let cover_codes () = List.sort compare (Hashtbl.fold (fun _ c acc -> c :: acc) covers [])
