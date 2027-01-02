open Qppm_ast
open Gexpr

(* Free scalar names include undeclared ambient reads: they still have semantics
   in the source interpreter. Sequential sibling loops may reuse a binder. *)
let rec expr bound = function
  | Var name -> if List.mem name bound then [] else [ name ]
  | Lit _ -> []
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> expr bound a @ expr bound b
  | Arr (_, i) | TableMax (_, i) -> expr bound i
  | IfLt (a, b, x, y) -> List.concat_map (expr bound) [ a; b; x; y ]
  | RecBand (a, b, c) -> List.concat_map (expr bound) [ a; b; c ]
  | Sum (v, hi, b) -> expr bound hi @ expr (v :: bound) b

(** The index of a factor's wire, and that of the record that selects it. *)
let of_factor (f : pfactor) = f.qubit :: Option.to_list (Option.map (fun (s : csite) -> s.cidx) f.sel)

(** The expressions of a statement itself, not those of the bodies inside it. *)
let expressions = function
  | Nop | App _ | ForRange _ | ForRangeH _ | ForRangeDown _ -> []
  | Ite (p, _, _) -> ( match p with PIsZero e | PNonzero e -> [ e ] | PTestBit (a, b) -> [ a; b ])
  | Cond (s, _) -> [ s.cidx ]
  | CondNot (s, _) -> [ s.cidx ]
  | Embed (e, _) -> [ e ]
  | Call (_, args, mp) -> ( args @ match mp with MapId -> [] | MapShift e -> [ e ])
  | MeasP (fs, s) -> s.cidx :: List.concat_map of_factor fs
  | ParityC (_, n, _, _, dst) -> [ n; dst.cidx ]
  | Meas (q, c) -> [ q; c ]
  | PrepMagic (_, e) -> [ e ]
  | PpmRot r -> [ r.pexp; r.pmagic; r.anc_lo; r.anc_hi; r.c_lo; r.c_hi ] @ List.concat_map of_factor r.paxis
  | FrameP fs | FrameC fs -> List.concat_map of_factor fs
  | Gate (GateX e) -> [ e ]
  | Gate (GateCX (a, b)) -> [ a; b ]
  | Gate (GateCCX (a, b, c)) -> [ a; b; c ]
  | Rot r -> r.rexp :: List.concat_map of_factor r.raxis

let rec free bound p =
  let local = List.concat_map (expr bound) (expressions p) in
  local
  @
  match p with
  | App (a, b) | Ite (_, a, b) -> free bound a @ free bound b
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> expr bound lo @ expr bound hi @ free (v :: bound) b
  | ForRangeDown (v, hi, b) -> expr bound hi @ free (v :: bound) b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> free bound b
  | ParityC (v, _, src, p, _) -> (
      let inner = v :: bound in
      expr inner src.cidx
      @ match p with PIsZero e | PNonzero e -> expr inner e | PTestBit (a, b) -> expr inner a @ expr inner b)
  | _ -> []

let rec body scope = function
  | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) | ForRangeDown (v, _, b) ->
      if List.mem v scope then Some v else body (v :: scope) b
  | App (a, b) | Ite (_, a, b) -> (
      match body scope a with Some _ as failure -> failure | None -> body scope b)
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> body scope b
  | ParityC (v, _, _, _, _) -> if List.mem v scope then Some v else None
  | _ -> None

let check f =
  let unit params p = body (List.sort_uniq String.compare (params @ free [] p)) p in
  let ambient =
    f.params @ List.concat_map (expr []) (Option.to_list f.prog_qubits @ Option.to_list f.prog_bits)
  in
  match List.find_map (fun g -> unit (g.gparams @ ambient) g.gbody) f.gadgets with
  | Some _ as failure -> failure
  | None -> Option.bind f.prog_body (unit ambient)
