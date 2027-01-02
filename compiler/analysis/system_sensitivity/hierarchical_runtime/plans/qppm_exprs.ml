(* The index expressions of a .qppm body, by what they decide for its units. *)
open Formalrv_compile
open Qppm_ast

(* The programs directly inside a statement. *)
let subprograms = function
  | App (a, b) | Ite (_, a, b) -> [ a; b ]
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      [ b ]
  | Nop | Call _ | MeasP _ | ParityC _ | Meas _ | PrepMagic _ | PpmRot _ | FrameP _ | FrameC _ | Gate _
  | Rot _ ->
      []

(* [own] of each statement, a statement before the ones inside it. *)
let rec gather own p = own p @ List.concat_map (gather own) (subprograms p)
let of_predicate = function Gexpr.PIsZero e | PNonzero e -> [ e ] | PTestBit (a, b) -> [ a; b ]
let of_placement = function MapShift e -> [ e ] | MapId -> []

let exprs =
  let factor (f : pfactor) = f.qubit :: (match f.sel with Some s -> [ s.cidx ] | None -> []) in
  gather (function
    | Nop | App _ -> []
    | ForRange (_, lo, hi, _) | ForRangeH (_, lo, hi, _) -> [ lo; hi ]
    | ForRangeDown (_, e, _) | Embed (e, _) | PrepMagic (_, e) -> [ e ]
    | Ite (c, _, _) -> of_predicate c
    | Cond (s, _) | CondNot (s, _) -> [ s.cidx ]
    | Call (_, args, m) -> args @ of_placement m
    | MeasP (fs, s) -> List.concat_map factor fs @ [ s.cidx ]
    | ParityC (_, n, src, mask, dst) -> [ n; src.cidx; dst.cidx ] @ of_predicate mask
    | Meas (q, d) -> [ q; d ]
    | PpmRot r -> List.concat_map factor r.paxis @ [ r.pmagic; r.anc_lo; r.anc_hi; r.c_lo; r.c_hi ]
    | FrameP fs | FrameC fs -> List.concat_map factor fs
    | Gate _ | Rot _ -> invalid_arg "qppm plan: unlowered circuit primitive in an installed PPM program")

let binders =
  gather (function
    | ForRange (v, _, _, _) | ForRangeH (v, _, _, _) | ForRangeDown (v, _, _) | ParityC (v, _, _, _, _) ->
        [ v ]
    | _ -> [])

let of_site register (s : csite) = if s.creg = register then [ s.cidx ] else []
let of_selector register (f : pfactor) = match f.sel with Some s -> of_site register s | None -> []

(* The expressions that decide a body's events and wires: everything except
   source-record sites. *)
let data_exprs =
  let site = of_site M and factor (f : pfactor) = f.qubit :: of_selector M f in
  gather (function
    | Nop | App _ | Gate _ | Rot _ -> []
    | ForRange (_, lo, hi, _) | ForRangeH (_, lo, hi, _) -> [ lo; hi ]
    | ForRangeDown (_, e, _) | Embed (e, _) | PrepMagic (_, e) | Meas (e, _) -> [ e ]
    | Ite (c, _, _) -> of_predicate c
    | Cond (s, _) | CondNot (s, _) -> site s
    | Call (_, _, m) -> of_placement m
    | MeasP (fs, s) -> List.concat_map factor fs @ site s
    | ParityC (_, n, src, mask, dst) -> (n :: of_predicate mask) @ site src @ site dst
    | PpmRot r -> List.concat_map factor r.paxis @ [ r.pmagic; r.anc_lo; r.anc_hi ]
    | FrameP fs | FrameC fs -> List.concat_map factor fs)

(* The indices of the source records a body names. *)
let cell_exprs =
  let site = of_site C and factors = List.concat_map (of_selector C) in
  gather (function
    | Cond (s, _) | CondNot (s, _) -> site s
    | MeasP (fs, s) -> factors fs @ site s
    | ParityC (_, _, src, _, dst) -> site src @ site dst
    | Meas (_, d) -> [ d ]
    | PpmRot r -> factors r.paxis
    | FrameP fs | FrameC fs -> factors fs
    | _ -> [])

(* The data-qubit operands of a body: the expressions a translation of its
   unit moves (an `anc` site stays where it is). *)
let qubit_exprs =
  let factors = List.concat_map (fun (f : pfactor) -> if f.reg = Q then [ f.qubit ] else []) in
  gather (function
    | MeasP (fs, _) | FrameP fs | FrameC fs -> factors fs
    | PpmRot r -> factors r.paxis
    | Meas (q, _) -> [ q ]
    | _ -> [])

(* [one_record]: the body's source records are one record, so they place nothing. *)
let roles ~one_record ~unknown_tables p : Formal_roles.roles =
  let cells = if one_record then [] else cell_exprs p in
  {
    deciding = List.concat_map (Unit_keys.key_vars unknown_tables) (data_exprs p);
    cells = List.concat_map Sysc_ir.expr_vars cells;
    stiff = List.concat_map Unit_keys.rigid_vars cells;
  }

let body ~one_record ~unknown_tables p : Unit_variables.body =
  { exprs = exprs p; binders = binders p; roles = roles ~one_record ~unknown_tables p }

let rec calls ?(scope = []) p : Formal_roles.call list =
  match p with
  | Call (raw, arguments, _) -> [ { callee = Prog.callee_of raw; arguments; scope } ]
  | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) | ForRangeDown (v, _, b) -> calls ~scope:(v :: scope) b
  | _ -> List.concat_map (calls ~scope) (subprograms p)

let rec has_loop = function
  | ForRange _ | ForRangeH _ | ForRangeDown _ -> true
  | p -> List.exists has_loop (subprograms p)

let rec has_embed = function Embed _ -> true | p -> List.exists has_embed (subprograms p)

let statements p =
  let rec go before = function App (a, b) -> go (go before a) b | Nop -> before | p -> p :: before in
  List.rev (go [] p)
