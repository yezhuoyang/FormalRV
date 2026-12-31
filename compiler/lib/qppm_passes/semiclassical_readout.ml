(* `semiclassical-readout` and `recycle-exponent` (.qppm -> .qppm, optional).

   Semiclassical.  The coherent inverse Fourier readout and the Z readout after it,

     for p < n: { for lo(p) <= u < p: CPhase(u, p, E) ; H t(p) }
     for g < n: { M(Z_t(g)) -> c[r(g)] ; rest(g) }

   where CPhase(u, p, E) is `ppmrot(-pi/2^E) Z_u`, `ppmrot(-pi/2^E) Z_p`, `ppmrot(pi/2^E) Z_u Z_p`,
   become, bit by bit (Griffiths-Niu, as Gidney2025, Zhou2025, Jacinto2026 and Beverland2022 write it):

     for p < n: { for lo(p) <= u < p: when c[r(u)]: ppmrot(-pi/2^(E-1)) Z_p ; H t(p) ; M(Z_t(p)) -> c[r(p)] ; rest(p) }

   Sound because a control u < p has had its Hadamard and sees only diagonal gates until its readout,
   so its measurement commutes back to just after that Hadamard, and on outcome 1 the CPhase is
   exp(i pi/2^(E-1) Z_p).  Records and their order are unchanged.  The two gadgets are recognised by
   shape, not by name (GE21 F10, CX26 F07, every program written this way).

   Recycled.  With the above, and with the exponent's wires prepared by a Hadamard call and then read
   only by one multiplication per window (the call's window formal is `w`-linear in the wire address),

     H(e, n) ; for m < M: Mul(.., m, ..) ; <readout>

   becomes

     for m < M - 1: Window(m, w) ; Window(M - 1, n - (M-1)*w),
     Window(m, W) = { H(e, W) ; Mul(.., 0, ..) ; for i < W: <bit m*w+i on wire e+i> }

   for M = ceil(n / w), as these programs declare (`numMults = ceilDiv(nA + ehL, wExp)`).

   Sound because each window's wires are |0> again after its readout (the readout's own frame X, which
   the pass requires) and later windows' controls commute with earlier measurements.  The wires past
   e + w are then untouched: a point that no longer holds them (ctrl = expWire + wExp) drops them from
   the qubit count (GE21 F11, CX26 F08).

   Read copies (`drop-read-copies`).  A readout that also copies its outcome onto wires of its own (CX26's
   record wires) holds one such wire per bit for the whole run.  When nothing else in the program names those
   wires the copy is dead: the guard keeps only its frames on the wire read.  Test: compiler/test/qppm_to_qec/semiclassical_readout_tests.ml. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.semiclassical_readout.cell)
let recycle_enabled () = !(Optional_passes.recycle_exponent.cell)
let drop_copies_enabled () = !(Optional_passes.drop_read_copies.cell)
let key e = norm (fold (of_gexpr e))
let same a b = match (key a, key b) with x, y -> x = y | exception Refused _ -> false
let rec list_of = function App (a, b) -> list_of a @ list_of b | Nop -> [] | x -> [ x ]
let fresh_count = ref 0
let binder_prefix = "scLoop"

let fresh () =
  incr fresh_count;
  Printf.sprintf "%s%d" binder_prefix !fresh_count

let subst env p = map_exprs (Prog.subst_e env) p

let rec freshen = function
  | App (a, b) -> App (freshen a, freshen b)
  | ForRange (v, lo, hi, b) ->
      let w = fresh () in
      ForRange (w, lo, hi, subst [ (v, Var w) ] (freshen b))
  | ForRangeH (v, lo, hi, b) ->
      let w = fresh () in
      ForRangeH (w, lo, hi, subst [ (v, Var w) ] (freshen b))
  | ForRangeDown (v, hi, b) ->
      let w = fresh () in
      ForRangeDown (w, hi, subst [ (v, Var w) ] (freshen b))
  | Ite (g, a, b) -> Ite (g, freshen a, freshen b)
  | Cond (s, b) -> Cond (s, freshen b)
  | CondNot (s, b) -> CondNot (s, freshen b)
  | Embed (e, b) -> Embed (e, freshen b)
  | x -> x

(* A gadget's body at a call: fresh binders, its formals replaced by the actuals. *)
let instantiate (f : qppm_file) name args =
  Option.bind (find_gadget f name) (fun g ->
      if List.length g.gparams <> List.length args then None
      else Some (subst (List.combine g.gparams args) (freshen g.gbody)))

let is_zero e = same e (Lit 0)

(* Every data factor of [p]. *)
let rec factors = function
  | App (a, b) | Ite (_, a, b) -> factors a @ factors b
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      factors b
  | MeasP (axis, _) | FrameP axis | FrameC axis -> axis
  | PpmRot r -> r.paxis
  | _ -> []

let data_factors p = List.filter (fun (f : pfactor) -> f.reg = Q) (factors p)

(* Only preparations, measurements, record guards and frames: what a written-out H is. *)
let rec clifford_only = function
  | App (a, b) -> clifford_only a && clifford_only b
  | Nop | PrepMagic (YPlus, _) | MeasP _ | FrameP _ -> true
  | Cond (_, b) -> clifford_only b
  | _ -> false

let only_wire t items =
  List.for_all
    (fun p -> clifford_only p && List.for_all (fun (f : pfactor) -> same f.qubit t) (data_factors p))
    items

(* One trip of the ladder. *)
type ladder = {
  p : string;
  n : gexpr;
  u : string;
  lo : gexpr;
  ctl : gexpr;
  tgt : gexpr;
  depth : gexpr;
  rot : ast;
  hadamard : ast list;
}

let trip_of p n items =
  match items with
  | ForRange (u, lo, hi, rots) :: hadamard when same hi (Var p) -> (
      match list_of rots with
      | [ PpmRot a; PpmRot b; PpmRot c ]
        when a.pneg && b.pneg && (not c.pneg) && same a.pexp b.pexp && same a.pexp c.pexp -> (
          match (a.paxis, b.paxis, c.paxis) with
          | ( [ { kind = Z; reg = Q; sel = None; qubit = ctl } ],
              [ { kind = Z; reg = Q; sel = None; qubit = tgt } ],
              [
                { kind = Z; reg = Q; sel = None; qubit = ctl' };
                { kind = Z; reg = Q; sel = None; qubit = tgt' };
              ] )
            when same ctl ctl' && same tgt tgt'
                 && same (Prog.subst_e [ (u, Var p) ] ctl) tgt
                 && only_wire tgt hadamard ->
              Some { p; n; u; lo; ctl; tgt; depth = a.pexp; rot = PpmRot b; hadamard }
          | _ -> None)
      | _ -> None)
  | _ -> None

let ladder_of (f : qppm_file) name args =
  Option.bind (instantiate f name args) (fun body ->
      match list_of body with
      | [ ForRange (p, z, n, inner) ] when is_zero z -> (
          match list_of inner with
          | [ Call (read, rargs, MapId) ] ->
              Option.bind (instantiate f read rargs) (fun rbody ->
                  match list_of rbody with
                  | [ ForRange (i, z', w, step) ] when is_zero z' && same w (Lit 1) ->
                      trip_of p n (list_of (subst [ (i, Lit 0) ] step))
                  | _ -> None)
          | items -> trip_of p n items)
      | _ -> None)

(* The readout after the ladder: wire and record of bit g, and the rest of its trip. *)
type readout = { g : string; wire : gexpr; record : gexpr; rest : ast list }

let readout_of (f : qppm_file) name args (l : ladder) =
  Option.bind (instantiate f name args) (fun body ->
      match list_of body with
      | [ ForRange (g, z, n, inner) ] when is_zero z && same n l.n -> (
          match list_of inner with
          | MeasP ([ { kind = Z; reg = Q; sel = None; qubit = wire } ], { creg = C; cidx = record }) :: rest
            when same (Prog.subst_e [ (g, Var l.p) ] wire) l.tgt
                 && same (Prog.subst_e [ (g, Var l.u) ] wire) l.ctl ->
              Some { g; wire; record; rest }
          | _ -> None)
      | _ -> None)

(* Does the readout's own frame X put the wire back to |0> on outcome 1? *)
let resets (r : readout) =
  let frames_x (p : ast) =
    List.exists
      (function
        | FrameP axis ->
            List.exists (fun (x : pfactor) -> x.kind = X && x.reg = Q && same x.qubit r.wire) axis
        | _ -> false)
      (list_of p)
  in
  List.exists
    (function Cond ({ creg = C; cidx }, b) -> same cidx r.record && frames_x b | _ -> false)
    r.rest

(* tSynth[E] and its like, one depth shallower. *)
let shallower depth e =
  match e with Arr (t, i) when same i depth -> Some (Arr (t, Sub (i, Lit 1))) | Lit 0 -> Some e | _ -> None

(* E = top - v, for a depth written with truncated subtractions. *)
let rec descending v = function
  | Sub (top, Var u) when String.equal u v && not (mentions v top) -> Some top
  | Add (a, k) when not (mentions v k) -> Option.map (fun top -> Add (top, k)) (descending v a)
  | Sub (a, k) when not (mentions v k) -> Option.map (fun top -> Sub (top, k)) (descending v a)
  | _ -> None

(* The guarded rotations on the outcomes of the controls: by distance d = p - u when the depth is
   d + 2 (as the programs written bit by bit have it), else by control. *)
let guarded (l : ladder) (r : readout) ~wire =
  let axis = [ { qubit = wire; kind = Z; reg = Q; sel = None } ] in
  let record_of e = Prog.subst_e [ (r.g, e) ] r.record in
  let by_distance (b : _) =
    let d = fresh () in
    let depth = Add (Var d, Lit 1) in
    let at_depth e = match e with Arr (t, _) -> Arr (t, depth) | x -> x in
    ForRange
      ( d,
        Lit 1,
        Add (Sub (Var l.p, l.lo), Lit 1),
        Cond ({ creg = C; cidx = record_of (Sub (Var l.p, Var d)) }, b ~pexp:depth ~at:at_depth) )
  in
  let by_control (b : _) =
    ForRange
      ( l.u,
        l.lo,
        Var l.p,
        Cond
          ( { creg = C; cidx = record_of (Var l.u) },
            b ~pexp:(Sub (l.depth, Lit 1)) ~at:(fun e -> Option.value ~default:e (shallower l.depth e)) ) )
  in
  match l.rot with
  | PpmRot b when List.for_all (fun e -> shallower l.depth e <> None) [ b.pmagic; b.anc_hi; b.c_hi ] -> (
      let rot ~pexp ~at =
        PpmRot { b with pexp; pmagic = at b.pmagic; anc_hi = at b.anc_hi; c_hi = at b.c_hi; paxis = axis }
      in
      match descending l.u l.depth with
      | Some top when same top (Add (Var l.p, Lit 2)) -> Some (by_distance rot)
      | _ -> Some (by_control rot))
  | _ -> None

let uses_locals p =
  let hit = ref false in
  let rec go = function
    | App (a, b) | Ite (_, a, b) ->
        go a;
        go b
    | ForRange (_, _, _, b)
    | ForRangeH (_, _, _, b)
    | ForRangeDown (_, _, b)
    | Cond (_, b)
    | CondNot (_, b)
    | Embed (_, b) ->
        go b
    | PrepMagic _ | PpmRot _ | Call _ -> hit := true
    | MeasP (axis, s) -> if s.creg = M || List.exists (fun (x : pfactor) -> x.reg = Anc) axis then hit := true
    | _ -> ()
  in
  go p;
  !hit

let free_names (p : ast) =
  let names = ref [] in
  let rec go = function
    | Var x -> if not (List.mem x !names) then names := x :: !names
    | Lit _ -> ()
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
        go a;
        go b
    | Arr (_, a) | TableMax (_, a) -> go a
    | IfLt (a, b, c, d) ->
        go a;
        go b;
        go c;
        go d
    | RecBand (a, b, c) ->
        go a;
        go b;
        go c
    | Sum (_, a, b) ->
        go a;
        go b
  in
  ignore
    (map_exprs
       (fun e ->
         go e;
         e)
       p);
  !names

(* A gadget of [body], its formals what the body names beyond the globals and its binders. *)
let closed (f : qppm_file) ~keep name body =
  let bound x =
    List.mem x f.params || List.mem x keep
    || String.length x >= String.length binder_prefix
       && String.sub x 0 (String.length binder_prefix) = binder_prefix
  in
  let formals = keep @ List.sort compare (List.filter (fun x -> not (bound x)) (free_names body)) in
  { gname = name; gparams = formals; gbody = body }

(* The readout's guard with only its frames on the wire read; [None] when it touches no other wire. *)
let without_copies (r : readout) =
  let others =
    List.exists (fun (x : pfactor) -> not (same x.qubit r.wire)) (List.concat_map data_factors r.rest)
  in
  if not others then None
  else
    let frames (b : ast) =
      List.filter
        (function
          | FrameP axis -> List.for_all (fun (x : pfactor) -> x.reg = Q && same x.qubit r.wire) axis
          | _ -> false)
        (list_of b)
    in
    Some
      {
        r with
        rest =
          List.map
            (function
              | Cond (({ creg = C; cidx } as s), b) when same cidx r.record -> Cond (s, seq_all (frames b))
              | x -> x)
            r.rest;
      }

(* The names in the copy's wires beyond the readout's own, all of them named by nothing else. *)
let copy_names (r : readout) =
  List.concat_map
    (fun (x : pfactor) ->
      if same x.qubit r.wire then [] else List.filter (fun n -> n <> r.g) (free_names (FrameP [ x ])))
    (List.concat_map data_factors r.rest)

(* [p] with the data factors on wire [tgt] moved to wire [wire]. *)
let rec on_wire tgt wire p =
  let factor (x : pfactor) = if x.reg = Q && same x.qubit tgt then { x with qubit = wire } else x in
  let go = on_wire tgt wire in
  match p with
  | App (a, b) -> App (go a, go b)
  | Ite (g, a, b) -> Ite (g, go a, go b)
  | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, go b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, go b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, go b)
  | Cond (s, b) -> Cond (s, go b)
  | CondNot (s, b) -> CondNot (s, go b)
  | Embed (e, b) -> Embed (e, go b)
  | MeasP (axis, s) -> MeasP (List.map factor axis, s)
  | FrameP axis -> FrameP (List.map factor axis)
  | FrameC axis -> FrameC (List.map factor axis)
  | PpmRot r -> PpmRot { r with paxis = List.map factor r.paxis }
  | x -> x

(* The gadget of one bit: formals the bit's index and wire first. *)
let bit_gadget (f : qppm_file) name (l : ladder) (r : readout) =
  let index = "scBit" and wire = "scWire" in
  let at_bit = Prog.subst_e [ (l.p, Var index) ] in
  let tgt = at_bit l.tgt in
  let to_wire p = on_wire tgt (Var wire) (subst [ (l.p, Var index) ] p) in
  let rest_at p = subst [ (r.g, Var index) ] p in
  Option.map
    (fun guard ->
      let read =
        to_wire
          (seq_all
             [
               MeasP
                 ( [ { qubit = l.tgt; kind = Z; reg = Q; sel = None } ],
                   { creg = C; cidx = Prog.subst_e [ (r.g, Var l.p) ] r.record } );
             ])
      in
      let rest = on_wire tgt (Var wire) (rest_at (seq_all r.rest)) in
      let steps = (to_wire guard :: List.map to_wire l.hadamard) @ [ read ] in
      if uses_locals rest then
        let store = closed f ~keep:[ index; wire ] (name ^ "Store") rest in
        let call = Call (store.gname, List.map (fun x -> Var x) store.gparams, MapId) in
        [ store; closed f ~keep:[ index; wire ] name (seq_all (steps @ [ call ])) ]
      else [ closed f ~keep:[ index; wire ] name (seq_all (steps @ [ rest ])) ])
    (guarded l r ~wire:l.tgt)

let bit_call (g : gadget) ~bit ~wire =
  Call (g.gname, bit :: wire :: List.map (fun x -> Var x) (List.tl (List.tl g.gparams)), MapId)

(* Recycling. *)

let rec mentions v = function
  | Var x -> String.equal x v
  | Lit _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      mentions v a || mentions v b
  | Arr (_, a) | TableMax (_, a) -> mentions v a
  | IfLt (a, b, c, d) -> mentions v a || mentions v b || mentions v c || mentions v d
  | RecBand (a, b, c) -> mentions v a || mentions v b || mentions v c
  | Sum (_, a, b) -> mentions v a || mentions v b

(* The coefficient of [v] in a linear [e]; [None] when it is not linear in [v]. *)
let rec coefficient v e =
  if not (mentions v e) then Some (Lit 0)
  else
    match e with
    | Var _ -> Some (Lit 1)
    | Add (a, b) ->
        Option.bind (coefficient v a) (fun x -> Option.map (fun y -> Add (x, y)) (coefficient v b))
    | Sub (a, b) when not (mentions v b) -> coefficient v a
    | Mul (a, b) when not (mentions v b) -> Option.map (fun x -> Mul (x, b)) (coefficient v a)
    | Mul (a, b) when not (mentions v a) -> Option.map (fun x -> Mul (a, x)) (coefficient v b)
    | _ -> None

(* What a unit of [formal] moves the data wires of [name] that also name [base] by, in [name]'s own
   formals: [None] when no such wire exists; Some None when it moves one other than linearly. *)
let rec reach (f : qppm_file) seen name formal base : gexpr option option =
  if List.mem name seen then None
  else match find_gadget f name with None -> None | Some g -> walk f (name :: seen) formal base g.gbody

and walk f seen formal base p : gexpr option option =
  let first l = List.find_map (fun x -> x) l in
  let wires axis =
    first
      (List.map
         (fun (x : pfactor) ->
           if x.reg = Q && mentions formal x.qubit && mentions base x.qubit then
             Some (coefficient formal x.qubit)
           else None)
         axis)
  in
  match p with
  | App (a, b) | Ite (_, a, b) -> first [ walk f seen formal base a; walk f seen formal base b ]
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      walk f seen formal base b
  | MeasP (axis, _) | FrameP axis | FrameC axis -> wires axis
  | PpmRot r -> wires r.paxis
  | Call (callee, args, _) -> (
      match find_gadget f callee with
      | Some g when List.length g.gparams = List.length args ->
          let pairs = List.combine g.gparams args in
          first
            (List.concat_map
               (fun (formal', arg) ->
                 if not (mentions formal arg) then []
                 else
                   List.map
                     (fun (base', barg) ->
                       if not (mentions base barg) then None
                       else
                         match reach f seen callee formal' base' with
                         | None -> None
                         | Some None -> Some None
                         | Some (Some width) -> (
                             match coefficient formal arg with
                             | Some c -> Some (Some (Mul (c, Prog.subst_e pairs width)))
                             | None -> Some None))
                     pairs)
               pairs)
      | _ -> None)
  | _ -> None

type multiplications = {
  m : string;
  trips : gexpr;
  mul : string;
  margs : gexpr list;
  window_arg : int;
  width : gexpr;
}

(* `for m < M: Mul(args)`: one argument is [base], and one is m itself, the only one moving a wire of that base. *)
let multiplications_of (f : qppm_file) name args ~base =
  Option.bind (instantiate f name args) (fun body ->
      match list_of body with
      | [ ForRange (m, z, trips, inner) ] when is_zero z -> (
          match list_of inner with
          | [ Call (mul, margs, MapId) ] ->
              Option.bind (find_gadget f mul) (fun g ->
                  if List.length g.gparams <> List.length margs then None
                  else
                    let pairs = List.combine g.gparams margs in
                    Option.bind
                      (List.find_opt (fun (_, a) -> same a base) pairs)
                      (fun (base_formal, _) ->
                        let reaching =
                          List.concat
                            (List.mapi
                               (fun j (formal, arg) ->
                                 if not (mentions m arg) then []
                                 else
                                   match reach f [] mul formal base_formal with
                                   | None -> []
                                   | Some w -> [ (j, arg, w) ])
                               pairs)
                        in
                        match reaching with
                        | [ (window_arg, Var v, Some width) ] when String.equal v m ->
                            Some { m; trips; mul; margs; window_arg; width = Prog.subst_e pairs width }
                        | _ -> None))
          | _ -> None)
      | _ -> None)

(* `H(e, n)`: a Hadamard on each wire e + i, i < n. *)
let hadamards_of (f : qppm_file) name args =
  Option.bind (instantiate f name args) (fun body ->
      match list_of body with
      | [ ForRange (i, z, n, inner) ] when is_zero z -> (
          match data_factors inner with
          | [] -> None
          | x :: _ -> (
              match coefficient i x.qubit with
              | Some c when same c (Lit 1) && only_wire x.qubit (list_of inner) ->
                  Some (Prog.subst_e [ (i, Lit 0) ] x.qubit, n)
              | _ -> None))
      | _ -> None)

type report = {
  mutable readouts : int;
  mutable recycled : int;
  mutable copies : int;
  mutable notes : string list;
}

let unused (f : qppm_file) names =
  let callees_of g = Qppm_call_scope.Names.elements (Qppm_call_scope.callees g.gbody) in
  let names = List.concat_map (fun n -> n :: Option.fold ~none:[] ~some:callees_of (find_gadget f n)) names in
  let rec strip names gadgets =
    let called =
      Qppm_call_scope.callees (seq_all (Option.to_list f.prog_body @ List.map (fun g -> g.gbody) gadgets))
    in
    let dead g = List.mem g.gname names && not (Qppm_call_scope.Names.mem g.gname called) in
    if List.exists dead gadgets then strip names (List.filter (fun g -> not (dead g)) gadgets) else gadgets
  in
  strip names f.gadgets

(* The items of one body, rewritten; the new gadgets it needs, callees first; the gadgets it stopped calling. *)
let rewrite_items (f : qppm_file) ~recycle (rep : report) (items : ast list) =
  let added = ref [] and gone = ref [] in
  let name base = Printf.sprintf "%s%d" base (rep.readouts + 1) in
  let readout_pair a b =
    match (a, b) with
    | Call (ladder, largs, MapId), Call (read, rargs, MapId) ->
        Option.bind (ladder_of f ladder largs) (fun l ->
            Option.map (fun r -> (l, r, [ ladder; read ])) (readout_of f read rargs l))
    | _ -> None
  in
  (* before + H + frames + modexp, the items just ahead of the readout *)
  let recyclable before (l : ladder) (r : readout) =
    if not (recycle && resets r) then None
    else
      match List.rev before with
      | Call (modexp, margs, MapId) :: earlier ->
          let base = Prog.subst_e [ (l.p, Lit 0) ] l.tgt in
          Option.bind (multiplications_of f modexp margs ~base) (fun ms ->
              let rec find acc = function
                | Call (h, hargs, MapId) :: rest -> (
                    match hadamards_of f h hargs with
                    | Some (e, n) when same e base && same n l.n -> Some (h, List.rev rest, acc)
                    | _ -> None)
                | (FrameP axis as x) :: rest
                  when List.for_all (fun (a : pfactor) -> a.reg = Q && not (same a.qubit base)) axis ->
                    find (x :: acc) rest
                | _ -> None
              in
              Option.map (fun (h, ahead, between) -> (ms, h, ahead, between, modexp)) (find [] earlier))
      | _ -> None
  in
  let rec go before = function
    | a :: b :: rest -> (
        match readout_pair a b with
        | None -> go (a :: before) (b :: rest)
        | Some (l, r, names) -> (
            rep.readouts <- rep.readouts + 1;
            let r =
              match without_copies r with
              | Some bare when drop_copies_enabled () ->
                  let elsewhere x =
                    List.exists (fun p -> List.mem x (free_names p)) (List.rev before @ rest)
                  in
                  let globally x =
                    List.exists
                      (fun (g : gadget) ->
                        (not (List.mem g.gname names))
                        && (not (List.mem x g.gparams))
                        && List.mem x (free_names g.gbody))
                      f.gadgets
                  in
                  let names_of = copy_names r in
                  if names_of <> [] && not (List.exists (fun x -> elsewhere x || globally x) names_of) then begin
                    rep.copies <- rep.copies + 1;
                    bare
                  end
                  else r
              | _ -> r
            in
            match bit_gadget f (name "semiclassicalBit") l r with
            | None ->
                rep.notes <- "a rotation's resources are not tables of its depth" :: rep.notes;
                go (a :: before) (b :: rest)
            | Some bit_gadgets -> (
                let bit = List.nth bit_gadgets (List.length bit_gadgets - 1) in
                added := !added @ bit_gadgets;
                gone := names @ !gone;
                let index = fresh () in
                match recyclable (List.rev before) l r with
                | Some (ms, h, ahead, between, modexp) ->
                    rep.recycled <- rep.recycled + 1;
                    gone := modexp :: !gone;
                    let i = fresh () in
                    let window = "scWindow" and width = "scWidth" in
                    let base = Prog.subst_e [ (l.p, Lit 0) ] l.tgt in
                    let margs =
                      List.mapi
                        (fun j x ->
                          if j = ms.window_arg then Lit 0 else Prog.subst_e [ (ms.m, Var window) ] x)
                        ms.margs
                    in
                    let one =
                      closed f ~keep:[ window; width ] (name "recycledWindow")
                        (seq_all
                           [
                             Call (h, [ base; Var width ], MapId);
                             Call (ms.mul, margs, MapId);
                             ForRange
                               ( i,
                                 Lit 0,
                                 Var width,
                                 bit_call bit
                                   ~bit:(Add (Mul (Var window, ms.width), Var i))
                                   ~wire:(Add (base, Var i)) );
                           ])
                    in
                    let rest_formals = List.map (fun x -> Var x) (List.tl (List.tl one.gparams)) in
                    let at m w = Call (one.gname, m :: w :: rest_formals, MapId) in
                    let m = fresh () in
                    (* every window but the last is whole; the last has what remains *)
                    let last = Sub (ms.trips, Lit 1) in
                    let body =
                      seq_all
                        [
                          ForRange (m, Lit 0, last, at (Var m) ms.width);
                          at last (Sub (l.n, Mul (last, ms.width)));
                        ]
                    in
                    let g = closed f ~keep:[] (name "recycledExponent") body in
                    added := !added @ [ one; g ];
                    let call = Call (g.gname, List.map (fun x -> Var x) g.gparams, MapId) in
                    ahead @ between @ [ call ] @ go [] rest
                | None ->
                    if recycle then
                      rep.notes <-
                        "readout kept its wires: no Hadamard call and single-window multiplications right \
                         before it" :: rep.notes;
                    let body =
                      ForRange
                        ( index,
                          Lit 0,
                          l.n,
                          bit_call bit ~bit:(Var index) ~wire:(Prog.subst_e [ (l.p, Var index) ] l.tgt) )
                    in
                    let g = closed f ~keep:[] (name "semiclassicalReadout") body in
                    added := !added @ [ g ];
                    let call = Call (g.gname, List.map (fun x -> Var x) g.gparams, MapId) in
                    List.rev before @ (call :: go [] rest))))
    | l -> List.rev before @ l
  in
  let out = go [] items in
  (out, !added, !gone)

(* The program with each recognised readout rewritten. *)
let apply (f : qppm_file) : qppm_file * report =
  let rep = { readouts = 0; recycled = 0; copies = 0; notes = [] } in
  let recycle = recycle_enabled () in
  let in_gadgets = ref f.gadgets and gone = ref [] in
  let body p =
    let items, added, g = rewrite_items f ~recycle rep (list_of p) in
    in_gadgets := !in_gadgets @ added;
    gone := g @ !gone;
    seq_all items
  in
  let prog_body = Option.map body f.prog_body in
  let f' = { f with gadgets = !in_gadgets; prog_body } in
  ({ f' with gadgets = unused f' !gone }, rep)
