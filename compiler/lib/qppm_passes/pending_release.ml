(* `pending-release` (.qppm -> .qppm, optional): a power-product tree released by X readouts keeps its phase
   corrections as a pending table, and the next phaseup on the same address applies them (G25 F17, and the
   in-place corrections of F16).

     powerProductRelease(k, addr, pp, cb)       -- per wire S': X read -> c[slot S']; when c: CZ, frame X
     ...                                        -- nothing here has an X factor on addr
     powerProduct(wL, addr, pp) ; powerProduct(wH, addr + wL, pp + 2^wL)
     grid over (mL, mH)                         -- wL + wH = k
       becomes
     powerProductRelease__pending(k, addr, pp, cb)   -- per wire S': X read -> c[slot S']; when c: frame X
     ...
     powerProduct ... ; grid, with each guard also reading c[slot (mL + mH * 2^wL)]

   The correction a wire S' = S + 2^t asks for is CZ(q[S], addr[t]), where q[S] holds the product P_S(addr): the
   phase (-1)^(c * P_S'(addr)).  It is diagonal on the address, so it commutes with whatever has no X factor on
   the address, and cell (mL, mH) of the grid is the same phase P_mL(low) * P_mH(high).  The grid's own CZ then
   carries it (Phase_grid.widen).  A base wire S' = 2^t has no correction, so its slot is never read.

   A gadget whose last act is the release (a lookup) exports the same table: a copy of it ends in the pending
   release.  The release may sit in a guard's body (a lookup run only when a record holds) with the grid after the
   guard: when the guard does not hold, the tree's records were never written and read 0, so the grid adds no phase.  This reads the release's name, since what makes this sound is that gadget's product tree, and the
   gadget's shape is checked against that tree before anything is rewritten.

   The X-factor check is an interval check at --point (the VM's inputs format).  It may read only the formals
   every caller passes through under their own name.  An unproved index is no rewrite.
   Test: compiler/test/qppm_to_qec/phase_tables.ml. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.pending_release.cell)
let release_name = "powerProductRelease"
let product_name = "powerProduct"
let pending_name n = n ^ "__pending"

(* The release gadget's shape. *)

type shape = { k : string; addr : string; pp : string; level : string; sub : string; slot : gexpr }
(* the record of wire sub + 2^(k - (level + 1)), in the formals, level and sub *)

let same = Phase_grid.same_expr

(* addr[k - (level + 1)], as the gadget writes it: the sum first, since truncated subtraction does not associate. *)
let address_bit addr k level = Sub (Add (Var addr, Var k), Add (Var level, Lit 1))

(* The tree's loop of wires, and that same gadget with the corrections gone. *)
let shape_of (g : gadget) : (shape * ast) option =
  match (g.gparams, Phase_grid.list_of g.gbody) with
  | [ k; addr; pp; _ ], ForRange (level, Lit 0, top, ForRange (sub, Lit 1, sub_hi, wire)) :: tail
    when same top (Var k) ->
      let t = Sub (Var k, Add (Var level, Lit 1)) in
      let w = Add (Add (Var sub, Var pp), Pow (Lit 2, t)) in
      let bit_t = address_bit addr k level in
      let rec strip acc slot = function
        | [] -> Option.map (fun s -> (List.rev acc, s)) slot
        | (MeasP ([ { reg = Q; kind = Z; qubit; _ } ], site) as read) :: Cond (guard, body) :: rest
          when same qubit w && guard.creg = site.creg && same guard.cidx site.cidx -> (
            match List.rev (Phase_grid.list_of body) with
            | (FrameP [ { reg = Q; kind = X; qubit = reset; _ } ] as frame) :: front when same reset w -> (
                let cz = List.rev front in
                match Fused_two_qubit.match_fused cz with
                | Some (Fused_two_qubit.FusedCZ, a, b)
                  when (same a.qubit (Add (Var sub, Var pp)) && same b.qubit bit_t)
                       || (same b.qubit (Add (Var sub, Var pp)) && same a.qubit bit_t) ->
                    strip (Cond (guard, frame) :: read :: acc) (Some site.cidx) rest
                | _ -> None)
            | _ -> None)
        | x :: rest -> strip (x :: acc) slot rest
      in
      if not (same sub_hi (Pow (Lit 2, t))) then None
      else
        Option.map
          (fun (kept, slot) ->
            ( { k; addr; pp; level; sub; slot },
              seq_all (ForRange (level, Lit 0, top, ForRange (sub, Lit 1, sub_hi, seq_all kept)) :: tail) ))
          (strip [] None (Phase_grid.list_of wire))
  | _ -> None

(* The X-factor check. *)

type range = int * int option

let add_hi a b = match (a, b) with Some x, Some y -> Some (x + y) | _ -> None

let mul_hi a b =
  match (a, b) with Some x, Some y -> Some (x * y) | Some 0, _ | _, Some 0 -> Some 0 | _ -> None

let rec pow2 b e = if e <= 0 then 1 else if e > 40 then max_int / 4 else b * pow2 b (e - 1)

let rec range (env : (string * range) list) : gexpr -> range = function
  | Lit n -> (n, Some n)
  | Var v -> Option.value (List.assoc_opt v env) ~default:(0, None)
  | Add (a, b) ->
      let la, ha = range env a and lb, hb = range env b in
      (la + lb, add_hi ha hb)
  | Mul (a, b) ->
      let la, ha = range env a and lb, hb = range env b in
      (la * lb, mul_hi ha hb)
  | Sub (a, b) -> (
      let la, ha = range env a and lb, hb = range env b in
      ( (match hb with Some h -> max 0 (la - h) | None -> 0),
        match ha with Some h -> Some (max 0 (h - lb)) | None -> None ))
  | Pow (a, b) -> (
      match (range env a, range env b) with
      | (la, Some ha), (lb, Some hb) -> (pow2 la lb, Some (pow2 ha hb))
      | (la, _), (lb, _) -> (pow2 la lb, None))
  | Div (a, b) -> (
      match (range env a, range env b) with
      | (la, ha), (lb, Some hb) when lb > 0 -> (la / max hb 1, Option.map (fun h -> h / lb) ha)
      | _ -> (0, None))
  | Mod (a, b) -> (
      match (range env a, range env b) with
      | (_, ha), (_, Some hb) -> (0, Some (match ha with Some h -> min h hb | None -> hb))
      | (_, ha), _ -> (0, ha))
  | IfLt (_, _, c, d) -> (
      let lc, hc = range env c and ld, hd = range env d in
      (min lc ld, match (hc, hd) with Some x, Some y -> Some (max x y) | _ -> None))
  | Arr _ | TableMax _ | RecBand _ | Sum _ -> (0, None)

exception Not_proved

let check_factor env (lo, hi) shift (f : pfactor) =
  if f.reg = Q && f.kind <> Z then begin
    let la, ha = range env (Add (shift, f.qubit)) in
    let below = match ha with Some h -> h < lo | None -> false in
    if not (below || la >= hi) then raise Not_proved
  end

let rec no_x_on (file : qppm_file) depth env addr shift (p : ast) =
  let go = no_x_on file depth in
  match p with
  | Nop | ParityC _ | Meas _ | PrepMagic _ -> ()
  | App (a, b) ->
      go env addr shift a;
      go env addr shift b
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
      let la, _ = range env lo and _, hh = range env hi in
      let env' = (v, (la, Option.map (fun h -> max la (h - 1)) hh)) :: env in
      go env' addr shift b
  | ForRangeDown (v, hi, b) ->
      let _, hh = range env hi in
      go ((v, (0, Option.map (fun h -> max 0 (h - 1)) hh)) :: env) addr shift b
  | Ite (_, a, b) ->
      go env addr shift a;
      go env addr shift b
  | Cond (_, b) | CondNot (_, b) -> go env addr shift b
  | MeasP (fs, _) | FrameP fs | FrameC fs -> List.iter (check_factor env addr shift) fs
  | Embed (e, b) -> go env addr (Add (shift, e)) b
  | Call (name, args, map) -> (
      if depth <= 0 then raise Not_proved;
      match find_gadget file name with
      | None -> raise Not_proved
      | Some g ->
          let shift = match map with MapId -> shift | MapShift e -> Add (shift, e) in
          let inner_env = List.map2 (fun f a -> (f, range env a)) g.gparams args in
          (* the shift is read here, in this frame's names *)
          let shifted = range env shift in
          no_x_on file (depth - 1) (("rv_shift", shifted) :: inner_env) addr (Var "rv_shift") g.gbody)
  | Gate _ | Rot _ | PpmRot _ -> raise Not_proved

(* The formals of [name] every call passes under their own name, down from the program's parameters. *)
let passed_through (file : qppm_file) (point : (string * int) list) =
  let calls = Hashtbl.create 64 in
  let rec walk from = function
    | App (a, b) | Ite (_, a, b) ->
        walk from a;
        walk from b
    | ForRange (_, _, _, b)
    | ForRangeH (_, _, _, b)
    | ForRangeDown (_, _, b)
    | Cond (_, b)
    | CondNot (_, b)
    | Embed (_, b) ->
        walk from b
    | Call (name, args, _) -> Hashtbl.add calls name (from, args)
    | _ -> ()
  in
  List.iter (fun (g : gadget) -> walk (Some g) g.gbody) file.gadgets;
  Option.iter (walk None) file.prog_body;
  let rec through depth (g : gadget) f =
    depth > 0 && List.mem f g.gparams
    && begin
         let i = Option.get (List.find_index (String.equal f) g.gparams) in
         List.for_all
           (fun (from, args) ->
             match List.nth args i with
             | Var v when String.equal v f -> (
                 match from with
                 | None -> true
                 | Some (caller : gadget) ->
                     if List.mem f caller.gparams then through (depth - 1) caller f else true)
             (* a parameter --specialize fixed: the caller passes its value *)
             | Lit n -> List.assoc_opt f point = Some n
             | _ -> false)
           (Hashtbl.find_all calls g.gname)
       end
  in
  fun (g : gadget) f -> through 16 g f

(* The formals of [g] every call passes one known value, read in the caller's frame down from the program's
   parameters.  This reaches a formal the lowering's hygiene renamed because it shadowed a program parameter
   (`addrBase` -> `qecParamN`, when the bases stay parameters at --point): its callers pass the parameter, under
   another name.  A loop binder or a formal of the caller hides the parameter of its name there. *)
let formal_values (file : qppm_file) (point : (string * int) list) =
  let calls = Hashtbl.create 64 in
  let rec walk from bound = function
    | App (a, b) | Ite (_, a, b) ->
        walk from bound a;
        walk from bound b
    | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) | ForRangeDown (v, _, b) -> walk from (v :: bound) b
    | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> walk from bound b
    | Call (name, args, _) -> Hashtbl.add calls name (from, bound, args)
    | _ -> ()
  in
  List.iter (fun (g : gadget) -> walk (Some g) [] g.gbody) file.gadgets;
  Option.iter (walk None []) file.prog_body;
  let memo : (string, (string * int) list) Hashtbl.t = Hashtbl.create 64 in
  let rec frame (from : gadget option) : (string * int) list =
    match from with
    | None -> point
    | Some g -> List.filter (fun (n, _) -> not (List.mem n g.gparams)) point @ values g
  and values (g : gadget) =
    match Hashtbl.find_opt memo g.gname with
    | Some v -> v
    | None ->
        (* a recursive call reads no value of its own formals *)
        Hashtbl.replace memo g.gname [];
        let v =
          List.concat
            (List.mapi
               (fun i f ->
                 let sites = Hashtbl.find_all calls g.gname in
                 let read (from, bound, args) =
                   let env =
                     List.filter_map
                       (fun (n, v) -> if List.mem n bound then None else Some (n, (v, Some v)))
                       (frame from)
                   in
                   match range env (List.nth args i) with lo, Some hi when lo = hi -> Some lo | _ -> None
                 in
                 match List.map read sites with
                 | Some v :: rest when List.for_all (( = ) (Some v)) rest -> [ (f, v) ]
                 | _ -> [])
               g.gparams)
        in
        Hashtbl.replace memo g.gname v;
        v
  in
  values

(* The values at --point a gadget's frame reads: the program's parameters but those a formal of its own name hides,
   and the formals passed through under their own name or passed one known value (`passed_through`,
   `formal_values`). *)
let frame_values (file : qppm_file) (point : (string * int) list) : gadget -> (string * int) list =
  let passes = passed_through file point in
  let known = formal_values file point in
  fun (g : gadget) ->
    let through =
      List.filter_map
        (fun (name, value) ->
          if List.mem name g.gparams && not (passes g name) then None else Some (name, value))
        point
    in
    through @ List.filter (fun (f, _) -> not (List.mem_assoc f through)) (known g)

(* The rewrite. *)

type exported = {
  callee : string;
  args : gexpr list;
  kk : gexpr;
  aa : gexpr;
  ppp : gexpr;
  slot_of : gexpr -> gexpr;
}

let subst_all = Stream_accesses.subst_g

(* w1 + w2 = k, as the gadgets write their halves (w, w of 2*w; k/2, k - k/2 of k) *)
let halves w1 w2 k =
  same (Add (w1, w2)) k || (same w1 w2 && same (Mul (Lit 2, w1)) k) || same w2 (Sub (k, w1))

(* The release this call ends in, with the record of wire S' as the caller reads it. *)
let rec release_of (file : qppm_file) shape_ (depth : int) (name : string) (args : gexpr list)
    (map : map_expr) =
  if depth <= 0 || map <> MapId then None
  else
    match find_gadget file name with
    | None -> None
    | Some g when String.equal name release_name ->
        Option.map
          (fun (s : shape) ->
            let env = List.combine g.gparams args in
            let k = List.assoc s.k env in
            let slot_of level_and_sub = subst_all env level_and_sub in
            (k, List.assoc s.addr env, List.assoc s.pp env, slot_of s.slot))
          shape_
    | Some g -> (
        match List.rev (Phase_grid.list_of g.gbody) with
        | Call (inner, inner_args, inner_map) :: _ ->
            let env = List.combine g.gparams args in
            Option.map
              (fun (k, a, p, s) -> (subst_all env k, subst_all env a, subst_all env p, subst_all env s))
              (release_of file shape_ (depth - 1) inner inner_args inner_map)
        | _ -> None)

(* The gadget [name] ending in the pending release instead of the release, under its pending name. *)
let rec pending_copy (file : qppm_file) added name =
  let copy = pending_name name in
  if not (List.mem copy !added) then begin
    added := copy :: !added;
    if not (String.equal name release_name) then
      Option.iter
        (fun (g : gadget) ->
          match List.rev (Phase_grid.list_of g.gbody) with
          | Call (inner, a, m) :: front ->
              pending_copy file added inner;
              let body = seq_all (List.rev (Call (pending_name inner, a, m) :: front)) in
              extra := { g with gname = copy; gbody = body } :: !extra
          | _ -> ())
        (find_gadget file name)
  end

and extra : gadget list ref = ref []

let count = ref 0

(* The records a family of a tree's wires leaves in a grid's guards: for the value [s] of a cell, level by level, the
   slot of wire s when [also] holds and s is no base wire.  [slot] reads `shape.level` and `shape.sub`. *)
let tree_family (shape : shape) ~slot ~k ~s ~also =
  let lvl = "rv_pending" in
  let t = Sub (k, Add (Var lvl, Lit 1)) in
  let low = Pow (Lit 2, t) and high = Pow (Lit 2, Add (t, Lit 1)) in
  let wire = IfLt (s, Add (low, Lit 1), Lit 1, Sub (s, low)) in
  let cidx = subst_all [ (shape.level, Var lvl); (shape.sub, wire) ] slot in
  let mask = PNonzero (IfLt (s, Add (low, Lit 1), Lit 0, IfLt (s, high, also, Lit 0))) in
  (lvl, k, { creg = C; cidx }, mask)

(* What a call leaves pending: the tree's parameters, the call that leaves its corrections, and the record families
   for a grid whose low half has w1 wires. *)
type export = {
  tree_k : gexpr;
  tree_addr : gexpr;
  tree_pp : gexpr;
  instead : gexpr -> ast;
  families : w1:gexpr -> row:gexpr -> col:gexpr -> (string * gexpr * csite * gpred) list;
}

(* Every block's first release of a tree, with the next phaseup on its address. *)
let rewrite_windows ~(point : (string * int) list) (file : qppm_file)
    ~(exporter : (string * int) list -> string -> gexpr list -> map_expr -> export option) =
  let frame_env = frame_values file point in
  let check (g : gadget) between (addr : gexpr) (k : gexpr) =
    let env = List.map (fun (n, v) -> (n, (v, Some v))) (frame_env g) in
    try
      match (range env addr, range env k) with
      | (a, Some _), (_, Some kv) when a >= 0 ->
          List.iter (no_x_on file 16 env (a, a + kv) (Lit 0)) between;
          true
      | _ -> false
    with Not_proved -> false
  in
  let grid_after items =
    match items with
    | Call (p1, [ w1; a1; b1 ], MapId) :: Call (p2, [ w2; a2; b2 ], MapId) :: g :: tail
      when String.equal p1 product_name && String.equal p2 product_name
           && same a2 (Add (a1, w1))
           && same b2 (Add (b1, Pow (Lit 2, w1))) -> (
        match Phase_grid.of_ast g with
        | Some grid
          when same grid.a.qubit (Add (Var grid.row, b1)) && same grid.b.qubit (Add (Var grid.col, b2)) ->
            Some (w1, w2, a1, b1, grid, tail)
        | _ -> None)
    | _ -> None
  in
  (* A guarded release: the guard's body holds the call that ends in the release, and the grid comes after the
     guard.  When the guard does not hold the tree was never released and its records were never written, so they
     read 0 and the grid adds no phase; the grids after a guarded lookup already read records written only under
     the guard. *)
  let guarded g guard body rest =
    let inner = Phase_grid.list_of body in
    let rec split front = function
      | [] -> None
      | (Call (name, args, map) as call) :: suffix -> (
          match exporter (frame_env g) name args map with
          | Some e -> Some (List.rev front, call, e, suffix)
          | None -> split (call :: front) suffix)
      | x :: suffix -> split (x :: front) suffix
    in
    match split [] inner with
    | None -> None
    | Some (front, _, e, suffix) -> (
        let rec find between = function
          | [] -> None
          | x :: more as here -> (
              match grid_after here with
              | Some (w1, w2, a1, b1, grid, tail)
                when same a1 e.tree_addr && same b1 e.tree_pp && halves w1 w2 e.tree_k ->
                  Some (List.rev between, x, List.hd more, w1, grid, tail)
              | _ -> find (x :: between) more)
        in
        match find [] rest with
        | Some (between, p1, p2, w1, grid, tail) when check g (suffix @ between) e.tree_addr e.tree_k ->
            Option.map
              (fun wide ->
                let body' = seq_all (front @ (e.instead w1 :: suffix)) in
                (guard body', between, p1, p2, wide, tail))
              (List.fold_left
                 (fun acc (binder, cnt, source, mask) ->
                   Option.bind acc (fun gr -> Phase_grid.widen gr ~binder ~count:cnt ~source ~mask))
                 (Some grid)
                 (e.families ~w1 ~row:(Var grid.row) ~col:(Var grid.col)))
        | _ -> None)
  in
  let rewrite_block (g : gadget) items =
    let rec go before = function
      | [] -> List.rev before
      | ((Cond (site, body) | CondNot (site, body)) as cnd) :: rest -> (
          let rebuild b = match cnd with CondNot _ -> CondNot (site, b) | _ -> Cond (site, b) in
          match guarded g rebuild body rest with
          | Some (cnd', between, p1, p2, wide, tail) ->
              incr count;
              go (List.rev_append ((cnd' :: between) @ [ p1; p2; Phase_grid.to_ast wide ]) before) tail
          | None -> go (cnd :: before) rest)
      | (Call (name, args, map) as call) :: rest -> (
          match exporter (frame_env g) name args map with
          | None -> go (call :: before) rest
          | Some e -> (
              let rec find between = function
                | [] -> None
                | x :: more as here -> (
                    match grid_after here with
                    | Some (w1, w2, a1, b1, grid, tail)
                      when same a1 e.tree_addr && same b1 e.tree_pp && halves w1 w2 e.tree_k ->
                        Some (List.rev between, x, List.hd more, w1, grid, tail)
                    | _ -> find (x :: between) more)
              in
              match find [] rest with
              | Some (between, p1, p2, w1, grid, tail) when check g between e.tree_addr e.tree_k -> (
                  let widened =
                    List.fold_left
                      (fun acc (binder, cnt, source, mask) ->
                        Option.bind acc (fun gr -> Phase_grid.widen gr ~binder ~count:cnt ~source ~mask))
                      (Some grid)
                      (e.families ~w1 ~row:(Var grid.row) ~col:(Var grid.col))
                  in
                  match widened with
                  | None -> go (call :: before) rest
                  | Some wide ->
                      incr count;
                      go
                        (List.rev_append
                           ((e.instead w1 :: between) @ [ p1; p2; Phase_grid.to_ast wide ])
                           before)
                        tail)
              | _ -> go (call :: before) rest))
      | x :: rest -> go (x :: before) rest
    in
    (* a rewrite skips past the grid it widens: a second release before that grid (a guarded lookup) is found by
       the next sweep, against the widened grid *)
    let rec sweep n items =
      let before = !count in
      let items' = go [] items in
      if !count > before && n > 0 then sweep (n - 1) items' else items'
    in
    sweep 8 items
  in
  List.map
    (fun (g : gadget) -> { g with gbody = seq_all (rewrite_block g (Phase_grid.list_of g.gbody)) })
    file.gadgets

let apply ~(point : (string * int) list) (file : qppm_file) : qppm_file * int =
  count := 0;
  extra := [];
  let added = ref [] in
  match Option.bind (find_gadget file release_name) shape_of with
  | None -> (file, 0)
  | Some (shape, stripped) ->
      let release = Option.get (find_gadget file release_name) in
      let exporter _ name args map =
        Option.map
          (fun (k, addr, pp, slot) ->
            {
              tree_k = k;
              tree_addr = addr;
              tree_pp = pp;
              instead =
                (fun _ ->
                  pending_copy file added name;
                  Call (pending_name name, args, map));
              families =
                (fun ~w1 ~row ~col ->
                  [ tree_family shape ~slot ~k ~s:(Add (row, Mul (col, Pow (Lit 2, w1)))) ~also:(Lit 1) ]);
            })
          (release_of file (Some shape) 8 name args map)
      in
      let gadgets = rewrite_windows ~point file ~exporter in
      let release_copy =
        if List.mem (pending_name release_name) !added && find_gadget file (pending_name release_name) = None
        then [ { release with gname = pending_name release_name; gbody = stripped } ]
        else []
      in
      ({ file with gadgets = gadgets @ !extra @ release_copy }, !count)
