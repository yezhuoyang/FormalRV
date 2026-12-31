(* `carry-fold` (.qppm -> .qppm, optional): the carry CNOTs of a measured Gidney adder are not run.

   The adder (`gidneyAddMeasured`, `gidneyAddNoCarry`) is, on bits a_i, b_i and carries c_i,

     forward, for each i:  Tof(a_i, b_i; c_i); CX(c_(i-1) -> c_i); CX(c_i -> a_(i+1)); CX(c_i -> b_(i+1))
     cascade, for each i:  CX(a_i -> b_i)
     reverse, i downward:  CX(c_i -> b_(i+1)); CX(c_i -> a_(i+1)); CX(c_(i-1) -> c_i); read c_i; CZ fix-up on a_i, b_i

   Write V_i = CX(c_i -> a_(i+1)) CX(c_i -> b_(i+1)).  V_i is not run.  It stays pending:

   - across cell i+1, whose products and frames take their image under V_i (Z_a -> Z_c Z_a, so the CCZ
     consumption measures Z_a Z_c Z_anc and Z_b Z_c Z_anc, as Gidney 2025 prices it);
   - across the cascade, where V_i then CX(a -> b) equals CX(a -> b) then CX(c_i -> a_(i+1));
   - into the reverse half, where what is left cancels the reverse's CX(c_i -> a_(i+1)), and the fix-up of
     the bit between takes its image too.

   So a forward cell runs one CNOT and not three, a reverse cell two and not three.  G25 F15.

   The rewrite is on copies (`<gadget>__cf`); a gadget another caller still uses (`gidneyCompare`) keeps its
   source form.  The copies' specs are their sources' (`Code_layout.pre_clone_origin`): a `requires` still
   holds, and a cell's own postcondition is no longer the source's (the copy is correct only inside the
   adder, which is why nothing else calls it).  Whatever does not have exactly this shape is left alone, and
   the checks below say why.  Test: compiler/test/qppm_to_qec/carry_fold_tests.ml, on a state vector. *)
open Qppm_ast
open Cnot_conj
open Gexpr

let enabled () = !(Optional_passes.carry_fold.cell)
let rec list_of = function App (a, b) -> list_of a @ list_of b | Nop -> [] | x -> [ x ]

(* One quarter rotation or one frame of a CNOT block *)

type rot = { p : pfactor list; anc : gexpr; r : csite; r' : csite }
type token = R of rot | F of pfactor list | O of ast

let same_factors a b =
  List.length a = List.length b
  && List.for_all2
       (fun f g -> f.kind = g.kind && f.reg = g.reg && f.sel = None && g.sel = None && same f.qubit g.qubit)
       a b

let same_record a b = a.creg = b.creg && same a.cidx b.cidx

let rec tokens : ast list -> token list = function
  | (PrepMagic (YPlus, a) as i0)
    :: (MeasP (fs, r) as i1)
    :: (MeasP ([ xa ], r') as i2)
    :: (Cond (s, FrameP f1) as i3)
    :: (Cond (s', FrameP f2) as i4)
    :: rest -> (
      match List.rev fs with
      | za :: rev_p
        when za.reg = Anc && za.kind = Z && same za.qubit a && xa.reg = Anc && xa.kind = X && same xa.qubit a
             && List.for_all (fun f -> f.reg = Q) rev_p
             && same_factors (List.rev rev_p) f1
             && same_factors (List.rev rev_p) f2
             && same_record s r && same_record s' r' ->
          R { p = List.rev rev_p; anc = a; r; r' } :: tokens rest
      | _ -> O i0 :: O i1 :: O i2 :: O i3 :: O i4 :: tokens rest)
  | FrameP fs :: rest -> F fs :: tokens rest
  | x :: rest -> O x :: tokens rest
  | [] -> []

let items_of_rot { p; anc; r; r' } =
  let a k = { qubit = anc; kind = k; reg = Anc; sel = None } in
  [
    PrepMagic (YPlus, anc);
    MeasP (p @ [ a Z ], r);
    MeasP ([ a X ], r');
    Cond (r, FrameP p);
    Cond (r', FrameP p);
  ]

let items_of = function R x -> items_of_rot x | F fs -> [ FrameP fs ] | O x -> [ x ]

(* A CNOT block: CX(c -> t) for t in T, as quarter rotations of Z_c X_t, Z_c, X_t and frames *)

(* Does this token belong to the block of control [c], and which target does it name? *)
let in_block (c : gexpr) (t : token) : [ `Target of gexpr | `Control | `No ] =
  let z f = f.kind = Z && same_wire f.qubit c and x f = f.kind = X && not (same_wire f.qubit c) in
  match t with
  | R { p = [ f; g ]; _ } when z f && x g -> `Target g.qubit
  | (R { p = [ f ]; _ } | F [ f ]) when z f -> `Control
  | (R { p = [ g ]; _ } | F [ g ]) when x g -> `Target g.qubit
  | _ -> `No

let control_of (t : token) : gexpr option =
  match t with
  | R { p = [ f; g ]; _ } when f.kind = Z && g.kind = X -> Some f.qubit
  | (R { p = [ f ]; _ } | F [ f ]) when f.kind = Z -> Some f.qubit
  | _ -> None

(* The block's targets, when its rotations multiply to the CNOTs: Q(P)^4 is the identity up to phase and the
   rotations of one block commute, so the exponents of Q add: Z_c X_t once, X_t and Z_c minus once per CNOT.
   A frame is Q^2. *)
let block_targets (c : gexpr) (block : token list) : gexpr list =
  let targets =
    List.fold_left
      (fun acc t ->
        match t with
        | R { p = [ _; g ]; _ } -> if List.exists (same g.qubit) acc then acc else acc @ [ g.qubit ]
        | _ -> acc)
      [] block
  in
  let exponent pred =
    List.fold_left
      (fun n t -> match t with R { p; _ } when pred p -> n + 1 | F p when pred p -> n + 2 | _ -> n)
      0 block
    mod 4
  in
  let is_z = function [ f ] -> f.kind = Z && same f.qubit c | _ -> false in
  let is_x t = function [ f ] -> f.kind = X && same f.qubit t | _ -> false in
  let is_zx t = function [ f; g ] -> g.kind = X && same g.qubit t && same f.qubit c | _ -> false in
  List.iter
    (fun t ->
      if exponent (is_zx t) <> 1 then skip "a block's Z_c X_t rotation is not one quarter";
      if exponent (is_x t) <> 3 then skip "a block's X_t rotation is not minus one quarter")
    targets;
  if (exponent is_z + List.length targets) mod 4 <> 0 then
    skip "a block's Z_c rotation is not minus one quarter per CNOT";
  targets

let rec take_block c = function
  | t :: rest when in_block c t <> `No ->
      let b, r = take_block c rest in
      (t :: b, r)
  | rest -> ([], rest)

(* The longest run at the head of [toks] that multiplies to CNOTs of [c]: a Hadamard on c can follow the
   block, and its first rotation reads like one of the block's. *)
let valid_block c (toks : token list) : token list * token list =
  let run, rest = take_block c toks in
  let valid b = match block_targets c b with exception Skip _ -> false | targets -> targets <> [] in
  let rec shrink keep drop =
    if keep = [] then skip "no CNOT block"
    else if valid keep then (keep, drop @ rest)
    else
      let n = List.length keep in
      shrink (List.filteri (fun k _ -> k < n - 1) keep) (List.nth keep (n - 1) :: drop)
  in
  shrink run []

(* The CNOT block at the head of a body: (control, targets, its tokens, the rest). *)
let head_block (toks : token list) =
  match toks with
  | t :: _ -> (
      match control_of t with
      | None -> skip "the body opens with no CNOT block"
      | Some c ->
          let b, rest = valid_block c toks in
          (c, block_targets c b, b, rest))
  | [] -> skip "an empty body"

(* The CNOT block at the end of a body: (the tokens before it, control, targets). *)
let tail_block (toks : token list) =
  match List.rev toks with
  | [] -> skip "an empty body"
  | last :: _ as rev ->
      let c =
        match last with
        | F [ _ ] | R { p = [ _ ]; _ } -> (
            match
              List.find_map
                (function R { p = [ f; g ]; _ } when f.kind = Z && g.kind = X -> Some f.qubit | _ -> None)
                rev
            with
            | Some c -> c
            | None -> skip "the body ends with no CNOT block")
        | R { p = [ f; _ ]; _ } -> f.qubit
        | _ -> skip "the body ends with no CNOT block"
      in
      let b, before = valid_block c rev in
      let b = List.rev b in
      (List.rev before, c, block_targets c b)

(* The block of control [c] with the CNOT onto [drop] taken out, written as `Fused_two_qubit.match_fused` reads it.
   The rotations left over give their ancillas and records to the Z_c rotation it needs. *)
let without (c : gexpr) (block : token list) (drop : gexpr) : token list =
  let targets = block_targets c block in
  if not (List.exists (same drop) targets) then skip "the reverse block has no CNOT onto the pending target";
  match List.filter (fun t -> not (same t drop)) targets with
  | [ t ] -> (
      let rots = List.filter_map (function R x -> Some x | _ -> None) block in
      let find pred = List.find_opt (fun x -> pred x.p) rots in
      let zx = find (function [ _; g ] -> same g.qubit t | _ -> false)
      and x = find (function [ g ] -> g.kind = X && same g.qubit t | _ -> false)
      and spare = find (function [ _; g ] -> same g.qubit drop | _ -> false) in
      match (zx, x, spare) with
      | Some zx, Some x, Some spare ->
          let zc = { qubit = c; kind = Z; reg = Q; sel = None } in
          [ R zx; R { spare with p = [ zc ] }; F [ zc ]; R x; F x.p ]
      | _ -> skip "the reverse block's rotations are not one per target")
  | _ -> skip "a reverse block of other than two CNOTs"

(* The adder's shape *)

let call_of = function Call (g, args, MapId) -> Some (g, args) | _ -> None
let subst v e x = Gexpr.subst_env [ (v, e) ] x
let suffix = "__cf"

type family = {
  adder : string;
  forward : string option (* a `gidneyForward` the adder calls *);
  prop : string;
  first : string;
  interior : string;
  last : string option (* `gidneyLast`, with the carry-out *);
  rev : string option (* `gidneyMeasReverse`; inline in the no-carry adder *);
  last_rev : string option;
  interior_rev : string option;
  first_rev : string option;
  cascade : string option;
}
(* none in `gidneyCompare`, whose reverse undoes V_i outright *)

let gadget_of (f : qppm_file) name =
  match List.find_opt (fun g -> g.gname = name) f.gadgets with
  | Some g -> g
  | None -> skip "no gadget %s" name

(* `for i < _: if i != 0 then interior(i) else first()` *)
let prop_shape (g : gadget) =
  match list_of g.gbody with
  | [ ForRange (i, _, _, Ite (PNonzero (Var v), a, b)) ] when v = i -> (
      match (call_of a, call_of b) with
      | Some (interior, [ Var w ]), Some (first, []) when w = i -> Some (first, interior)
      | _ -> None)
  | _ -> None

let family_of (f : qppm_file) (g : gadget) : family option =
  let try_get name = List.find_opt (fun h -> h.gname = name) f.gadgets in
  let forward_of fwd =
    Option.bind (try_get fwd) (fun fg ->
        match List.filter_map call_of (list_of fg.gbody) with
        | [ (prop, _); (last, _) ] ->
            Option.map
              (fun (first, interior) -> (prop, last, first, interior))
              (Option.bind (try_get prop) prop_shape)
        | _ -> None)
  in
  match list_of g.gbody with
  (* gidneyAddMeasured: forward(n); cascade(n); reverse(n, cb) *)
  | [ a; b; c ]
    when match (call_of a, call_of b, call_of c) with
         | Some (_, [ _ ]), Some (_, [ _ ]), Some (_, [ _; _ ]) -> true
         | _ -> false -> (
      let fwd, _ = Option.get (call_of a)
      and cascade, _ = Option.get (call_of b)
      and rev, _ = Option.get (call_of c) in
      match (forward_of fwd, try_get rev) with
      | Some (prop, last, first, interior), Some rg -> (
          match list_of rg.gbody with
          | [ lr; ForRange (_, _, _, ir); fr ] -> (
              match (call_of lr, call_of ir, call_of fr) with
              | Some (last_rev, _), Some (interior_rev, _), Some (first_rev, _) ->
                  Some
                    {
                      adder = g.gname;
                      forward = Some fwd;
                      prop;
                      first;
                      interior;
                      last = Some last;
                      rev = Some rev;
                      last_rev = Some last_rev;
                      interior_rev = Some interior_rev;
                      first_rev = Some first_rev;
                      cascade = Some cascade;
                    }
              | _ -> None)
          | _ -> None)
      | _ -> None)
  (* gidneyAddNoCarry: prop(n-1); cascade(n); for k: if _ then interior_rev else first_rev *)
  | [ a; b; ForRange (_, _, _, Ite (_, ir, fr)) ] -> (
      match (call_of a, call_of b, call_of ir, call_of fr) with
      | Some (prop, _), Some (cascade, _), Some (interior_rev, _), Some (first_rev, _) -> (
          match Option.bind (try_get prop) prop_shape with
          | Some (first, interior) ->
              Some
                {
                  adder = g.gname;
                  forward = None;
                  prop;
                  first;
                  interior;
                  last = None;
                  rev = None;
                  last_rev = None;
                  interior_rev = Some interior_rev;
                  first_rev = Some first_rev;
                  cascade = Some cascade;
                }
          | None -> None)
      | _ -> None)
  (* gidneyCompare: forward(n); a read of the top carry; for k < n: the reverse, written out *)
  | a :: rest
    when match (call_of a, List.rev rest) with Some (_, [ _ ]), ForRange _ :: _ -> true | _ -> false -> (
      let fwd, _ = Option.get (call_of a) in
      match forward_of fwd with
      | Some (prop, last, first, interior) ->
          Some
            {
              adder = g.gname;
              forward = Some fwd;
              prop;
              first;
              interior;
              last = Some last;
              rev = None;
              last_rev = None;
              interior_rev = None;
              first_rev = None;
              cascade = None;
            }
      | None -> None)
  | _ -> None

(* The copies *)

let param (g : gadget) =
  match g.gparams with i :: _ -> i | [] -> skip "gadget %s has no index formal" g.gname

let family_names (fam : family) =
  List.filter_map
    (fun x -> x)
    [
      Some fam.prop;
      Some fam.first;
      Some fam.interior;
      fam.last;
      fam.forward;
      fam.rev;
      fam.last_rev;
      fam.interior_rev;
      fam.first_rev;
    ]

let copy (g : gadget) body = { g with gname = g.gname ^ suffix; gbody = body }
let rebuilt toks = seq_all (List.concat_map items_of toks)
let below formal = Gexpr.Sub (Gexpr.Var formal, Gexpr.Lit 1)
let two_below formal = Gexpr.Sub (Gexpr.Var formal, Gexpr.Lit 2)

(* Does [p] leave these wires alone?  Refuses if it does not, or cannot tell. *)
let far_from (pending : cnot list) (p : ast) =
  let touches fs =
    List.iter
      (fun f ->
        if f.reg = Q then
          List.iter
            (fun { ctrl; targ } ->
              if same_wire f.qubit ctrl || same_wire f.qubit targ then
                skip "an item touches a CNOT it should not reach")
            pending)
      fs
  in
  let rec walk = function
    | App (a, b) ->
        walk a;
        walk b
    | ForRange (_, _, _, q) | ForRangeH (_, _, _, q) | ForRangeDown (_, _, q) | Cond (_, q) | CondNot (_, q)
      ->
        walk q
    | Ite (_, a, b) ->
        walk a;
        walk b
    | MeasP (fs, _) | FrameP fs | FrameC fs -> touches fs
    | Meas (q, _) -> touches [ { qubit = q; kind = Z; reg = Q; sel = None } ]
    | _ -> ()
  in
  walk p

let renamed names (p : ast) =
  let rec go = function
    | App (a, b) -> App (go a, go b)
    | ForRange (v, a, b, q) -> ForRange (v, a, b, go q)
    | Ite (g, a, b) -> Ite (g, go a, go b)
    | Call (g, args, m) when List.mem g names -> Call (g ^ suffix, args, m)
    | x -> x
  in
  go p

(* V of the forward cell, in the cell's index formal. *)
type carry = { formal : string; c : gexpr; a : gexpr; b : gexpr }

let v_at { formal; c; a; b } e =
  let s = Gexpr.subst_env [ (formal, e) ] in
  [ { ctrl = s c; targ = s a }; { ctrl = s c; targ = s b } ]

let forward_copies (f : qppm_file) (fam : family) : carry * gadget list =
  let g_first = gadget_of f fam.first and g_interior = gadget_of f fam.interior in
  let i = param g_interior in
  let prefix, c, targets = tail_block (tokens (list_of g_interior.gbody)) in
  let a, b = match targets with [ a; b ] -> (a, b) | _ -> skip "a forward cell's tail is not two CNOTs" in
  let v = { formal = i; c; a; b } in
  (* V rises with the index, so what a cell's own index does not reach, no lower V reaches either. *)
  (match diff c (subst i (below i) c) with
  | Some d when d > 0 -> ()
  | _ -> skip "the forward cell's carry does not rise with its index");
  (* The first cell's tail is V_0. *)
  let first_prefix, c0, t0 = tail_block (tokens (list_of g_first.gbody)) in
  let zero = Gexpr.Lit 0 in
  (match t0 with
  | [ _; _ ]
    when same c0 (subst i zero c)
         && List.exists (same (subst i zero a)) t0
         && List.exists (same (subst i zero b)) t0 ->
      ()
  | _ -> skip "the first cell's tail is not V_0");
  far_from (v_at v (two_below i)) (rebuilt prefix);
  let last_copy =
    match fam.last with
    | None -> []
    | Some name ->
        let g = gadget_of f name in
        let j = param g in
        [ copy g (Ite (PNonzero (Var j), item (v_at v (below j)) g.gbody, g.gbody)) ]
  in
  let wrappers =
    List.filter_map
      (Option.map (fun n ->
           let g = gadget_of f n in
           copy g (renamed (family_names fam) g.gbody)))
      [ Some fam.prop; fam.forward ]
  in
  ( v,
    [ copy g_first (rebuilt first_prefix); copy g_interior (item (v_at v (below i)) (rebuilt prefix)) ]
    @ last_copy @ wrappers )

(* The adder with a cascade: after it what is pending at i is CX(c_i -> a_(i+1)), which the reverse cancels. *)
let reverse_copies (f : qppm_file) (fam : family) (v : carry) : gadget list =
  let i = v.formal in
  let g_irev = gadget_of f (Option.get fam.interior_rev)
  and g_frev = gadget_of f (Option.get fam.first_rev)
  and g_cascade = gadget_of f (Option.get fam.cascade) in
  (* The cascade: for i, CX(a_i -> b_i), a_i and b_i being V_(i-1)'s targets. *)
  (match list_of g_cascade.gbody with
  | [ ForRange (k, _, _, body) ] -> (
      let cc, ct, _, rest = head_block (tokens (list_of body)) in
      let on = subst k (Gexpr.Var i) in
      if rest <> [] then skip "the cascade's trip is not one CNOT block";
      match ct with
      | [ t ] when same (on cc) (subst i (below i) v.a) && same (on t) (subst i (below i) v.b) -> ()
      | _ -> skip "the cascade is not CX(a_i -> b_i) on V's targets")
  | _ -> skip "the cascade is not one loop");
  let reverse_tokens (g : gadget) (at : gexpr) =
    let rc, _, block, rest = head_block (tokens (list_of g.gbody)) in
    if not (same rc (subst i at v.c)) then skip "%s opens with another control" g.gname;
    without rc block (subst i at v.a) @ rest
  in
  let pending e =
    let s = subst i e in
    [ { ctrl = s v.c; targ = s v.a } ]
  in
  let j_irev = param g_irev in
  let irev_toks = reverse_tokens g_irev (Gexpr.Var j_irev) in
  far_from (pending (two_below j_irev)) (rebuilt irev_toks);
  let last_rev_copy =
    match fam.last_rev with
    | None -> []
    | Some name ->
        let g = gadget_of f name in
        let j = param g in
        [ copy g (Ite (PNonzero (Var j), item (pending (below j)) g.gbody, g.gbody)) ]
  in
  let wrappers =
    List.filter_map
      (Option.map (fun n ->
           let g = gadget_of f n in
           copy g (renamed (family_names fam) g.gbody)))
      [ fam.rev ]
  in
  [
    copy g_irev (item (pending (below j_irev)) (rebuilt irev_toks));
    copy g_frev (rebuilt (reverse_tokens g_frev (Gexpr.Lit 0)));
  ]
  @ last_rev_copy @ wrappers

(* A comparison: no cascade, so each trip of its reverse undoes V_i at once, and that block goes altogether.
   The rest of the trip takes its image under the V below it. *)
let compare_body (g : gadget) (v : carry) (fam : family) : ast =
  let n = match g.gparams with n :: _ -> n | [] -> skip "a comparison with no width" in
  let rec split_last = function
    | [] -> skip "a comparison with no reverse"
    | [ x ] -> ([], x)
    | x :: r ->
        let a, b = split_last r in
        (x :: a, b)
  in
  let items = list_of g.gbody in
  let head, loop = split_last (List.tl items) in
  (* The top carry's read reaches nothing of what is pending. *)
  far_from (v_at v (two_below n)) (seq_all head);
  match loop with
  | ForRange (k, lo, hi, trip) -> (
      let e = Gexpr.Sub (Gexpr.Var n, Gexpr.Add (Gexpr.Var k, Gexpr.Lit 1)) in
      match list_of trip with
      | Ite (PNonzero (Var w), block, Nop) :: rest when w = k -> (
          match head_block (tokens (list_of block)) with
          | rc, targets, _, [] ->
              let at = v_at v e in
              let ok =
                same rc (List.hd at).ctrl
                && List.length targets = 2
                && List.for_all (fun { targ; _ } -> List.exists (same targ) targets) at
              in
              if not ok then skip "a comparison's trip does not open with V_i";
              let rest = seq_all rest in
              let e' = Gexpr.Sub (e, Gexpr.Lit 1) in
              let image = item (v_at v e') rest in
              (* The bottom trip apart: there is no V below it, and a loop's range is what proves the
                   wires of the others apart. *)
              let top = Gexpr.Sub (hi, Gexpr.Lit 1) in
              renamed (family_names fam)
                (seq_all
                   ((List.hd items :: head) @ [ ForRange (k, lo, top, image); ForRange (k, top, hi, rest) ]))
          | _ -> skip "a comparison's first block is more than V_i")
      | _ -> skip "a comparison's trip does not open with its guarded block")
  | _ -> skip "a comparison does not end in its reverse loop"

type report = { adders : string list; skipped : (string * string) list }

(* The program with every recognised adder folded, the copies appended after their sources. *)
let apply (f : qppm_file) : qppm_file * report =
  let added = ref [] and adders = ref [] and skipped = ref [] in
  let add copies =
    List.iter
      (fun (c : gadget) ->
        if not (List.exists (fun (d : gadget) -> d.gname = c.gname) !added) then begin
          added := !added @ [ c ];
          let source = String.sub c.gname 0 (String.length c.gname - String.length suffix) in
          let origin = Code_layout.origin_of source in
          Code_layout.pre_clone_origin := (c.gname, origin) :: !Code_layout.pre_clone_origin;
          Code_layout.clone_origin := (c.gname, origin) :: !Code_layout.clone_origin
        end)
      copies
  in
  let gadgets =
    List.map
      (fun (g : gadget) ->
        match family_of f g with
        | None -> g
        | Some fam -> (
            try
              let v, forward = forward_copies f fam in
              let g' =
                match fam.cascade with
                | Some _ ->
                    let reverse = reverse_copies f fam v in
                    add (forward @ reverse);
                    { g with gbody = renamed (family_names fam) g.gbody }
                | None ->
                    let body = compare_body g v fam in
                    add forward;
                    { g with gbody = body }
              in
              adders := g.gname :: !adders;
              g'
            with Skip why ->
              skipped := (g.gname, why) :: !skipped;
              g))
      f.gadgets
  in
  ({ f with gadgets = gadgets @ !added }, { adders = List.rev !adders; skipped = List.rev !skipped })
