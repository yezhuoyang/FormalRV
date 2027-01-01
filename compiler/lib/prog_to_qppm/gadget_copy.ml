(* gadget_copy.ml — P2b: quantum controls, and placements that are not a shift.

   `.qppm` has no control over a block, and it places a call by a shift only.  Both are compiled in one way: the call
   goes to a copy of the gadget that is written in the wires of its caller.

     !at0!g(…, __m0, …, __off)     `g` placed by `__m0 - i`, say, or by a table with the entries `__m0`, …;
                                   `__off` is a shift in front of the placement
     !ctl!g(…, __cw, __anc)        `g` controlled on the wire `__cw`, with clean scratch wires from `__anc` on

   The copy takes the numbers of the placement as formals, so one copy serves every call whose placement has the same
   form, and a gadget that calls itself is copied once.

   A controlled gate needs a scratch wire when it would have three controls.  The program gets as many wires above its
   declared register as its deepest control needs; they start in |0⟩ and every use returns them to |0⟩.  A gadget that
   needs some without being controlled takes `__anc` as well, and keeps its name.

     X t           CX(w, t)
     CX(a, t)      CCX(w, a, t)
     CCX(a, b, t)  CCX(w, a, s); CCX(s, b, t); CCX(w, a, s)            one scratch wire s
     H t           two rotations around a controlled phase
     Rz(q, k)      stays: `.qppm` has the controlled phase
     ctrl v: body  CCX(w, v, s); ctrl s: body; CCX(w, v, s)            one scratch wire s, and those of the body *)

open Gexpr
open Prog

let index = Var idx_var

(* 1. Placements *)

(** Where a copy puts wire `x` of its gadget: at `form(offset + x)`. *)
type form =
  | Shift  (** at `offset + x` itself *)
  | Formula of gexpr * int
      (** `#i` is the wire; the parts that only the caller knows are the formals `__m0`, `__m1`, …, so many *)
  | Table of int  (** entry `x` of a table with so many entries, which are the formals *)

type place = { form : form; given : gexpr list; offset : gexpr }

let identity = { form = Shift; given = []; offset = Lit 0 }
let formal k = Printf.sprintf "__m%d" k
let add a b = match (a, b) with Lit 0, x | x, Lit 0 -> x | a, b -> Add (a, b)

(** The placement `#i ↦ e` as a shift, if it is one. *)
let rec shift_of (e : gexpr) : gexpr option =
  match e with
  | Var v when v = idx_var -> Some (Lit 0)
  | Add (a, b) when not (mentions_e idx_var b) -> Option.map (fun o -> add o b) (shift_of a)
  | Add (a, b) when not (mentions_e idx_var a) -> Option.map (fun o -> add a o) (shift_of b)
  | _ -> None

(** Is the placement written as `.qppm` has it: `#i`, or `#i` and an offset? *)
let is_shift : mapx -> bool = function
  | (MGen (Add (o, Var v)) | MGen (Add (Var v, o))) when v = idx_var -> not (mentions_e v o)
  | m -> m = map_id

let shift : gexpr -> mapx = function Lit 0 -> map_id | o -> MGen (Add (o, index))

(** `e` with a formal in place of each part that does not depend on the wire, and those parts. *)
let abstract (e : gexpr) : gexpr * gexpr list =
  let given = ref [] in
  let rec go bound e =
    let two make a b =
      let a = go bound a in
      make a (go bound b)
    in
    if closed_under (idx_var :: bound) e then e
    else if not (List.exists (fun v -> mentions_e v e) (idx_var :: bound)) then begin
      let same = List.find_index (fun x -> x = e) (List.rev !given) in
      let k =
        match same with
        | Some k -> k
        | None ->
            given := e :: !given;
            List.length !given - 1
      in
      Var (formal k)
    end
    else
      match e with
      | Var _ | Lit _ -> e
      | Add (a, b) -> two (fun a b -> Add (a, b)) a b
      | Sub (a, b) -> two (fun a b -> Sub (a, b)) a b
      | Mul (a, b) -> two (fun a b -> Mul (a, b)) a b
      | Div (a, b) -> two (fun a b -> Div (a, b)) a b
      | Mod (a, b) -> two (fun a b -> Mod (a, b)) a b
      | Pow (a, b) -> two (fun a b -> Pow (a, b)) a b
      | Arr (name, i) -> Arr (name, go bound i)
      | TableMax (name, i) -> TableMax (name, go bound i)
      | IfLt (x, y, a, b) ->
          let x = go bound x in
          let y = go bound y in
          let a = go bound a in
          IfLt (x, y, a, go bound b)
      | Sum (v, n, b) ->
          let n = go bound n in
          Sum (v, n, go (v :: bound) b)
      | RecBand _ -> err "a placement reads a record band: %s" (pretty e)
  in
  let e = go [] e in
  (e, List.rev !given)

let of_map : mapx -> place = function
  | MTable entries -> { form = Table (List.length entries); given = entries; offset = Lit 0 }
  | MGen e -> (
      match shift_of e with
      | Some offset -> { identity with offset }
      | None ->
          let e, given = abstract e in
          { form = Formula (e, List.length given); given; offset = Lit 0 })

(** Entry `i` of a table. A wire that has no entry is outside the gadget (`Prog_check`), so it stands in a
    branch that does not run; the last entry is continued for it, so that no gate there has two equal wires.
*)
let entry (entries : gexpr list) (i : gexpr) : gexpr =
  let rec choose k = function
    | [] -> err "a placement table is empty"
    | [ last ] -> add last (fold_e (Sub (i, Lit k)))
    | e :: rest -> IfLt (i, Lit (k + 1), e, choose (k + 1) rest)
  in
  match fold_e i with Lit k when k < List.length entries -> List.nth entries k | _ -> choose 0 entries

(** The wire of the caller at which wire `x` stands. *)
let wire (p : place) (x : gexpr) : gexpr =
  let x = add p.offset x in
  match p.form with
  | Shift -> x
  | Table _ -> entry p.given x
  | Formula (e, _) -> subst_e ((idx_var, x) :: List.mapi (fun k e -> (formal k, e)) p.given) e

(** The placement `inner` seen through `outer`. *)
let within (outer : place) (inner : place) : place =
  match (outer, inner) with
  | { form = Shift; offset = Lit 0; _ }, _ -> inner
  | _, { form = Shift; offset; _ } -> { outer with offset = add outer.offset offset }
  | _, { form = Table _; given; _ } -> { inner with given = List.map (wire outer) given }
  | _, { form = Formula _; _ } -> of_map (MGen (wire outer (wire inner index)))

(* 2. Scratch wires *)

(** How many scratch wires a circuit needs, with a control around it or without, given how many the gadgets
    need. *)
let rec scratch (gadget : string -> bool -> int) (controlled : bool) (c : circ) : int =
  let go = scratch gadget in
  match c with
  | CCCX _ -> if controlled then 1 else 0
  | CCtrl (_, CX_ _) -> 0
  | CCtrl (_, CRz _) -> if controlled then 1 else 0
  | CCtrl (_, b) -> (if controlled then 1 else 0) + go true b
  | CCall (name, _, _) -> gadget (callee_of name) controlled
  | CSeq (a, b) | CIte (_, a, b) -> max (go controlled a) (go controlled b)
  | CCif (_, b)
  | CCifPar (_, _, _, _, b)
  | CEmbed (_, b)
  | CForRange (_, _, _, b)
  | CForRangeH (_, _, _, b)
  | CForRangeDown (_, _, b) ->
      go controlled b
  | CSkip | CX_ _ | CCXg _ | CH _ | CRz _ | CMeasure _ -> 0

(** More nested controls than a program has: a gadget that calls itself under a control has no bound. *)
let most_scratch = 64

let scratch_of_gadgets (gadgets : gadget_decl list) : string -> bool -> int =
  let known = Hashtbl.create 32 in
  let need name controlled = Option.value ~default:0 (Hashtbl.find_opt known (name, controlled)) in
  let rec settle () =
    let changed = ref false in
    List.iter
      (fun (g : gadget_decl) ->
        List.iter
          (fun controlled ->
            let n = scratch need controlled g.dbody in
            if n > most_scratch then
              err "in `%s`: it calls itself under a control, so its scratch wires have no bound" g.dname;
            if n > need g.dname controlled then begin
              Hashtbl.replace known (g.dname, controlled) n;
              changed := true
            end)
          [ false; true ])
      gadgets;
    if !changed then settle ()
  in
  settle ();
  need

(* 3. Copies *)

type copy = { gadget : string; form : form; shifted : bool; controlled : bool }

(** More forms of placement than one gadget is called with: one that calls itself at a placement that is not a
    shift is placed by a new formula each time. *)
let most_forms = 64

type context = {
  place : place;
  control : gexpr option;
  free : gexpr;  (** the first scratch wire that no enclosing block uses *)
  scope : string list;  (** the names that a wire or a slot may read here; no loop hides one of them *)
}

let control_wire = "__cw"
let scratch_wire = "__anc"
let offset_formal = "__off"

(** [ctrl w: H(q)]. *)
let controlled_h = Ctrl_elim.ctrl_h

(** With [keep_placements], a call that is placed by a formula or a table, without a control, stays as it is
    written: `Map_inline` writes the gadget into its caller instead. *)
let apply ?(keep_placements = false) (f : prog_file) : prog_file =
  let gadget name =
    match List.find_opt (fun (g : gadget_decl) -> g.dname = name) f.fgadgets with
    | Some g -> g
    | None -> err "`%s` is called, and no gadget has this name" name
  in
  let need = scratch_of_gadgets f.fgadgets in
  let names : (copy, string) Hashtbl.t = Hashtbl.create 32 in
  let placements : (string, (form * bool) list) Hashtbl.t = Hashtbl.create 32 in
  let waiting = Queue.create () in
  let placement_number (copy : copy) =
    let known = Option.value ~default:[] (Hashtbl.find_opt placements copy.gadget) in
    let key = (copy.form, copy.shifted) in
    match List.find_index (fun x -> x = key) known with
    | Some k -> k
    | None ->
        if List.length known >= most_forms then
          err "in `%s`: it calls itself at a placement that is not a shift, so its placements have no bound"
            copy.gadget;
        Hashtbl.replace placements copy.gadget (known @ [ key ]);
        List.length known
  in
  let name_of (copy : copy) =
    match Hashtbl.find_opt names copy with
    | Some name -> name
    | None ->
        let at =
          if copy.form = Shift && not copy.shifted then ""
          else Printf.sprintf "!at%d!" (placement_number copy)
        in
        let name = (if copy.controlled then Ctrl_elim.ctl_prefix else "") ^ at ^ copy.gadget in
        Hashtbl.replace names copy name;
        (* the gadget itself, with its scratch wires, is not a copy *)
        if name <> copy.gadget then Queue.add (copy, name) waiting;
        name
  in
  (* the parameters that a circuit reads, itself or in a gadget that it calls: a loop variable of the same
     name is another variable there *)
  let read_parameters c =
    let seen = Hashtbl.create 8 in
    let rec reads v c =
      Circ_subst.reads v c
      || List.exists
           (fun (name, _) ->
             let g = gadget (callee_of name) in
             (not (List.mem v g.dparams || Hashtbl.mem seen (v, g.dname)))
             &&
             (Hashtbl.replace seen (v, g.dname) ();
              reads v g.dbody))
           (Prog_check.call_arg_sites c)
    in
    List.filter (fun v -> reads v c) f.fparams
  in
  let names_are_apart (g : gadget_decl) =
    List.iter
      (fun (name, _) ->
        match List.find_opt (fun v -> List.mem v g.dparams) (read_parameters (CCall (name, [], map_id))) with
        | Some v ->
            err
              "`%s` has a formal `%s` and calls `%s`, which reads the parameter `%s`: give the formal \
               another name"
              g.dname v (callee_of name) v
        | None -> ())
      (Prog_check.call_arg_sites g.dbody)
  in
  List.iter names_are_apart f.fgadgets;
  let rec circuit (cx : context) (c : circ) : circ =
    let q x = if cx.place = identity then x else fold_e (wire cx.place x) in
    let go = circuit cx in
    let loop v b =
      if List.mem v cx.scope then
        let w = Circ_subst.fresh v (List.map (fun v -> Var v) cx.scope) b in
        (w, circuit { cx with scope = w :: cx.scope } (Circ_subst.subst_circ [ (v, Var w) ] b))
      else (v, circuit { cx with scope = v :: cx.scope } b)
    in
    match (c, cx.control) with
    | CSkip, _ -> CSkip
    | CX_ t, None -> CX_ (q t)
    | CX_ t, Some w -> CCXg (w, q t)
    | CCXg (a, t), None -> CCXg (q a, q t)
    | CCXg (a, t), Some w -> CCCX (w, q a, q t)
    | CCCX (a, b, t), None -> CCCX (q a, q b, q t)
    | CCCX (a, b, t), Some w -> conjunction w (q a) cx.free (CCCX (cx.free, q b, q t))
    | CH t, None -> CH (q t)
    | CH t, Some w -> controlled_h w (q t)
    | CRz (t, k), None -> CRz (q t, k)
    | CRz (t, k), Some w -> CCtrl (w, CRz (q t, k))
    | CCtrl (v, CX_ t), Some w -> CCCX (w, q v, q t)
    | CCtrl (v, b), Some w ->
        conjunction w (q v) cx.free (circuit { cx with control = Some cx.free; free = add cx.free (Lit 1) } b)
    | CCtrl (v, b), None -> circuit { cx with control = Some (q v) } b
    | CSeq (a, b), _ ->
        let a = go a in
        CSeq (a, go b)
    | CIte (p, a, b), _ ->
        let a = go a in
        CIte (p, a, go b)
    | CForRange (v, lo, hi, b), _ ->
        let v, b = loop v b in
        CForRange (v, lo, hi, b)
    | CForRangeH (v, lo, hi, b), _ ->
        let v, b = loop v b in
        CForRangeH (v, lo, hi, b)
    | CForRangeDown (v, hi, b), _ ->
        let v, b = loop v b in
        CForRangeDown (v, hi, b)
    | CEmbed (o, b), _ -> circuit { cx with place = within cx.place { identity with offset = o } } b
    | CMeasure (t, k), None -> CMeasure (q t, k)
    | CCif (k, b), None -> CCif (k, go b)
    | CCifPar (v, n, k, p, b), None ->
        (* the variable of a parity is read in its slot and its condition, not in the block *)
        CCifPar (v, n, k, p, go b)
    | (CMeasure _ | CCif _ | CCifPar _), Some _ ->
        err "a measurement or a `when` under a control has no meaning, and a controlled gadget has one"
    | CCall (name, args, m), _ -> call cx name args m
  (* `a ∧ b` on the clean wire `s` around the body *)
  and conjunction a b s body = CSeq (CCCX (a, b, s), CSeq (body, CCCX (a, b, s)))
  and call cx name args m =
    let g = gadget (callee_of name) in
    let controlled = cx.control <> None in
    let place = within cx.place (of_map m) in
    let wires = need g.dname controlled in
    if (not controlled) && wires = 0 && place.form = Shift then
      CCall (name, args, if is_shift m && cx.place = identity then m else shift place.offset)
    else if keep_placements && (not controlled) && wires = 0 && cx.place = identity then CCall (name, args, m)
    else begin
      let shifted = place.offset <> Lit 0 in
      let copy = name_of { gadget = g.dname; form = place.form; shifted; controlled } in
      let extra =
        place.given
        @ (if shifted then [ place.offset ] else [])
        @ Option.to_list cx.control
        @ if wires > 0 then [ cx.free ] else []
      in
      CCall ((if is_reversed name then rev_prefix else "") ^ copy, args @ extra, map_id)
    end
  in
  let written (g : gadget_decl) (copy : copy) name =
    let given = List.init (match copy.form with Shift -> 0 | Table n | Formula (_, n) -> n) formal in
    let place =
      {
        form = copy.form;
        given = List.map (fun v -> Var v) given;
        offset = (if copy.shifted then Var offset_formal else Lit 0);
      }
    in
    let control = if copy.controlled then Some (Var control_wire) else None in
    {
      g with
      dname = name;
      dparams =
        (g.dparams @ given
        @ (if copy.shifted then [ offset_formal ] else [])
        @ (if copy.controlled then [ control_wire ] else [])
        @ if need g.dname copy.controlled > 0 then [ scratch_wire ] else []);
      dbody =
        circuit
          { place; control; free = Var scratch_wire; scope = g.dparams @ read_parameters g.dbody }
          g.dbody;
    }
  in
  let gadgets =
    List.map
      (fun (g : gadget_decl) ->
        written g { gadget = g.dname; form = Shift; shifted = false; controlled = false } g.dname)
      f.fgadgets
  in
  let programs =
    List.map
      (fun (p : prog_decl) ->
        let wires = scratch need false p.pbody in
        let free = if wires = 0 then Lit 0 else p.pqubits in
        {
          p with
          pqubits = (if wires = 0 then p.pqubits else fold_e (Add (p.pqubits, Lit wires)));
          pbody =
            circuit
              { place = identity; control = None; free; scope = read_parameters (CSeq (CX_ free, p.pbody)) }
              p.pbody;
        })
      f.fprograms
  in
  let rec copies written_so_far =
    match Queue.take_opt waiting with
    | None -> List.rev written_so_far
    | Some (copy, name) -> copies (written (gadget copy.gadget) copy name :: written_so_far)
  in
  { f with fgadgets = gadgets @ copies []; fprograms = programs }
