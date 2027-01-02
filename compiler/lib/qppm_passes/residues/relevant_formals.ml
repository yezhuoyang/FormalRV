(* The formals of each gadget for which the residue pass makes copies, with what each of them reaches: a remainder,
   the address of a data wire, or a window of a product.  A formal that is passed on to such a formal is one too. *)

open Gexpr
open Qppm_ast

type mark =
  | Window  (** the address of a product that a surgery window may take, or the bounds of a loop around it *)
  | Address  (** the address of a data wire, or the width of a fan-out *)
  | Modulus of int  (** a dividend, under this modulus *)

type t = {
  formals : (string, string list) Hashtbl.t;  (** of every gadget *)
  marks : (string, (string * mark list) list) Hashtbl.t;  (** of a gadget's formals; none for the others *)
}

let by_address () = !(Optional_passes.clone_by_value.cell) || !(Optional_passes.clone_fan_widths.cell)
let by_window () = !(Optional_passes.window_copies.cell)
let none (t : t) = Hashtbl.length t.marks = 0
let moduli : mark list -> int list = List.filter_map (function Modulus k -> Some k | _ -> None)

(** The arguments of a call for the callee's formals that have marks. *)
let arguments (t : t) (callee : string) (args : expr list) : (string * mark list * expr) list =
  let marks = Table_lists.find t.marks callee in
  let rec pairs = function
    | formal :: formals, arg :: args -> (
        let rest = pairs (formals, args) in
        match List.assoc_opt formal marks with Some m -> (formal, m, arg) :: rest | None -> rest)
    | _ -> []
  in
  pairs (Table_lists.find t.formals callee, args)

(** What the variable [v] reaches through the calls of [body]. *)
let reached (t : t) (v : string) (body : ast) : mark list =
  List.sort_uniq compare
    (List.concat_map
       (fun (callee, args) ->
         List.concat_map
           (fun (_, marks, arg) -> if Prog.mentions_e v arg then marks else [])
           (arguments t callee args))
       (calls body))

(* the moduli of the remainders in [e] whose dividend mentions [v] *)
let rec moduli_of v (e : expr) : int list =
  match e with
  | IfLt (a, b, c, d) -> List.concat_map (moduli_of v) [ a; b; c; d ]
  | RecBand (a, b, c) -> List.concat_map (moduli_of v) [ a; b; c ]
  | Sum (w, n, b) -> moduli_of v n @ if String.equal w v then [] else moduli_of v b
  | _ -> (
      let inside = List.concat_map (moduli_of v) (children e) in
      match e with
      | Mod (a, b) when Prog.mentions_e v a -> (
          match Stream_accesses.fold b with
          | Lit k when Residue_facts.decided_modulus k -> k :: inside
          | _ -> inside)
      | _ -> inside)

(* every expression of a body *)
let expressions (b : ast) : expr list =
  let all = ref [] in
  let keep e =
    all := e :: !all;
    e
  in
  ignore (map_exprs keep b);
  List.rev !all

(* the addresses of data wires in a body: of the factors, the operands of a gate, a wire read, an offset *)
let addresses : ast -> expr list =
  let of_factor f = if f.reg = Q then [ f.qubit ] else [] in
  collect (function
    | Embed (offset, _) -> [ offset ]
    | Call (_, _, MapShift e) -> [ e ]
    | MeasP (factors, _) | FrameP factors | FrameC factors -> List.concat_map of_factor factors
    | PpmRot r -> List.concat_map of_factor r.paxis
    | Meas (q, _) -> [ q ]
    | Gate (GateX a) -> [ a ]
    | Gate (GateCX (a, b)) -> [ a; b ]
    | Gate (GateCCX (a, b, c)) -> [ a; b; c ]
    | _ -> [])

(* the data address of a measurement that a surgery window may take: one data factor, the others on ancillas *)
let window_address : ast -> expr option = function
  | MeasP (factors, _) -> (
      match List.filter (fun f -> f.reg = Q) factors with
      | [ f ] when List.mem f.kind Surgery_windows.window_letters -> Some f.qubit
      | _ -> None)
  | _ -> None

(** What reaches a window in [body]: the address of each such measurement inside a loop, and the bounds and
    offsets around it. Of a loop with one directly in its body, every data address counts too: the
    surgery-windows pass splits the loop by its statements only when it can tell every operand of a trip from
    every other's. *)
let window_sites (body : ast) : expr list =
  let rec directly p =
    window_address p <> None
    ||
    match p with
    | App (a, b) | Ite (_, a, b) -> directly a || directly b
    | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> directly b
    | _ -> false
  in
  let rec sites around ~in_loop p =
    let loop bounds b =
      (if directly b then bounds @ addresses b else []) @ sites (bounds @ around) ~in_loop:true b
    in
    match p with
    | App (a, b) | Ite (_, a, b) -> sites around ~in_loop a @ sites around ~in_loop b
    | ForRange (_, lo, hi, b) | ForRangeH (_, lo, hi, b) -> loop [ lo; hi ] b
    | ForRangeDown (_, hi, b) -> loop [ hi ] b
    | Cond (_, b) | CondNot (_, b) -> sites around ~in_loop b
    | Embed (offset, b) -> sites (offset :: around) ~in_loop b
    | _ -> ( match window_address p with Some address when in_loop -> address :: around | _ -> [])
  in
  sites [] ~in_loop:false body

(* `clone-fan-widths`: the bounds of the fan-outs of a body, `for v in [lo, hi): if p: <one CX>`, which is what
   `fuse-fanout` fuses.  A fan-out of literal width is a family merge of literal size, which the scheduler can place
   as one item (its cat `seam-layer`, its trips `seam-rounds`). *)
let fan_bounds : ast -> expr list =
  collect (function
    | ForRange (v, lo, hi, Ite (_, body, Nop)) when Fused_fanout.fanout_target v body <> None -> [ lo; hi ]
    | _ -> [])

(* the marks that the body of a gadget gives its formal [x] by itself *)
let own_marks (g : gadget) : string -> mark list =
  let expressions = expressions g.gbody in
  let when_selected selected sites = if selected then sites g.gbody else [] in
  let addresses =
    when_selected !(Optional_passes.clone_by_value.cell) addresses
    @ when_selected !(Optional_passes.clone_fan_widths.cell) fan_bounds
  in
  let windows = when_selected (by_window ()) window_sites in
  fun x ->
    let mark m sites = if List.exists (Prog.mentions_e x) sites then [ m ] else [] in
    mark Window windows @ mark Address addresses
    @ List.map (fun k -> Modulus k) (List.concat_map (moduli_of x) expressions)

(* [f] at every call of a body, with the loops around it: each variable with its loop's bounds *)
let rec iter_calls f loops : ast -> unit = function
  | Call (callee, args, _) -> f loops callee args
  | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) -> iter_calls f ((v, [ lo; hi ]) :: loops) b
  | ForRangeDown (v, hi, b) -> iter_calls f ((v, [ hi ]) :: loops) b
  | App (a, b) | Ite (_, a, b) ->
      iter_calls f loops a;
      iter_calls f loops b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> iter_calls f loops b
  | _ -> ()

(** The formals of [file] that have marks: a fixpoint over its calls. *)
let of_file (file : qppm_file) : t =
  let t = { formals = Hashtbl.create 64; marks = Hashtbl.create 32 } in
  let changed = ref true in
  let add (g : gadget) marks x =
    let known = Table_lists.find t.marks g.gname in
    let before = Option.value ~default:[] (List.assoc_opt x known) in
    let after = List.sort_uniq compare (before @ marks) in
    if after <> before then (
      Hashtbl.replace t.marks g.gname ((x, after) :: List.remove_assoc x known);
      changed := true)
  in
  List.iter
    (fun (g : gadget) ->
      Hashtbl.replace t.formals g.gname g.gparams;
      let marks = own_marks g in
      List.iter (fun x -> add g (marks x) x) g.gparams)
    file.gadgets;
  let pass_on (g : gadget) loops callee args =
    let mentioned_in es x = List.exists (Prog.mentions_e x) es in
    let add_where es marks = List.iter (add g marks) (List.filter (mentioned_in es) g.gparams) in
    List.iter
      (fun (_, marks, arg) ->
        add_where [ arg ] marks;
        (* the bounds of a loop whose variable reaches an address or a window: a number for them unrolls it *)
        let through =
          List.filter
            (function Window -> by_window () | Address -> by_address () | Modulus _ -> false)
            marks
        in
        if through <> [] then
          List.iter (fun (v, bounds) -> if Prog.mentions_e v arg then add_where bounds through) loops)
      (arguments t callee args)
  in
  while !changed do
    changed := false;
    List.iter (fun (g : gadget) -> iter_calls (pass_on g) [] g.gbody) file.gadgets
  done;
  t
