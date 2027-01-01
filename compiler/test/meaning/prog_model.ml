(* A small program of the `.prog` language, as the fuzzer writes it: an expression is its text together with its
   value, so that the text a program is printed with and the meaning it is run with come from one place, and
   neither goes through the compiler's reader. *)

type env = (string * int) list

(** [level] is the precedence of the text: 0 for a sum, 1 for a product, 2 for an atom. *)
type expr = { text : string; level : int; value : env -> int }

let lit n = { text = string_of_int n; level = 2; value = (fun _ -> n) }
let var v = { text = v; level = 2; value = List.assoc v }
let at level e = if e.level >= level then e.text else "(" ^ e.text ^ ")"
let add a b = { text = at 0 a ^ " + " ^ at 1 b; level = 0; value = (fun s -> a.value s + b.value s) }
let sub a b = { text = at 0 a ^ " - " ^ at 1 b; level = 0; value = (fun s -> max 0 (a.value s - b.value s)) }
let mul a b = { text = at 1 a ^ " * " ^ at 2 b; level = 1; value = (fun s -> a.value s * b.value s) }

let div a b =
  {
    text = at 1 a ^ " // " ^ at 2 b;
    level = 1;
    value = (fun s -> match b.value s with 0 -> 0 | d -> a.value s / d);
  }

let modulo a b =
  {
    text = at 1 a ^ " % " ^ at 2 b;
    level = 1;
    value = (fun s -> match b.value s with 0 -> a.value s | d -> a.value s mod d);
  }

let maximum a b =
  {
    text = Printf.sprintf "max(%s, %s)" a.text b.text;
    level = 2;
    value = (fun s -> max (a.value s) (b.value s));
  }

let minimum a b =
  {
    text = Printf.sprintf "min(%s, %s)" a.text b.text;
    level = 2;
    value = (fun s -> min (a.value s) (b.value s));
  }

let if_less a b c d =
  {
    text = Printf.sprintf "(if %s < %s then %s else %s)" a.text b.text c.text d.text;
    level = 2;
    value = (fun s -> if a.value s < b.value s then c.value s else d.value s);
  }

type condition = { ptext : string; holds : env -> bool }
type gate = X | Z | H | CX | CZ | CCX | Rz of expr

(** A placement: the text after `@`, and the wire of the caller that wire [i] of the callee is. *)
type placement = { shown : string; wire : env -> int -> int }

type stmt =
  | Gate of gate * expr list
  | Measure of expr * expr
  | For of string * expr * expr * bool * stmt list  (** [lo ≤ v < hi], and whether it is `headfirst` *)
  | Down of string * expr * stmt list
  | If of condition * stmt list * stmt list
  | Ctrl of expr * stmt list
  | When of expr * stmt list
  | When_parity of string * expr * expr * condition * stmt
  | Call of { inverse : bool; name : string; arguments : expr list; placement : placement }

type gadget = { name : string; formals : string list; width : expr; slots : expr option; body : stmt list }

type t = {
  params : (string * int) list;  (** each with its value at the witness *)
  maps : string list;
  gadgets : gadget list;
  wires : expr;
  records : expr;
  main : stmt list;
}

(* Printing. *)

let gate_name = function
  | X -> "X"
  | Z -> "Z"
  | H -> "H"
  | CX -> "CX"
  | CZ -> "CZ"
  | CCX -> "CCX"
  | Rz _ -> "Rz"

let texts es = String.concat ", " (List.map (fun e -> e.text) es)

let rec lines indent body =
  let pad = String.make indent ' ' in
  let block head inner = (pad ^ head ^ ":") :: lines (indent + 2) inner in
  List.concat_map
    (function
      | Gate (Rz j, [ q ]) -> [ Printf.sprintf "%sRz(%s, %s)" pad q.text j.text ]
      | Gate (g, wires) -> [ Printf.sprintf "%s%s(%s)" pad (gate_name g) (texts wires) ]
      | Measure (q, slot) -> [ Printf.sprintf "%smeasure %s ↦ c[%s]" pad q.text slot.text ]
      | For (v, lo, hi, headfirst, inner) ->
          block
            (Printf.sprintf "for %s ≤ %s < %s%s" lo.text v hi.text (if headfirst then " headfirst" else ""))
            inner
      | Down (v, hi, inner) -> block (Printf.sprintf "for %s > %s ≥ 0" hi.text v) inner
      | If (p, yes, []) -> block ("if " ^ p.ptext) yes
      | If (p, yes, no) -> block ("if " ^ p.ptext) yes @ block "else" no
      | Ctrl (q, inner) -> block ("ctrl " ^ q.text) inner
      | When (slot, inner) -> block (Printf.sprintf "when c[%s]" slot.text) inner
      | When_parity (v, count, slot, p, one) ->
          block (Printf.sprintf "when ⊕ %s < %s . (c[%s] ∧ %s)" v count.text slot.text p.ptext) [ one ]
      | Call { inverse; name; arguments; placement } ->
          [
            Printf.sprintf "%s%s%s(%s) @ %s" pad
              (if inverse then "uncompute " else "")
              name (texts arguments) placement.shown;
          ])
    body

let to_string p =
  let equations = List.map (fun (v, n) -> Printf.sprintf "%s=%d" v n) p.params in
  let unit head width slots body =
    ""
    :: Printf.sprintf "%s[q: %s%s]" head width.text
         (match slots with None -> "" | Some k -> ", c: " ^ k.text)
    :: lines 2 body
  in
  let gadget g =
    match unit ("gadget " ^ g.name) g.width g.slots g.body with
    | blank :: head :: body -> blank :: Printf.sprintf "%s(%s):" head (String.concat ", " g.formals) :: body
    | other -> other
  in
  let main =
    match unit "program main" p.wires (Some p.records) p.main with
    | blank :: head :: body -> blank :: (head ^ ":") :: body
    | other -> other
  in
  let header =
    [ "code surface d=3" ]
    @ (if p.params = [] then []
       else
         [ "params " ^ String.concat ", " (List.map fst p.params); "witness " ^ String.concat ", " equations ])
    @ p.maps
  in
  String.concat "\n" (header @ List.concat_map gadget p.gadgets @ main) ^ "\n"

(* Unrolling: the gates of a run at the witness, one after another. *)

type step =
  | Unitary of { gate : gate; angle : int; dagger : bool; controls : int list; wires : int list }
  | Read of { wire : int; slot : int }

(** One step runs where every one of its [guards], a set of slots, holds an odd number of ones. *)
type guarded = { guards : int list list; step : step }

let distinct xs = List.length (List.sort_uniq compare xs) = List.length xs

(** The program breaks a rule of the language at its witness: a mistake of the generator or of a reduction. *)
exception Invalid of string

(** [visit] is told of each statement that is reached. *)
let unroll ?(visit : stmt -> unit = ignore) (p : t) : guarded list =
  let within width i = if i >= 0 && i < width then i else raise (Invalid "a wire outside its register") in
  let rec body env wire guards controls stmts = List.concat_map (one env wire guards controls) stmts
  and one env wire guards controls s =
    visit s;
    match s with
    | Gate (gate, qs) ->
        let wires = List.map (fun q -> wire (q.value env)) qs in
        if not (distinct (controls @ wires)) then raise (Invalid "two equal wires");
        let angle = match gate with Rz j -> j.value env | _ -> 0 in
        [ { guards; step = Unitary { gate; angle; dagger = false; controls; wires } } ]
    | Measure (q, slot) ->
        if guards <> [] || controls <> [] then raise (Invalid "a measurement under a condition");
        [ { guards; step = Read { wire = wire (q.value env); slot = slot.value env } } ]
    | For (v, lo, hi, _, inner) ->
        let first = lo.value env in
        List.concat
          (List.init
             (max 0 (hi.value env - first))
             (fun k -> body ((v, first + k) :: env) wire guards controls inner))
    | Down (v, hi, inner) ->
        let n = hi.value env in
        List.concat (List.init n (fun k -> body ((v, n - 1 - k) :: env) wire guards controls inner))
    | If (c, yes, no) -> body env wire guards controls (if c.holds env then yes else no)
    | Ctrl (q, inner) -> body env wire guards (wire (q.value env) :: controls) inner
    | When (slot, inner) -> body env wire ([ slot.value env ] :: guards) controls inner
    | When_parity (v, count, slot, c, inner) ->
        let chosen =
          List.filter_map
            (fun k ->
              let env = (v, k) :: env in
              if c.holds env then Some (slot.value env) else None)
            (List.init (count.value env) Fun.id)
        in
        one env wire (chosen :: guards) controls inner
    | Call { inverse; name; arguments; placement } ->
        let g =
          match List.find_opt (fun g -> g.name = name) p.gadgets with
          | Some g -> g
          | None -> raise (Invalid "a call of a gadget that is gone")
        in
        let inner_env = List.combine g.formals (List.map (fun a -> a.value env) arguments) @ p.params in
        let width = g.width.value inner_env in
        let steps =
          body inner_env (fun i -> wire (placement.wire env (within width i))) guards controls g.body
        in
        if not inverse then steps
        else
          List.rev_map
            (fun s ->
              match s.step with
              | Read _ -> raise (Invalid "the inverse of a measurement")
              | Unitary u -> { s with step = Unitary { u with dagger = not u.dagger } })
            steps
  in
  body p.params (within (p.wires.value p.params)) [] [] p.main

(** The program with a gadget of its own for each call, in which no statement is left that the witness never
    reaches. It does what [p] does. *)
let reached (p : t) : t =
  let gadgets = ref [] in
  (* every statement is a new one, so that `==` below tells two calls apart *)
  let rec apart body =
    List.map
      (function
        | For (v, lo, hi, h, b) -> For (v, lo, hi, h, apart b)
        | Down (v, hi, b) -> Down (v, hi, apart b)
        | If (c, yes, no) -> If (c, apart yes, apart no)
        | Ctrl (q, b) -> Ctrl (q, apart b)
        | When (slot, b) -> When (slot, apart b)
        | When_parity (v, n, slot, c, b) -> When_parity (v, n, slot, c, List.hd (apart [ b ]))
        | Call c ->
            let g = List.find (fun g -> g.name = c.name) p.gadgets in
            let body = apart g.body in
            let name = Printf.sprintf "%s%d" g.name (List.length !gadgets) in
            gadgets := { g with name; body } :: !gadgets;
            Call { c with name }
        | Gate (g, wires) -> Gate (g, wires)
        | Measure (q, slot) -> Measure (q, slot))
      body
  in
  let main = apart p.main in
  let p = { p with main; gadgets = List.rev !gadgets } in
  let seen = ref [] in
  ignore (unroll ~visit:(fun s -> if not (List.memq s !seen) then seen := s :: !seen) p);
  let empty = ref [] in
  let rec live body =
    List.concat_map
      (fun s ->
        let block b close = match live b with [] -> [] | b -> [ close b ] in
        if not (List.memq s !seen) then []
        else
          match s with
          | For (v, lo, hi, h, b) -> block b (fun b -> For (v, lo, hi, h, b))
          | Down (v, hi, b) -> block b (fun b -> Down (v, hi, b))
          | If (c, yes, no) -> (
              match (live yes, live no) with [], other -> other | yes, no -> [ If (c, yes, no) ])
          | Ctrl (q, b) -> block b (fun b -> Ctrl (q, b))
          | When (slot, b) -> block b (fun b -> When (slot, b))
          | When_parity (_, _, _, _, b) -> block [ b ] (fun _ -> s)
          | Call c -> if List.mem c.name !empty then [] else [ s ]
          | Gate _ | Measure _ -> [ s ])
      body
  in
  let gadgets =
    List.filter_map
      (fun g ->
        match live g.body with
        | [] ->
            empty := g.name :: !empty;
            None
        | body -> Some { g with body })
      p.gadgets
  in
  { p with main = live p.main; gadgets }
