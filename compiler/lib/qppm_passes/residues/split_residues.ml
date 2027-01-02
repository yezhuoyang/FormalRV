(* Specialisation by residue (`--opt split-residues`): a `.qppm` program in which a choice by `e mod k` (k a number)
   is a number wherever the calls decide it.  CainXu's `cxMultiplyAdd` adds into the register
   `pBase + (wBase - pBase)·((m + pass) mod 2)`; where the residue of `m + pass` is known at a call, the register is
   known there.

   Calls.  A call goes to a copy of the gadget for what the call establishes about its formals: `x = v`, or
   `x ≡ r (mod k)` (`Residue_copies`).  Only the formals that reach a remainder count, by themselves or through
   calls (`Relevant_formals`).  The copy keeps the formals and the specification of the gadget, and the facts hold at
   every call that reaches it.  In its body each `x = v` is put in, and each `e mod k` that the facts decide is a
   number (`Residue_facts`).

   Loops.  `for lo <= v < hi: B`, where v reaches such a formal and the residue of lo is known, is unrolled by k:
     `for 0 <= j < (hi - lo) / k: B[v := lo + k j]; ..; B[v := lo + k j + k - 1]`, then
     `for 0 <= t < (hi - lo) mod k: B[v := lo + k ((hi - lo) / k) + t]`.
   The trips run in the same order, and each copy of B has a known residue for v.

   `--opt clone-by-value`: a formal that reaches the address of a data wire counts too, and a call whose argument for
   it is an expression of the program's parameters alone goes to a copy with that expression put in, so that every
   address of the copy is one that a layout can place.  The bounds of a loop whose variable reaches such a formal
   count as well, and a loop with at most [most_trips] trips, a number, is unrolled completely.

   `--opt window-copies` (with `prepare_qec --point FILE`): a formal counts that reaches a window of a product.  An
   argument for it that is a number at the parameter point gives a copy with that number, if the census of
   `Surgery_windows` finds windows of whole orbits there.  Short loops are unrolled as above, descending ones too.
   The copy is right at the point alone, which its pins say (`Copy_pins`).

   Recursion.  A gadget that calls itself may pass another value at every turn (`x + 2`), and so ask for a copy
   without end.  Where the copies exceed their limit the pass starts again, and such a gadget then takes a value only
   from an argument that is a formal passed on or reads none; residues it takes as before.

   Soundness: unrolling a loop in order, putting in for a formal what every caller passes, and reducing `e mod k` by
   residues that hold at every call of the copy are identities of the program; a window copy is one under its pins.
   A program without such a formal comes back unchanged. *)

open Gexpr
open Qppm_ast
open Residue_facts

let enabled () =
  List.exists
    (fun (pass : Optional_passes.t) -> !(pass.cell))
    Optional_passes.[ split_residues; clone_by_value; clone_fan_widths; window_copies ]

(* a choice whose condition is a number is decided.  `pair-levels` writes a trip of a carry tree as a choice among
   three calls: no copy is made then for a call that no trip makes.  `literal-choices` asks for the same of any
   choice: an unrolled `if i != 0: interior(i) else: first()` would leave a copy of the interior cell at i = 0, which
   need not be a gadget that the lowering accepts *)
let decides_choices () = !(Optional_passes.pair_levels.cell) || !(Optional_passes.literal_choices.cell)

(* the trips of a loop that is unrolled completely *)
let most_trips = 16

(* of all the loops together *)
let most_unrolled () = Residue_copies.limit "FORMALRV_SPLIT_MAX_UNROLLED" 2048

type t = {
  copies : Residue_copies.t;
  mutable unrolled : int;  (** trips so far *)
  mutable groups : int;  (** loops unrolled by a modulus: they number the names of the new loops *)
}

let put v e = map_exprs (fun x -> Stream_accesses.(fold (subst_g [ (v, e) ] x)))

(* what the variable [v] of a loop over [b] reaches *)
let reached (t : t) v b : Relevant_formals.mark list = Relevant_formals.reached t.copies.relevant v b

let rec body (t : t) (s : scope) (p : ast) : ast =
  match p with
  | Call (callee, args, at) ->
      let callee = Residue_copies.for_call t.copies s callee args in
      Call (callee, List.map (rewritten s) args, at)
  | App (a, b) -> App (body t s a, body t s b)
  | ForRange (v, lo, hi, b) -> ascending t s v (rewritten s lo) (rewritten s hi) b
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, rewritten s lo, rewritten s hi, body t (in_loop v s) b)
  | ForRangeDown (v, hi, b) -> (
      match rewritten s hi with
      | Lit n
        when Relevant_formals.by_window () && n <= most_trips
             && List.mem Relevant_formals.Window (reached t v b) ->
          unrolled t s v b ~order:", descending" (List.init n (fun i -> n - 1 - i))
      | hi -> ForRangeDown (v, hi, body t (in_loop v s) b))
  | Ite (c, a, b) -> (
      match map_pred (rewritten s) c with
      | PNonzero (Lit n) when decides_choices () -> body t s (if n <> 0 then a else b)
      | PIsZero (Lit n) when decides_choices () -> body t s (if n = 0 then a else b)
      | c -> Ite (c, body t s a, body t s b))
  | Cond (c, b) -> Cond ({ c with cidx = rewritten s c.cidx }, body t s b)
  | CondNot (c, b) -> CondNot ({ c with cidx = rewritten s c.cidx }, body t s b)
  | Embed (offset, b) -> Embed (rewritten s offset, body t s b)
  | leaf -> map_exprs (rewritten s) leaf

(* the loop [for lo <= v < hi: b] *)
and ascending t s v lo hi b =
  let marks = reached t v b in
  let k = common_modulus (Relevant_formals.moduli marks) in
  match (lo, hi) with
  | Lit first, Lit last
    when first <= last
         && last - first <= most_trips
         && Relevant_formals.(List.mem Address marks || List.mem Window marks) ->
      unrolled t s v b ~order:"" (List.init (last - first) (fun i -> first + i))
  | _ when k < 2 || residue { s with facts = List.remove_assoc v s.facts } k lo = None ->
      ForRange (v, lo, hi, body t (in_loop ~range:(lo, hi) v s) b)
  | _ -> by_modulus t s v ~k lo hi b

(* one copy of [b] for each of the numbers of [v] *)
and unrolled t s v b ~order numbers =
  let trips = List.length numbers in
  t.unrolled <- t.unrolled + trips;
  if t.unrolled > most_unrolled () then
    Residue_copies.refuse "more than %d unrolled trips (FORMALRV_SPLIT_MAX_UNROLLED), at the loop over %s"
      (most_unrolled ()) v;
  Residue_copies.say t.copies "loop over %s unrolled completely (%d trips%s; its variable reaches an address)"
    v trips order;
  seq_all (List.map (fun n -> body t (in_loop v s) (put v (Lit n) b)) numbers)

(* [k] trips at a time, so that each copy of [b] has a residue that decides what its calls choose by (the GCD's
   groups: j mod 2 for the flag store, j mod 3 beside it) *)
and by_modulus t s v ~k lo hi b =
  t.groups <- t.groups + 1;
  let group = Printf.sprintf "%s__u%d" v t.groups and rest = Printf.sprintf "%s__t%d" v t.groups in
  let fold = Stream_accesses.fold in
  let span = fold (Sub (hi, lo)) in
  let groups = fold (Div (span, Lit k)) in
  let s = in_loop v s in
  let trip s number = body t s (put v number b) in
  let in_group = in_loop ~range:(Lit 0, groups) group s in
  let trips = List.init k (fun i -> trip in_group (fold (Add (lo, Add (Mul (Lit k, Var group), Lit i))))) in
  (* fewer than k trips are left: one by one when they are numbers, so that each has a residue too (the GCD's last
     group, j = 133 of 1 <= j < 134) *)
  let tail =
    match (lo, span) with
    | Lit first, Lit n -> seq_all (List.init (n mod k) (fun i -> trip s (Lit (first + (k * (n / k)) + i))))
    | _ ->
        let number = fold (Add (lo, Add (Mul (Lit k, Div (span, Lit k)), Var rest))) in
        ForRange (rest, Lit 0, fold (Mod (span, Lit k)), trip s number)
  in
  Residue_copies.say t.copies "loop over %s unrolled by %d in order (its variable reaches a residue choice)" v
    k;
  App (ForRange (group, Lit 0, groups, seq_all trips), tail)

(** The program with its copies, and a line for each copy and each loop unrolled. *)
let apply (file : qppm_file) : qppm_file * string list =
  let relevant = Relevant_formals.of_file file in
  if Relevant_formals.none relevant then (file, [])
  else
    let rewrite ~settled () =
      let t = { copies = Residue_copies.create ~settled file relevant; unrolled = 0; groups = 0 } in
      if settled <> [] then
        Residue_copies.say t.copies
          "past a limit at first: no copy for a value that %s computes at a call of itself"
          (String.concat ", " settled);
      let write facts g = body t { facts; ranges = []; local = g.gparams } g.gbody in
      let gadgets = List.map (fun g -> { g with gbody = write [] g }) file.gadgets in
      let prog_body = Option.map (body t { facts = []; ranges = []; local = [] }) file.prog_body in
      let copies = Residue_copies.write_all t.copies write in
      ({ file with gadgets = gadgets @ copies; prog_body }, List.rev t.copies.log)
    in
    let all = rewrite ~settled:[] in
    match Residue_copies.recursive file with
    | [] -> all ()
    (* a recursion that computes an argument at each turn asks for a copy at each turn *)
    | settled -> Residue_copies.or_else all (rewrite ~settled)
