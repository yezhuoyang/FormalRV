(* Fixed logical-wire assignments are compilation inputs, not new PPM operations.

   A layout line is `FAMILY CODE d=D wires=[LO,HI)`.  Each endpoint is an integer, as before,
   or an expression over the program's declared parameters in the system resource grammar
   (`Resource_expr`: + - * / % ^ and parentheses), e.g. `Cold Yoked d=12 wires=[expBase, top)`
   (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md §3 P2).  An all-integer layout takes exactly the
   path it took before symbolic endpoints existed. *)
open Gexpr

type family = { name : string; code : Code.block; lo : idx; hi : idx }
type t = family list
exception Invalid of string
let bad fmt = Printf.ksprintf (fun s -> raise (Invalid s)) fmt

let literal_of e = match fold e with Lit n -> Some n | _ -> None
let literal_range f = match literal_of f.lo, literal_of f.hi with
  | Some a, Some b -> Some (a, b) | _ -> None
let is_literal fs = List.for_all (fun f -> literal_range f <> None) fs

(** Blocks of family [f]: ⌈(HI − LO) / k⌉, written `(HI − LO + k − 1) / k` when symbolic. *)
let blocks f = match literal_range f with
  | Some (lo, hi) -> Lit (checked_add (hi-lo) (f.code.Code.k-1) / f.code.Code.k)
  | None -> fold (Div (Add (Sub (f.hi, f.lo), Lit (f.code.Code.k-1)), Lit f.code.Code.k))
let formals fs = List.map (fun f -> Qec_ast.FFam(f.code.name,blocks f,f.name)) fs
let block_count fs = List.fold_left (fun n f -> fold (Add (n, blocks f))) (Lit 0) fs
let codes fs = List.sort_uniq (fun a b -> compare a.Code.name b.Code.name)
  (List.map (fun f -> f.code) fs)

(* ── Obligations a symbolic layout leaves to the program's `requires` ─────────────────
   A fact `Nat_inequality` cannot prove from the naturals alone (a family is nonempty, a
   QEC block index is below its family's symbolic count) is not refused: it is recorded
   here and reported with the compiler's other layout obligations. *)
let obligations : string list ref = ref []
let oblige fmt = Printf.ksprintf (fun s ->
  if not (List.mem s !obligations) then obligations := !obligations @ [s]) fmt

(* The unproved obligations above as executable `requires` conjuncts, with their home: [None]
   the program (a fact over its parameters), [Some g] gadget g.  `Qec_families.carry_obligations`
   writes them into the `.qec`.  A conjunct is kept in its printed-and-reparsed form, so the
   `.qec` reprints it byte for byte; one the `requires` reader cannot read back is listed in
   [unreadable] instead (it stays a printed obligation only). *)
let carried : (string option * Requires.clause) list ref = ref []
let unreadable : string list ref = ref []
let carry (home : string option) (c : Requires.clause) =
  let text = Requires.clause_text c in
  match Requires.parse text with
  | [ c ] -> if not (List.mem (home, c) !carried) then carried := !carried @ [ (home, c) ]
  | _ -> if not (List.mem text !unreadable) then unreadable := !unreadable @ [ text ]
let reset_obligations () = obligations := []; carried := []; unreadable := []

(** Normal-form equality: syntactic after `norm`, else both inequalities. *)
let same a b =
  let a = fold a and b = fold b in
  a = b || equal_shared (norm a) (norm b) || (Nat_inequality.le a b && Nat_inequality.le b a)

let rec free_vars acc = function
  | Lit _ -> acc
  | Var v -> if List.mem v acc then acc else acc @ [v]
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      free_vars (free_vars acc a) b
  | Arr (_, e) | TableMax (_, e) -> free_vars acc e
  | Sum (w, n, b) -> free_vars acc n @ List.filter (fun v -> v <> w && not (List.mem v acc))
      (free_vars [] b)
  | IfLt _ | RecBand _ -> acc

let valid_name s = s<>"" && not(s.[0]>='0' && s.[0]<='9') &&
  String.for_all (function 'a'..'z'|'A'..'Z'|'0'..'9'|'_' -> true|_->false) s

let validate fs =
  if fs=[] then bad "layout: at least one family is required";
  ignore(List.fold_left (fun finish f ->
    if not(valid_name f.name) || f.name="LogicalAncilla" || Qppm_parse.starts_with "rv_" f.name then
      bad "layout: invalid or reserved family `%s`" f.name;
    (match literal_of finish, literal_range f with
     | Some finish, Some (lo, hi) ->
         if lo<>finish || hi<=lo then
           bad "layout: ranges must be contiguous, ordered and disjoint (expected wire %d)" finish
     | _ ->
         (* Contiguity by normal-form equality: LO₀ = 0 and HIᵢ = LOᵢ₊₁. *)
         if not (same f.lo finish) then
           bad "layout: ranges must be contiguous, ordered and disjoint (family %s starts at %s, expected %s)"
             f.name (pp (fold f.lo)) (pp (fold finish));
         if Nat_inequality.le f.hi f.lo then
           bad "layout: family %s has an empty wire range [%s, %s)" f.name (pp (fold f.lo)) (pp (fold f.hi));
         if not (Nat_inequality.le (Add (f.lo, Lit 1)) f.hi) then begin
           oblige "layout: family %s is nonempty: %s < %s" f.name (pp (fold f.lo)) (pp (fold f.hi));
           (* a fact of the parameter point: with HI < LO the next family would overlap this one *)
           carry None { Requires.qvars = []; premise = [];
                        disj = [ { Requires.rel = Requires.Lt; lhs = fold f.lo; rhs = fold f.hi } ] }
         end);
    if f.code.d<=0 || f.code.k<=0 || f.code.name="operand_codes" then bad "layout: invalid or reserved code";
    let wf=Code.check_wf f.code in
    if not wf.wf_ok then bad "layout: invalid code %s: %s" f.code.name (String.concat "; " wf.wf_notes);
    f.hi) (Lit 0) fs);
  if List.length fs<>List.length(List.sort_uniq compare (List.map (fun f->f.name) fs)) then
    bad "layout: duplicate family name";
  List.iter (fun f -> List.iter (fun other ->
    if f.code.name=other.code.name && f.code<>other.code then bad "layout: inconsistent code %s" f.code.name) fs) fs

(* The two endpoints of `[LO,HI)`, split at the one comma outside parentheses. *)
let split_endpoints span =
  let depth = ref 0 and cut = ref [] in
  String.iteri (fun i c -> match c with
    | '(' -> incr depth | ')' -> decr depth
    | ',' when !depth = 0 -> cut := i :: !cut | _ -> ()) span;
  match !cut with
  | [i] -> Some (String.sub span 0 i, String.sub span (i+1) (String.length span - i - 1))
  | _ -> None

let endpoint text =
  let text = String.trim text in
  match int_of_string_opt text with
  | Some n -> Lit n
  | None ->
      (try fold (Resource_expr.parse text) with _ ->
         bad "layout: invalid wire endpoint `%s`; expected an integer or an expression over program parameters" text)

let parse ~declared text =
  let family line = match Machine_decl.words (String.trim line) with
    | name::code::distance::(_::_ as range) ->
        let range = String.concat " " range in
        let value prefix s =
          if not(Qppm_parse.starts_with prefix s) then bad "layout: expected %s" prefix;
          Qppm_parse.drop (String.length prefix) s in
        if not(valid_name name) || name="LogicalAncilla" || Qppm_parse.starts_with "rv_" name then
          bad "layout: invalid or reserved family `%s`" name;
        let d=try int_of_string(value "d=" distance) with Failure _ -> bad "layout: invalid distance" in
        let span=value "wires=[" range in
        if not(Qppm_parse.ends_with ")" span) then bad "layout: expected wires=[lo,hi)";
        let lo,hi=match split_endpoints (String.sub span 0 (String.length span-1)) with
          | Some (a,b) -> endpoint a, endpoint b
          | None -> bad "layout: expected two wire endpoints" in
        let code=try Code.resolve ~declared code d with Failure s -> bad "layout: %s" s in
        let literal_bad = match lo, hi with
          | Lit lo, Lit hi -> lo<0 || hi<=lo
          | Lit lo, _ | _, Lit lo -> lo<0
          | _ -> false in
        if d<=0 || code.d<>d || code.k<=0 || literal_bad then bad "layout: invalid code or wire range";
        let wf=Code.check_wf code in
        if not wf.wf_ok then bad "layout: invalid code %s: %s" code.name (String.concat "; " wf.wf_notes);
        {name;code;lo;hi}
    | _ -> bad "layout: expected FAMILY CODE d=D wires=[LO,HI)" in
  let fs=String.split_on_char '\n' text |> List.map String.trim |> List.filter ((<>) "")
    |> List.map family in
  validate fs;
  fs

(** Fix declared scalars (`prepare_qec --specialize`) in the endpoints. *)
let specialize bindings fs =
  if bindings = [] then fs else
  let env = List.map (fun (n, v) -> n, Lit v) bindings in
  List.map (fun f -> { f with lo = fold (subst_idx env f.lo); hi = fold (subst_idx env f.hi) }) fs

(** The last HI equals the program's logical width (normal-form equality), and every
    endpoint names only declared program parameters. *)
let validate_width ?(params=[]) fs width =
  List.iter (fun f -> List.iter (fun v ->
    if not (List.mem v params) then
      bad "layout: wire endpoint of family %s mentions `%s`, which is not a declared program parameter"
        f.name v) (free_vars (free_vars [] f.lo) f.hi)) fs;
  let last = (List.hd (List.rev fs)).hi in
  match width, literal_of last with
  | Some e, Some n when fold(of_gexpr e)=Lit n -> ()
  | Some e, None when (try same (of_gexpr e) last with Refused _ -> false) -> ()
  | _ -> bad "layout: program logical width must equal the fixed mapping's complete wire range"

(* Interval reasoning is universal over loop binders, never based on a witness. *)
let rec interval binders expression =
  let expression=fold expression in
  let pair a b f = match interval binders a,interval binders b with
    | Some(a,b),Some(c,d) -> Some(f a b c d) | _ -> None in
  match expression with
  | Lit n when n>=0 -> Some(n,n)
  | Var v -> (match List.assoc_opt v binders with
      | Some(lo,hi) -> (match interval (List.remove_assoc v binders) lo,
          interval (List.remove_assoc v binders) hi with
          | Some(a,_),Some(_,d) when d>a -> Some(a,d-1) | _ -> None)
      | None -> None)
  | Add(a,b) -> pair a b (fun a b c d -> checked_add a c,checked_add b d)
  | Sub(a,b) -> pair a b (fun a b c d -> max 0 (a-d),max 0 (b-c))
  | Mul(a,b) -> pair a b (fun a b c d -> checked_mul a c,checked_mul b d)
  | Div(a,Lit d) when d>0 -> Option.map (fun(a,b)->a/d,b/d) (interval binders a)
  | Mod(a,Lit d) when d>0 -> Option.map (fun _ -> 0,d-1) (interval binders a)
  | _ -> None

(* ── Symbolic extremes, binder by binder ────────────────────────────────────────────────

   A [term] bounds a wire expression over its enclosing loop binders: every value the
   expression takes while it runs lies in [tlo, thi].  [thi] may name fresh variables
   `rv_fpN`; each comes with an equation (t, h) in [eqs], meaning t + 1 = h.  Eliminating a
   binder v ∈ [lo, hi) bounds v below by lo (`Gexpr.extremes`) and above by a fresh t with
   t + 1 = hi: t is v's largest value, which exists exactly when the loop runs, so the
   bound speaks only of executions, where the empty loop needs no bound. *)
type term = { tlo : idx; thi : idx; eqs : (string * idx) list }

let fresh = ref 0
let fresh_name () = incr fresh; Printf.sprintf "rv_fp%d" !fresh
let is_fresh v = Qppm_parse.starts_with "rv_fp" v

(** Replace each fresh t by h − 1 (the bound `extremes` gives with no nonempty assumption). *)
let plain term =
  List.fold_left (fun e (t, h) -> fold (subst_idx [t, fold (Sub (h, Lit 1))] e)) term.thi
    (List.rev term.eqs)

let eliminate (v, lo, hi) term =
  let tied, free = List.partition (fun (_, h) -> mentions v h) term.eqs in
  let thi = List.fold_left (fun e (t, h) -> fold (subst_idx [t, fold (Sub (h, Lit 1))] e))
      term.thi (List.rev tied) in
  let tlo = if not (mentions v term.tlo) then Some term.tlo else
    Option.map (fun (l, _) -> fold l) (extremes ~v ~lo ~hi term.tlo) in
  let upper = if not (mentions v thi) then Some (thi, free) else
    let t = fresh_name () in
    Option.map (fun (_, h) -> fold h, free @ [t, hi])
      (extremes ~v ~lo ~hi:(Add (Var t, Lit 1)) thi) in
  match tlo, upper with
  | Some tlo, Some (thi, eqs) -> Some { tlo; thi; eqs }
  | _ -> None

(** Binders innermost first, as the compiler keeps them. *)
let eliminate_all binders term =
  try List.fold_left (fun t b -> Option.bind t (eliminate b)) (Some term) binders
  with Refused _ -> None

let term_of ~binders wire = eliminate_all binders { tlo = fold wire; thi = fold wire; eqs = [] }

(** Prove lhs <= rhs from the equations: t + 1 = h with h a variable n substitutes
    n := t + 1 everywhere (n ≥ 1 is what the equation says); any other h gives t := h − 1. *)
let discharge eqs lhs rhs =
  let rec go eqs lhs rhs = match eqs with
    | [] -> Nat_inequality.le lhs rhs
    | (t, h) :: rest ->
        let sub x e = fold (subst_idx [x] e) in
        match fold h with
        | Var n when not (is_fresh n) ->
            let s = (n, Add (Var t, Lit 1)) in
            go (List.map (fun (t', h') -> t', sub s h') rest) (sub s lhs) (sub s rhs)
        | h ->
            let s = (t, fold (Sub (h, Lit 1))) in
            go (List.map (fun (t', h') -> t', sub s h') rest) (sub s lhs) (sub s rhs) in
  try go eqs lhs rhs with Refused _ -> false

(** Does family [f] provably contain every value of [term]? *)
let inside f term =
  Nat_inequality.le f.lo term.tlo && discharge term.eqs (Add (term.thi, Lit 1)) f.hi

let family_of fs term = List.find_opt (fun f -> inside f term) fs

let pp_term term = Printf.sprintf "[%s, %s]" (pp term.tlo) (pp (plain term))

(** The operand map of family [f]: wire w ↦ (f, (w − LO) / k, (w − LO) mod k). *)
let place f wire =
  let local=fold(Sub(wire,f.lo)) in
  f.name,fold(Div(local,Lit f.code.k)),fold(Mod(local,Lit f.code.k))

let defaulted_wires = ref 0
let resolve ?(allow_default=false) fs ~binders wire =
  let integer_binders=List.map (fun(v,lo,hi)->v,(lo,hi)) binders in
  let range=interval integer_binders wire in
  let literal_hit=match range with
    | Some(lo,hi) -> List.find_opt (fun f -> match literal_range f with
        | Some(a,b) -> lo>=a && hi<b | None -> false) fs
    | None -> None in
  match literal_hit with
  | Some f -> place f wire
  | None when range<>None && is_literal fs ->
      bad "layout: wire expression %s crosses a family boundary or is out of range" (pp wire)
  | None ->
      match Option.bind (term_of ~binders wire) (family_of fs) with
      | Some f -> place f wire
      | None when range<>None ->
          bad "layout: wire expression %s crosses a family boundary or is out of range" (pp wire)
      | None ->
      (* Scratch FORMALRV_LAYOUT_DEFAULT_FAMILY=NAME: a wire whose interval cannot be
         established belongs to NAME. Sound only for inputs whose other families are
         addressed by literal wires (the pbc_qppm processor slots); counted.  R1 only:
         the pass chain never takes it ([allow_default] false). *)
      (match (if allow_default then Sys.getenv_opt "FORMALRV_LAYOUT_DEFAULT_FAMILY" else None) with
       | Some name -> (match List.find_opt (fun f -> f.name = name) fs with
           | Some f -> incr defaulted_wires; place f wire
           | None -> bad "layout: unknown default family %s" name)
       | None -> bad "layout: cannot establish a single code family for wire %s; use a fixed range or bounded loop" (pp wire))

let code_for fs ~ancilla family =
  if family="LogicalAncilla" then ancilla else
  match List.find_opt (fun f->f.name=family) fs with
  | Some f -> f.code | None -> bad "layout: unknown family %s" family
