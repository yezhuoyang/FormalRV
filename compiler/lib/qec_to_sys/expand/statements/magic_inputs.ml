(* P2 expand, `magic_in |K> -> LogicalAncilla[lo, hi)` (prefetch-magic; syntax and admission, `Qec_magic_in`): the
   callee's clause blocks hold a state its caller delivered.

   In the .qec they are the callee's own frame blocks; here every `alloc LogicalAncilla` is a fresh group of its own
   unit, so the clause blocks are the caller's group:
   - the callee gets one address formal per clause, `rv_magicin<i>`, appended to its formals; its clause blocks are
     the absolute ancilla qubits QP(rv_magicin<i> + j*n + q) (the pseudo-group `@rv_magicin<i>` while the body
     expands, rewritten at the end of the unit);
   - a call appends, per clause, the address of the caller's group holding LogicalAncilla[base + lo] (base = the
     call's `rv_logicalancillabase` argument), every block of the band checked to lie contiguously in that group.
     The address names the group's base variable, so P4 keeps the caller's group live across the call and releases
     it after (`Sysc_syscall.groups_used` reads call arguments). *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands

type clause = Qec_ast.magic_kind * Qec_ast.band

(** The gadgets with clauses. *)
let clauses : (string, clause list) Hashtbl.t = Hashtbl.create 8

let clauses_of (gadget : string) : clause list = Option.value ~default:[] (Hashtbl.find_opt clauses gadget)

(** The clauses of a file's gadgets, in place of the last file's. *)
let note_gadgets (gadgets : Qec_ast.gadget list) : unit =
  Hashtbl.reset clauses;
  List.iter
    (fun (g : Qec_ast.gadget) ->
      if g.Qec_ast.gmagic_in <> [] then Hashtbl.replace clauses g.Qec_ast.gname g.Qec_ast.gmagic_in)
    gadgets

let formal (i : int) : string = "rv_magicin" ^ string_of_int i

(** The address formals of a gadget. *)
let formals_of (gadget : string) : string list = List.mapi (fun i _ -> formal i) (clauses_of gadget)

(* the pseudo-group of a clause's blocks, and the address of its qubit at an offset *)
let group (i : int) : string = "@" ^ formal i
let is_group (g : string) : bool = String.length g > 1 && g.[0] = '@'

let address (g : string) (offset : idx) : idx =
  fold (Add (Var (String.sub g 1 (String.length g - 1)), offset))

(** The callee's clause blocks: ports of the pseudo-groups. *)
let enter (e : env) (gadget : string) : unit =
  List.iteri
    (fun i ((_, b) : clause) ->
      match fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) with
      | Lit count -> Logical_ports.hold e ~lo:b.Qec_ast.lo ~count ~n:(n_of e) (group i)
      | w -> refuse "%s: a `magic_in` band of symbolic width %s" gadget (pp w))
    (clauses_of gadget)

(* QG("@rv_magicin<i>", o) -> QP(rv_magicin<i> + o), everywhere in a unit body *)
let rec absolute_qubits (p : prog) : prog =
  let q = function QG (g, o) when is_group g -> QP (address g o) | x -> x in
  let op = function
    | G1 (g, x) -> G1 (g, q x)
    | G2 (g, x, y) -> G2 (g, q x, q y)
    | Meas (bs, x, r) -> Meas (bs, q x, r)
    | Frame (bs, sites) -> Frame (bs, List.map (fun (x, a) -> (q x, a)) sites)
    | Magic (k, out, work) -> Magic (k, List.map q out, List.map q work)
    | Rotate (neg, ex, mg, r, bits, sites) ->
        Rotate (neg, ex, mg, r, bits, List.map (fun (x, a) -> (q x, a)) sites)
    | Route qs -> Route (List.map q qs)
    | Premise (n, qs, bs) -> Premise (n, List.map q qs, bs)
    | o -> o
  in
  match p with
  | Op o -> Op (op o)
  | Seq _ -> seq_all (List.map absolute_qubits (items p))
  | For (v, lo, hi, b) -> For (v, lo, hi, absolute_qubits b)
  | Guard (bs, b) -> Guard (bs, absolute_qubits b)
  | GuardNot (bs, b) -> GuardNot (bs, absolute_qubits b)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, b) -> (j, absolute_qubits b)) arms)
  | Skip | Call _ | Def _ | IDef _ -> p

(** A gadget's expanded body with the clause blocks' qubits absolute, and their base address (passed to the
    round helpers) the address formal. *)
let leave (gadget : string) (body : prog) : prog =
  match clauses_of gadget with
  | [] -> body
  | clauses ->
      let subs = List.mapi (fun i _ -> (base_var (group i), Var (formal i))) clauses in
      Sysc_ir.map_idx_prog (fun x -> fold (subst_idx subs x)) (absolute_qubits body)

(** The address arguments of a call of a gadget with clauses. *)
let arguments (e : env) (gadget : string) (bindings : (string * idx) list) : idx list =
  match clauses_of gadget with
  | [] -> []
  | clauses ->
      let base =
        match List.assoc_opt Qec_shift.lanc_base_formal bindings with
        | Some b -> b
        | None -> refuse "call `%s`: no `%s` argument for its `magic_in`" gadget Qec_shift.lanc_base_formal
      in
      let n = n_of e in
      List.mapi
        (fun i ((_, b) : clause) ->
          let w =
            match fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) with
            | Lit w -> w
            | w -> refuse "call `%s`: a `magic_in` band of symbolic width %s" gadget (pp w)
          in
          let first = fold (Add (base, b.Qec_ast.lo)) in
          let g, off = port_of e first in
          for j = 1 to w - 1 do
            let g', off' = port_of e (fold (Add (first, Lit j))) in
            if g' <> g || not (Polynomial_forms.equal off' (fold (Add (off, Lit (j * n))))) then
              refuse
                "call `%s`: `magic_in` clause %d: LogicalAncilla[%s] does not continue LogicalAncilla[%s] in \
                 one group"
                gadget i
                (pp (fold (Add (first, Lit j))))
                (pp first)
          done;
          if is_group g then address g off else fold (Add (Var (base_var g), off)))
        clauses

let reset () = Hashtbl.reset clauses
