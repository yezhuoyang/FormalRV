(* The intermediate languages of the staged .qec -> .sysprog compiler
   (docs/design/QEC_TO_SYS_PASSES.md, section 3).

   One program type serves VPC (after expansion), VSC (after system-call
   insertion) and ASC (after allocation).  Each later stage narrows it:
   - VPC has no Req/Rel/Route, and its ancilla qubits are named group elements;
   - VSC adds Req/Rel/Route;
   - ASC has no Def/IDef, no group qubit and no invented band: every ancilla is
     an index of the ancilla register and every record band is absolute.
   The narrowing is checked by `Sysc_check`, not by the type. *)

open Gexpr

(* Optimization `closed-spans`: an expression that is closed (literals, bounded sums with closed
   bounds, reads of the compiler's own listing tables) is its exact value.  The scheduler packs a
   call whose span is closed, and C6 compares closed ends and spans by their values. *)
let closed_spans = ref false

let closed_value (e : idx) : int option =
  match fold e with
  | Lit n -> Some n
  | e when !closed_spans -> (
      let cell x =
        match String.index_opt x '[' with
        | Some i when x.[String.length x - 1] = ']' -> (
            let t = String.sub x 0 i and k = int_of_string (String.sub x (i + 1) (String.length x - i - 2)) in
            match Hashtbl.find_opt Sys_ast.listing_tables t with
            | Some a when k >= 0 && k < Array.length a -> a.(k)
            | _ -> raise Not_found)
        | _ -> raise Not_found
      in
      try Some (idx_eval cell e) with Not_found | Failure _ | Invalid_argument _ -> None)
  | _ -> None

exception Refused of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

(* A check that the compiler makes of its own listing fails: either it cannot follow a size, or the listing is
   wrong. The refusal says what to try, and where to report it. *)
let own_check check fmt =
  Printf.ksprintf
    (fun found ->
      refuse
        "%s (found by %s, a check that the compiler makes of its own listing. Compile the program for one \
         size, with its loops written out; if that is refused too, the compiler is wrong: please report it \
         with the program at https://github.com/yezhuoyang/FormalRV/issues)"
        found check)
    fmt

(* The two classical registers of the listing. *)
type ckind = Syn | Rec

type qubit =
  | QD of idx (* data[e] *)
  | QG of string * idx (* element e of virtual group g *)
  | QA of idx (* ancilla[e], after allocation *)
  | QP of idx
(* ancilla[e] of an encoded block, addressed absolutely by a round
                            helper; the printer never shifts it by the helper's frame *)

type band =
  | BQ of ckind * idx * idx (* a .qec band [lo, lo + len), in the unit's .qec frame *)
  | BI of string * idx * idx (* elements [lo, lo + len) of invented record group g *)
  | BS of Qppm_ast.creg * idx (* one cell of the source record register *)
  | BA of ckind * idx * idx (* an absolute band [base, base + len), after allocation *)

(* What a quantum group is for.  Only the allocation discipline differs:
   - GPhys: fresh |0> qubits, requested by `request_ancilla` and released by this unit;
   - GWork: factory workspace, acquired by the `request_magic` that names it;
   - GFrame: address space handed to round-helper calls, which request and
     release their own qubits inside it; this unit never touches it directly. *)
type gkind = GPhys | GWork | GFrame

type op =
  | G1 of string * qubit (* H S Sdg X Z *)
  | G2 of string * qubit * qubit (* CNOT CZ CY; control, target *)
  | Meas of Sys_ast.basis * qubit * band (* one bit *)
  | Decode of idx * band list * string option
    (* rounds, the records it reads, and where the expansion states it the round helper whose
         calls wrote them, one call a round on one block *)
  | Frame of band list * (qubit * Sys_ast.paxis) list (* reads (a conjunction); sites *)
  | Parity of string * idx * idx * band list * band * idx
    (* binder, count, 0/1 mask, family bands (a conjunction), destination, bits read *)
  | Magic of int * qubit list * qubit list (* state kind, output block, workspace *)
  | Rotate of bool * idx * idx * idx * idx * (qubit * Sys_ast.paxis) list
    (* negative, exponent, magic, rounds, bits, axis *)
  | Req of string (* request a whole group (P4) *)
  | Rel of string (* release a whole group (P4) *)
  | Route of qubit list (* route before a two-qubit gate (P4) *)
  | ReqA of idx * idx * bool (* request ancilla[base, base + count) (P5); true: a maintained patch *)
  | RelA of idx * idx * bool (* release ancilla[base, base + count) (P5) *)
  | Premise of string * qubit list * band list
(* a paper's premise (docs/design/PREMISE_LAYER.md): its name, the qubits of the blocks it
         acts on (held for its declared latency) and the record bands it writes *)

type prog =
  | Skip
  | Op of op
  | Seq of prog * prog
  | For of string * idx * idx * prog
  | Guard of band list * prog
  | GuardNot of band list * prog (* the body runs when every band's parity is 0: an outcome-0 branch *)
  | Call of string * idx list
  | Cases of idx * (int * prog) list
    (* at most one alternative runs: the one whose literal equals the selector *)
  | Def of string * idx * gkind (* a quantum group of the given width *)
  | IDef of string * idx * ckind (* an invented record group of the given width *)

let seq a b = match (a, b) with Skip, x | x, Skip -> x | _ -> Seq (a, b)

(* The statements of a sequence, in order, in linear time and constant stack, whatever the
   shape of the sequence (a right-nested chain of hundreds of thousands of statements, as an
   encoder of a large code, overflowed the stack of the recursive walk). *)
let items (p : prog) : prog list =
  (* right to left: the right part first, the left part pending *)
  let rec go acc pending = function
    | Seq (a, b) -> go acc (a :: pending) b
    | Skip -> next acc pending
    | p -> next (p :: acc) pending
  and next acc = function [] -> acc | q :: rest -> go acc rest q in
  go [] [] p

let seq_all ps = List.fold_left seq Skip ps

(* The group a copy was made of.  A pass that copies a loop body renames the copy's groups by a
   suffix that starts with `#` (`Unit_rewrites.rename_groups`: `<g>#peelN`, `<g>#splitN`), since a
   group is defined once per unit; a name P2 invents is `<stem><n>` and holds no `#`.  What P2
   recorded of a group by its name (that it is an encoded block: `Expand_env.port_groups`) is
   read of a copy through this, or the copy would lose it. *)
let group_origin (g : string) : string =
  match String.index_opt g '#' with Some i -> String.sub g 0 i | None -> g

(* A compilation unit: a gadget or the program body. *)
type unit_ = {
  uname : string;
  uformals : string list (* scalar formals, in call order *);
  ubody : prog;
  uprogram : bool;
}

(* Traversal helpers *)

(* Sequences are left-nested and can hold tens of thousands of statements (an encoder
   of a large code): every traversal walks a sequence's statements iteratively. *)
(* Substitution of index variables in every expression of a program.  A loop binder
   (or a parity family binder) shadows the substitution of its own name. *)
let map_qubit (s : idx -> idx) : qubit -> qubit = function
  | QD e -> QD (s e)
  | QG (g, e) -> QG (g, s e)
  | QA e -> QA (s e)
  | QP e -> QP (s e)

let map_band (s : idx -> idx) : band -> band = function
  | BQ (k, lo, n) -> BQ (k, s lo, s n)
  | BI (g, lo, n) -> BI (g, s lo, s n)
  | BS (r, i) -> BS (r, s i)
  | BA (k, lo, n) -> BA (k, s lo, s n)

(** The bits of a band. *)
let band_len : band -> idx = function BQ (_, _, n) | BI (_, _, n) | BA (_, _, n) -> n | BS _ -> Lit 1

(** [o] with its qubits through [q], its bands through [b] and its other index expressions through [s]. *)
let map_op ~(s : idx -> idx) ~(q : qubit -> qubit) ~(b : band -> band) (o : op) : op =
  match o with
  | G1 (g, x) -> G1 (g, q x)
  | G2 (g, x, y) -> G2 (g, q x, q y)
  | Meas (bs, x, r) -> Meas (bs, q x, b r)
  | Decode (r, bs, h) -> Decode (s r, List.map b bs, h)
  | Frame (bs, sites) -> Frame (List.map b bs, List.map (fun (x, a) -> (q x, a)) sites)
  | Parity (v, n, mask, bs, d, bits) -> Parity (v, s n, s mask, List.map b bs, b d, s bits)
  | Magic (k, out, work) -> Magic (k, List.map q out, List.map q work)
  | Rotate (neg, e, mg, r, bits, sites) ->
      Rotate (neg, s e, s mg, s r, s bits, List.map (fun (x, a) -> (q x, a)) sites)
  | Req _ | Rel _ -> o
  | Route qs -> Route (List.map q qs)
  | ReqA (x, n, pt) -> ReqA (s x, s n, pt)
  | RelA (x, n, pt) -> RelA (s x, s n, pt)
  | Premise (name, qs, bs) -> Premise (name, List.map q qs, List.map b bs)

(** [p] with [f] applied to each body directly inside it: the statements of a sequence, the body of a loop or
    a guard, the arms of a dispatch. *)
let map_bodies (f : prog -> prog) (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map f (items p)))
  | For (v, lo, hi, body) -> For (v, lo, hi, f body)
  | Guard (bs, body) -> Guard (bs, f body)
  | GuardNot (bs, body) -> GuardNot (bs, f body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, f a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p

let rec map_idx_prog (s : idx -> idx) (p : prog) : prog =
  let b = map_band s in
  match p with
  | Skip -> Skip
  | Op o -> Op (map_op ~s ~q:(map_qubit s) ~b o)
  | Seq _ -> seq_all (List.rev (List.rev_map (map_idx_prog s) (items p)))
  | For (v, lo, hi, body) -> For (v, s lo, s hi, map_idx_prog s body)
  | Guard (bs, body) -> Guard (List.map b bs, map_idx_prog s body)
  | GuardNot (bs, body) -> GuardNot (List.map b bs, map_idx_prog s body)
  | Call (name, args) -> Call (name, List.map s args)
  | Cases (sel, arms) -> Cases (s sel, List.map (fun (j, a) -> (j, map_idx_prog s a)) arms)
  | Def (g, w, k) -> Def (g, s w, k)
  | IDef (g, w, k) -> IDef (g, s w, k)

let rec fold_prog (f : 'a -> prog -> 'a) (acc : 'a) (p : prog) : 'a =
  let acc = f acc p in
  match p with
  | Seq _ -> List.fold_left (fold_prog f) acc (items p)
  | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> fold_prog f acc b
  | Cases (_, alts) -> List.fold_left (fun acc (_, b) -> fold_prog f acc b) acc alts
  | Skip | Op _ | Call _ | Def _ | IDef _ -> acc

let ops_of (p : prog) : op list =
  List.rev (fold_prog (fun acc -> function Op o -> o :: acc | _ -> acc) [] p)

let op_qubits : op -> qubit list = function
  | G1 (_, q) -> [ q ]
  | G2 (_, a, b) -> [ a; b ]
  | Meas (_, q, _) -> [ q ]
  | Frame (_, sites) | Rotate (_, _, _, _, _, sites) -> List.map fst sites
  | Magic (_, out, work) -> out @ work
  | Route qs | Premise (_, qs, _) -> qs
  | Decode _ | Parity _ | Req _ | Rel _ | ReqA _ | RelA _ -> []

let op_reads : op -> band list = function
  | Decode (_, bs, _) | Frame (bs, _) -> bs
  | Parity (_, _, _, bs, _, _) -> bs
  | _ -> []

let op_writes : op -> band list = function
  | Meas (_, _, outcome) -> [ outcome ]
  | Parity (_, _, _, _, written, _) -> [ written ]
  | Premise (_, _, written) -> written
  | _ -> []

let group_of = function QG (g, _) -> Some g | QD _ | QA _ | QP _ -> None

(* Printing (diagnostics and stage dumps) *)

let ckind_pretty = function Syn -> "syndrome" | Rec -> "c"

let qubit_pretty = function
  | QD e -> Printf.sprintf "data[%s]" (pp e)
  | QG (g, e) -> Printf.sprintf "%s[%s]" g (pp e)
  | QA e -> Printf.sprintf "ancilla[%s]" (pp e)
  | QP e -> Printf.sprintf "ancilla[%s]" (pp e)

let band_pretty = function
  | BQ (k, lo, len) -> Printf.sprintf "%s.qec[%s +%s]" (ckind_pretty k) (pp lo) (pp len)
  | BI (g, lo, len) -> Printf.sprintf "%s[%s +%s]" g (pp lo) (pp len)
  | BS (r, i) -> Printf.sprintf "source %s[%s]" (Qppm_ast.creg_pretty r) (pp i)
  | BA (k, lo, len) -> Printf.sprintf "%s[%s +%s]" (ckind_pretty k) (pp lo) (pp len)

let bands_pretty bs = String.concat ", " (List.map band_pretty bs)

let sites_pretty sites =
  String.concat ", " (List.map (fun (q, a) -> Sys_ast.paxis_pretty a ^ " " ^ qubit_pretty q) sites)

let op_pretty = function
  | G1 (g, q) -> Printf.sprintf "%s %s" g (qubit_pretty q)
  | G2 (g, a, b) -> Printf.sprintf "%s %s, %s" g (qubit_pretty a) (qubit_pretty b)
  | Meas (b, q, r) ->
      Printf.sprintf "measure %s %s -> %s"
        (match b with Sys_ast.BX -> "X" | Sys_ast.BZ -> "Z")
        (qubit_pretty q) (band_pretty r)
  | Decode (r, bs, h) ->
      Printf.sprintf "decode rounds=%s %s%s" (pp r) (bands_pretty bs)
        (match h with Some h -> " rounds-of=" ^ h | None -> "")
  | Frame (bs, sites) -> Printf.sprintf "frame [%s] %s" (bands_pretty bs) (sites_pretty sites)
  | Parity (v, n, m, bs, d, bits) ->
      Printf.sprintf "parity %s<%s mask=%s [%s] -> %s bits=%s" v (pp n) (pp m) (bands_pretty bs)
        (band_pretty d) (pp bits)
  | Magic (k, out, work) ->
      Printf.sprintf "magic %s -> %s with %s" (Sys_ast.magic_state_pretty k)
        (String.concat "," (List.map qubit_pretty out))
        (String.concat "," (List.map qubit_pretty work))
  | Rotate (neg, e, m, r, bits, sites) ->
      Printf.sprintf "rotate %spi/2^%s magic=%s rounds=%s bits=%s %s"
        (if neg then "-" else "")
        (pp e) (pp m) (pp r) (pp bits) (sites_pretty sites)
  | Req g -> "request " ^ g
  | Rel g -> "release " ^ g
  | Route qs -> "route " ^ String.concat ", " (List.map qubit_pretty qs)
  | ReqA (b, n, p) -> Printf.sprintf "request ancilla[%s +%s]%s" (pp b) (pp n) (if p then " patch" else "")
  | RelA (b, n, p) -> Printf.sprintf "release ancilla[%s +%s]%s" (pp b) (pp n) (if p then " patch" else "")
  | Premise (name, qs, bs) ->
      Printf.sprintf "premise %s %d qubits -> %s" name (List.length qs) (bands_pretty bs)

let rec prog_lines (indent : string) (p : prog) : string list =
  match p with
  | Skip -> []
  | Op o -> [ indent ^ op_pretty o ]
  | Seq (a, b) -> prog_lines indent a @ prog_lines indent b
  | For (v, lo, hi, b) ->
      (indent ^ Printf.sprintf "for %s <= %s < %s:" (pp lo) v (pp hi)) :: prog_lines (indent ^ "  ") b
  | Guard (bs, b) -> (indent ^ "when " ^ bands_pretty bs ^ ":") :: prog_lines (indent ^ "  ") b
  | GuardNot (bs, b) ->
      (indent ^ "when " ^ String.concat ", " (List.map (fun x -> "\xc2\xac" ^ band_pretty x) bs) ^ ":")
      :: prog_lines (indent ^ "  ") b
  | Cases (s, alts) ->
      (indent ^ Printf.sprintf "case %s:" (pp s))
      :: List.concat_map
           (fun (j, b) -> (indent ^ Printf.sprintf "  %d:" j) :: prog_lines (indent ^ "    ") b)
           alts
  | Call (n, args) -> [ indent ^ Printf.sprintf "call %s(%s)" n (String.concat ", " (List.map pp args)) ]
  | Def (g, w, k) ->
      [
        indent
        ^ Printf.sprintf "group %s[%s]%s" g (pp w)
            (match k with GPhys -> "" | GWork -> " workspace" | GFrame -> " frame");
      ]
  | IDef (g, w, k) -> [ indent ^ Printf.sprintf "records %s %s[%s]" (ckind_pretty k) g (pp w) ]

let unit_pretty (u : unit_) : string =
  String.concat "\n"
    (Printf.sprintf "%s %s(%s):"
       (if u.uprogram then "program" else "gadget")
       u.uname (String.concat ", " u.uformals)
    :: prog_lines "  " u.ubody)

(* The variables an index mentions (table names excluded), without repetition.
   Indices printed by the upper layers are shared DAGs whose tree size can be
   exponential, so shared nodes are visited once (physical identity). *)
module PhysNode = Hashtbl.Make (struct
  type t = idx

  let equal = ( == )
  let hash = Hashtbl.hash
end)

(* by identity with bounded chains (Gexpr.BoundedIndexMemo): `PhysNode` hashes by `Hashtbl.hash`, and
   the similar clocks of a large unit's P6 kept one growing chain (IonQ) *)
let vars_memo : string list Gexpr.BoundedIndexMemo.t = Gexpr.BoundedIndexMemo.create 4096
let vars_added = ref 0 (* entries since it was emptied: at most 500,000 *)
let union_vars a b = List.fold_left (fun acc x -> if List.mem x acc then acc else x :: acc) a b

(* An index of at most `vars_budget` nodes (most are: a time, an address) is read directly, the same
   list the memo below builds: the memo's key is a bounded structural hash, so indices alike near
   their root share a bucket, and one probe scanned chains of thousands (the CainXu2026 unary unit's
   dependence check spent 32 s finding loop variables in times and addresses). *)
let vars_budget = 64

exception Too_large

let small_vars (e : idx) : string list =
  let budget = ref vars_budget in
  let rec go (e : idx) =
    match e with
    | Lit _ -> []
    | Var v -> [ v ]
    | _ -> (
        decr budget;
        if !budget < 0 then raise_notrace Too_large;
        match e with
        | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
            union_vars (go a) (go b)
        | Arr (_, a) | TableMax (_, a) -> go a
        | IfLt (a, b, c, d) -> union_vars (union_vars (go a) (go b)) (union_vars (go c) (go d))
        | RecBand (a, b, c) -> union_vars (union_vars (go a) (go b)) (go c)
        | Sum (v, a, b) -> union_vars (go a) (List.filter (fun x -> x <> v) (go b))
        | Lit _ | Var _ -> [])
  in
  go e

let rec expr_vars (e : idx) : string list =
  match e with
  | Lit _ -> []
  | Var v -> [ v ]
  | _ -> (
      match small_vars e with
      | vs -> vs
      | exception Too_large -> (
          match Gexpr.BoundedIndexMemo.find_opt vars_memo e with
          | Some vs -> vs
          | None ->
              let union = union_vars in
              let vs =
                match e with
                | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
                    union (expr_vars a) (expr_vars b)
                | Arr (_, a) | TableMax (_, a) -> expr_vars a
                | IfLt (a, b, c, d) ->
                    union (union (expr_vars a) (expr_vars b)) (union (expr_vars c) (expr_vars d))
                | RecBand (a, b, c) -> union (union (expr_vars a) (expr_vars b)) (expr_vars c)
                | Sum (v, a, b) -> union (expr_vars a) (List.filter (fun x -> x <> v) (expr_vars b))
                | Lit _ | Var _ -> []
              in
              if !vars_added >= 500_000 then begin
                Hashtbl.reset vars_memo;
                vars_added := 0
              end;
              incr vars_added;
              Gexpr.BoundedIndexMemo.add vars_memo e vs;
              vs))

(* Replace every presence `1 - (1 - e)` whose `e` mentions `v`, in a monotone position
   (under sums and products only), by 1: an upper bound of a width or span, which is a
   sum of products of nonnegative quantities. *)
(* Shared nodes are rewritten once (physical identity), so the result keeps the
   input's sharing. *)
let presence_rewrite (hit : idx -> bool) (e : idx) : idx =
  let memo = PhysNode.create 256 in
  let rec go e =
    match e with
    | Lit _ | Var _ -> e
    | _ -> (
        match PhysNode.find_opt memo e with
        | Some r -> r
        | None ->
            let r =
              match e with
              | Sub (Lit 1, Sub (Lit 1, _)) when hit e -> Lit 1
              | Add (a, b) ->
                  let a' = go a and b' = go b in
                  if a' == a && b' == b then e else Add (a', b')
              | Mul (a, b) ->
                  let a' = go a and b' = go b in
                  if a' == a && b' == b then e else Mul (a', b')
              (* division by a positive literal is monotone in its numerator, and a
                 truncated subtraction in its minuend (never rewrite the subtrahend) *)
              | Div (a, (Lit k as d)) when k > 0 ->
                  let a' = go a in
                  if a' == a then e else Div (a', d)
              | Sub (a, b) ->
                  let a' = go a in
                  if a' == a then e else Sub (a', b)
              | e -> e
            in
            PhysNode.replace memo e r;
            r)
  in
  go e

(* Every presence `1 - (1 - e)` in a monotone position (under sums, products,
   division by a positive literal and the minuend of a subtraction), bounded by 1. *)
let bound_all_presence (e : idx) : idx = presence_rewrite (fun _ -> true) e

(* A literal upper bound of a natural expression, when a simple one exists: presences are
   at most 1, `x % m` at most m - 1, `a - b` at most a. *)
let rec upper (e : idx) : int option =
  match e with
  | Lit n -> Some n
  | Sub (Lit 1, Sub (Lit 1, _)) -> Some 1
  | Mod (_, Lit m) when m > 0 -> Some (m - 1)
  | Sub (a, _) -> upper a
  | Add (a, b) -> ( match (upper a, upper b) with Some x, Some y -> Some (x + y) | _ -> None)
  | Mul (a, b) -> ( match (upper a, upper b) with Some x, Some y -> Some (x * y) | _ -> None)
  | Div (a, Lit k) when k > 0 -> Option.map (fun x -> x / k) (upper a)
  | _ -> None

(* A loop over [lo, hi) runs at most one trip. *)
let at_most_one (lo : idx) (hi : idx) : bool =
  match upper (fold (Sub (hi, lo))) with Some k -> k <= 1 | None -> false

(* Stage timing (SYSC_PROFILE=1), available below the driver. *)
let timed_hook (name : string) (f : unit -> 'a) : 'a =
  if Sys.getenv_opt "SYSC_PROFILE" <> Some "1" then f ()
  else begin
    let t0 = Unix.gettimeofday () in
    let r = f () in
    Printf.eprintf "[sysc]   %-20s %8.2f s  heap %d MB\n%!" name
      (Unix.gettimeofday () -. t0)
      ((Gc.quick_stat ()).Gc.heap_words * (Sys.word_size / 8) / 1048576);
    r
  end

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  Hashtbl.reset vars_memo;
  vars_added := 0;
  closed_spans := false
