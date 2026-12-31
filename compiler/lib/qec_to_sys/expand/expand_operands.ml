(* P2 expand, operands: the block, the row and the presence of a factor and of a member of a family. *)

open Gexpr
open Sysc_ir
open Expand_env

(* Operand resolution *)

let anc_group (e : env) (b : Qec_ast.band) : string * idx =
  match List.assoc_opt (key "ancilla" b.Qec_ast.lo) e.anc with
  | Some (g, off, cap) ->
      (match (fold (width_of b), fold cap) with
      | Lit u, Lit c when u > c ->
          refuse "ancilla band [%s,%s) exceeds its allocation (%d > %d)" (pp b.lo) (pp b.hi) u c
      | _ -> ());
      (g, off)
  | None -> refuse "ancilla band [%s,%s) has no allocation in unit `%s`" (pp b.lo) (pp b.hi) e.unit_name

(* A block named exactly as an allocation of the scope names it, or else (the blocks [patch .. last], last = patch
   by default) an index inside an allocation of an enclosing scope, found by interval bounds over the literal
   ranges of the enclosing loops: the allocations in scope are walked newest first; one that provably misses the
   blocks is passed over, the first that may meet them must be literal and contain them all, and no literal block
   among them may be named by another group (a newer allocation, a `magic_in` clause). The block is at offset
   (patch - lo) * n of that group. This is the surgery-windows pass's hoisted ports: a trip names
   `LogicalAncilla[w v + c]` of a band allocated once before its loop (the exact form alone refuses it). *)
let port_of ?last (e : env) (patch : idx) : string * idx =
  let n_of e g = match Hashtbl.find_opt port_group_n g with Some n -> n | None -> n_of e in
  match List.assoc_opt (key "LogicalAncilla" patch) e.port with
  | Some x -> x
  | None -> (
      (* a block inside an allocation of symbolic width (`transversal-ghz`'s copies): the latest such
         allocation that provably starts at or before it; the VM checks the group's bounds *)
      let in_symbolic () =
        List.find_map
          (fun (lo, w, g) ->
            let at_or_after =
              let sl, cl = Linear_terms.split lo and sp, cp = Linear_terms.split patch in
              let tl = Linear_terms.sig_terms sl and tp = Linear_terms.sig_terms sp in
              cp >= cl
              && List.for_all (fun (_, k) -> k >= 0) tp
              && List.for_all (fun (v, k) -> Option.value ~default:0 (List.assoc_opt v tp) >= k) tl
            in
            if w < 0 && at_or_after then Some (g, fold (Mul (Sub (patch, lo), Lit (n_of e g)))) else None)
          e.port_bands
      in
      let no () =
        match in_symbolic () with
        | Some _ -> raise Exit
        | None -> refuse "LogicalAncilla[%s] has no allocation in unit `%s`" (pp patch) e.unit_name
      in
      try
        let ib = List.map (fun (v, lo, hi) -> (v, (lo, hi))) e.loops in
        let range x = Code_layout.interval ib (fold x) in
        let last = match last with Some l -> l | None -> patch in
        match (range patch, range last) with
        | Some (a, _), Some (_, b) when a <= b -> (
            let rec find = function
              | [] -> None
              | (lo, w, _) :: rest when w < 0 -> (
                  (* an allocation of symbolic width: passed over only when it provably starts after the blocks *)
                  match range lo with
                  | Some (l0, _) when l0 > b -> find rest
                  | _ -> None)
              | (lo, w, g) :: rest -> (
                  match (range lo, range (Add (lo, Lit (w - 1)))) with
                  | Some (l0, _), Some (_, l1) when l1 < a || l0 > b -> find rest
                  | _ -> ( match fold lo with Lit l when l <= a && b < l + w -> Some (lo, g) | _ -> None))
            in
            match find e.port_bands with
            | None -> no ()
            | Some (lo, g) ->
                let literal_key k =
                  match String.index_opt k '|' with
                  | Some i -> int_of_string_opt (String.sub k (i + 1) (String.length k - i - 1))
                  | None -> None
                in
                if
                  List.exists
                    (fun (k, (g', _)) ->
                      g' <> g && match literal_key k with Some n -> a <= n && n <= b | None -> false)
                    e.port
                then no ()
                else (g, fold (Mul (Sub (patch, lo), Lit (n_of e g)))))
        | _ -> no ()
      with Exit -> Option.get (in_symbolic ()))

let is_port (f : Qec_ast.lfactor) = Qec_ast.is_lanc f.Qec_ast.lfam

let check_family (e : env) (f : Qec_ast.lfactor) =
  (match e.families with
  | None ->
      if (not (is_port f)) && f.Qec_ast.lfam <> e.data_family then
        refuse "factor family `%s` is neither the data family `%s` nor LogicalAncilla" f.lfam e.data_family
  | Some fs ->
      if not (List.exists (fun (x : Qec_families.family) -> x.Qec_families.name = f.Qec_ast.lfam) fs) then
        refuse "factor family `%s` is not a declared family of `%s`" f.Qec_ast.lfam e.unit_name);
  if f.Qec_ast.lsel <> None then refuse "a record-selected factor is not lowered to the system level"

(* Multi-code: the data address of a data factor's block, its family's base plus the patch times
   its code's block size (Qec_families.base). *)
let family_address (e : env) (f : Qec_ast.lfactor) : idx =
  match e.families with
  | Some fs -> ( try Qec_families.base fs f with Qec_families.Invalid m -> refuse "%s" m)
  | None -> fold (Mul (f.Qec_ast.patch, Lit (n_of e)))

(* The physical qubit i of the block a factor names; i may be symbolic (a loop over the block). *)
let block_qubit_at (e : env) (f : Qec_ast.lfactor) (i : idx) : qubit =
  check_family e f;
  if is_port f then
    let g, off = port_of e f.Qec_ast.patch in
    QG (g, fold (Add (off, i)))
  else if e.families <> None then QD (fold (Add (family_address e f, i)))
  else QD (fold (Add (Mul (f.Qec_ast.patch, Lit (n_of e)), i)))

let block_qubit (e : env) (f : Qec_ast.lfactor) (i : int) : qubit = block_qubit_at e f (Lit i)

(* The base address of a factor's block, as a helper-call argument. *)
let block_base (e : env) (f : Qec_ast.lfactor) : idx =
  check_family e f;
  if is_port f then
    let g, off = port_of e f.Qec_ast.patch in
    fold (Add (Var (base_var g), off))
  else if e.families <> None then family_address e f
  else fold (Mul (f.Qec_ast.patch, Lit (n_of e)))

let paxis_of = function Code.PX -> Sys_ast.PaX | Code.PY -> Sys_ast.PaY | Code.PZ -> Sys_ast.PaZ
let ctrl_gate = function Code.PX -> "CNOT" | Code.PY -> "CY" | Code.PZ -> "CZ"

(* The declared signed row of a factor at a literal logical index; Y is the
   Hermitian i X Z, folded into one signed row. *)
let factor_row_of (code : Code.block) (kind : Qppm_ast.pkind) (j : int) : Code.oper =
  if j < 0 || j >= code.Code.k then
    refuse "logical index %d is outside code `%s` (k=%d)" j code.Code.name code.Code.k;
  let row k =
    match Code.logical_row code k j with
    | Some r -> r
    | None ->
        refuse "code `%s` declares no %s representative for logical %d" code.Code.name (Code.pauli_pretty k) j
  in
  match kind with
  | Qppm_ast.X -> row Code.PX
  | Qppm_ast.Z -> row Code.PZ
  | Qppm_ast.Y -> (
      let a = row Code.PX and b = row Code.PZ in
      let phase = ref ((if a.Code.negative then 2 else 0) + (if b.Code.negative then 2 else 0) + 1) in
      let mul p q =
        match (p, q) with
        | Code.PX, Code.PZ -> (Some Code.PY, 3)
        | Code.PZ, Code.PX -> (Some Code.PY, 1)
        | Code.PX, Code.PY -> (Some Code.PZ, 1)
        | Code.PY, Code.PX -> (Some Code.PZ, 3)
        | Code.PY, Code.PZ -> (Some Code.PX, 1)
        | Code.PZ, Code.PY -> (Some Code.PX, 3)
        | _ -> (None, 0)
      in
      let first =
        List.filter_map
          (fun (q, p) ->
            match Code.letter_at b q with
            | None -> Some (q, p)
            | Some p' ->
                let r, k = mul p p' in
                phase := !phase + k;
                Option.map (fun r -> (q, r)) r)
          a.Code.sites
      in
      let rest = List.filter (fun (q, _) -> Code.letter_at a q = None) b.Code.sites in
      match !phase mod 4 with
      | 0 -> { Code.negative = false; sites = first @ rest }
      | 2 -> { Code.negative = true; sites = first @ rest }
      | _ -> refuse "logical Y of code `%s` at index %d is not Hermitian" code.Code.name j)

(* `factor_row_of`, kept by code (the block itself, not its name), kind and index.  A row is a
   function of those three only, and it is asked for every logical index of the code by each
   helper that spells a ladder or a frame out, by the dispatch limit, and by `fan_width` at every
   merge; reading one walks the code's representatives up to the index, and a Y row looks each
   site of X up in Z.  On a code of k logical qubits and row weight w that is k*(k + w^2) steps a
   pass over the indices (CainXu2026's LP24: unkept, three of its rotation gadgets spend two thirds
   of their expansion there).  A refusal is not kept.  `kept_widths`: `fan_width` by kind and cap. *)
type code_rows = {
  kept_rows : (Qppm_ast.pkind * int, Code.oper) Hashtbl.t;
  kept_widths : (Qppm_ast.pkind * int, int) Hashtbl.t;
}

let code_rows : (Code.block * code_rows) list ref = ref []

(* (at most 64 blocks are kept: a caller that built a new block at every call would otherwise
   grow the list; beyond them a row is computed anew) *)
let rows_of (code : Code.block) : code_rows option =
  match List.find_opt (fun (c, _) -> c == code) !code_rows with
  | Some (_, t) -> Some t
  | None ->
      if List.length !code_rows >= 64 then None
      else begin
        let t = { kept_rows = Hashtbl.create 64; kept_widths = Hashtbl.create 4 } in
        code_rows := (code, t) :: !code_rows;
        Some t
      end

let factor_row (code : Code.block) (kind : Qppm_ast.pkind) (j : int) : Code.oper =
  match rows_of code with
  | None -> factor_row_of code kind j
  | Some t -> (
      match Hashtbl.find_opt t.kept_rows (kind, j) with
      | Some r -> r
      | None ->
          let r = factor_row_of code kind j in
          Hashtbl.replace t.kept_rows (kind, j) r;
          r)

(* The literal cases of a factor's logical index, each with its 0/1 presence.

   A symbolic index is dispatched inline: one guarded copy of the statement per
   declared representative.  That is linear in the code's total representative
   weight per statement, so it is refused above `dispatch_limit` sites: such a
   program needs a listing form that names a representative by its index (the
   .sysprog has none), not a listing that spells every one out at every use. *)
let dispatch_limit = 65536

let factor_cases (e : env) (f : Qec_ast.lfactor) : (idx * int) list =
  let code = factor_code e f in
  match fold f.Qec_ast.logical with
  | Lit j -> [ (Lit 1, j) ]
  | l ->
      let sites =
        List.fold_left
          (fun acc j -> acc + List.length (factor_row code f.Qec_ast.lkind j).Code.sites)
          0 (List.init code.Code.k Fun.id)
      in
      if sites > dispatch_limit then
        refuse
          "`%s`: the symbolic logical index `%s` of a %s factor ranges over the %d representatives of code \
           `%s`; dispatching it inline would spell out %d sites in one statement (limit %d).  The .sysprog \
           has no form that names a representative by its index"
          e.unit_name (pp l)
          (Qppm_ast.pkind_pretty f.Qec_ast.lkind)
          code.Code.k code.Code.name sites dispatch_limit;
      List.init code.Code.k (fun j -> (fold (Qec_ast.idx_equal l (Lit j)), j))

(* Run `body` only when the 0/1 presence is 1: a zero-or-one-trip loop. *)
let when_present (e : env) (present : idx) (body : prog) : prog =
  match fold present with
  | Lit 0 -> Skip
  | Lit 1 -> body
  | p -> if body = Skip then Skip else For (fresh e "rv_case", Lit 0, p, body)

(* A member's presence in a family merge.  A compile-time mask is a 0/1 index expression
   (`when_present`).  With `mask=input` (fan.finput) the
   selection bit is a host input read at run time: member v of an execution reads its own source
   cell `fsrc + (v - flo)` (R1's source frame `rv_srcbase` makes the cells single-assignment over
   the program), so the member runs under a guard on that cell.  The mask expression (a table
   read) then says only which cells exist; its value at the point is not used. *)
let member_present (e : env) (fn : Qec_ast.fan) (at : idx) (body : prog) : prog =
  match fn.Qec_ast.frec with
  (* `mask=record` (`record-fanout`): the bit is a record of this unit, decoded before the merge *)
  | Some base ->
      if body = Skip then Skip
      else Guard ([ BQ (Rec, fold (Add (base, Sub (at, fn.Qec_ast.flo))), Lit 1) ], body)
  | None ->
      if fn.Qec_ast.finput then
        match fn.Qec_ast.fsrc with
        | None -> refuse "%s: a `mask=input` family names no source cell" e.unit_name
        | Some base ->
            if body = Skip then Skip
            else Guard ([ BS (Qppm_ast.C, fold (Add (base, Sub (at, fn.Qec_ast.flo)))) ], body)
      else when_present e (fold (subst_idx [ (fn.Qec_ast.fbinder, at) ] fn.Qec_ast.fmask)) body

(* A member's own rounds in a family merge's extraction.  A `mask=record` member keeps them whichever way its bit
   reads: only its contact with the merge is selected, and a block not selected is a block like any other. *)
let member_rounds (e : env) (fn : Qec_ast.fan) (at : idx) (body : prog) : prog =
  if fn.Qec_ast.frec <> None then body else member_present e fn at body

(* What a member weighs in a demand that counts members: its mask, or 1 for an input mask (a
   guard is charged as taken). *)
let member_weight (fn : Qec_ast.fan) : idx = if fn.Qec_ast.finput then Lit 1 else fn.Qec_ast.fmask

let factor_sites (e : env) (f : Qec_ast.lfactor) (j : int) : (qubit * Code.pauli) list =
  List.map (fun (q, p) -> (block_qubit e f q, p)) (factor_row (factor_code e f) f.Qec_ast.lkind j).Code.sites

let reset () = code_rows := []
