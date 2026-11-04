(* P2 expand: each .qec statement becomes one template instance over virtual
   qubits (design section 4.2).  No index of the ancilla register, no time and
   no system call is chosen here.

   Physical data qubits are `data[block * n + i]` for the single declared code.
   Every other physical qubit belongs to a named group:
   - a `.qec` `alloc ancilla[..)` or `alloc LogicalAncilla[..)` is a GPhys group;
   - an extraction's `using ancilla[..)` band, and the workspace of every
     re-encoding, is a GFrame group: address space handed to the round helper,
     which requests and releases its own check ancillas inside it;
   - a factory workspace is a GWork group.
   A group's base address, needed only as a call argument, is the variable
   `base_var g`, which P5 substitutes.

   Records keep their `.qec` band in the unit's `.qec` frame (BQ).  Records the
   `.qec` does not declare (split outcomes, re-encoding syndromes, reset bits)
   are invented record groups (IDef/BI). *)

open Gexpr
open Sysc_ir

let base_var (g : string) : string = "rv_base_" ^ g
let base_prefix = "rv_base_"
let is_base_var (v : string) =
  String.length v > String.length base_prefix
  && String.sub v 0 (String.length base_prefix) = base_prefix
let group_of_base_var (v : string) =
  String.sub v (String.length base_prefix) (String.length v - String.length base_prefix)

(* The .qec frame formals keep their meaning and change their name, so the
   printer's implicit frame shifting (Sys_ast.gadget_body_for_export) never
   applies to a staged listing: every offset is explicit in the text. *)
let qec_syn_frame = "rv_qsyn"
let qec_rec_frame = "rv_qrec"
let rename_formal = function
  | f when f = Qec_ast.syn_base_formal -> qec_syn_frame
  | f when f = Qec_ast.rec_base_formal -> qec_rec_frame
  | f -> f

(* The round helpers keep R2's names and signature, so existing system
   specifications and both VMs treat them as the same gadgets. *)
let round_data = "surfaceRound"
let round_port = "surfaceRoundLogicalAncilla"
let has_prefix p n = String.length n >= String.length p && String.sub n 0 (String.length p) = p
(* A check phase's round helper (YOKED_COLD_STORAGE_PROPOSAL.md, P1) is the round helper's name,
   `__` and the phase name: one round of exactly that phase's checks, with the same signature.
   `Sys_ast.extraction_role` already reads `surfaceRound__*` as an extraction call. *)
let phase_sep = "__"

(* A multi-code file (P2-sys): every declared code, by name.  Empty for a single-code file, whose
   helper names are unchanged.  In a multi-code file every compiler helper that depends on a code
   carries it: `surfaceRound__<Code>`, `surfaceRound__<Code>__<phase>`,
   `surfaceRoundLogicalAncilla__<Code>[__<phase>]`, `logicalLadder<K>[LogicalAncilla]__<Code>`,
   `logicalFrame<K>[LogicalAncilla]_<reads>__<Code>`.  A code name has no `__` (Sysc_admit), so
   the code is the first `__`-field after the helper's stem and the last of a representative
   helper's name.  R2's `surfaceRound__<Code>` and P1's `surfaceRound__<phase>` never meet: the
   first form exists only in multi-code files, the second only in single-code files. *)
let file_codes : Code.block list ref = ref []
let is_multi () = !file_codes <> []
let find_code (name : string) : Code.block option =
  List.find_opt (fun (c : Code.block) -> c.Code.name = name) !file_codes

let round_helper_name ?(code : string option) ~(port : bool) (phase : string option) : string =
  (if port then round_port else round_data)
  ^ (match code with None -> "" | Some c -> phase_sep ^ c)
  ^ (match phase with None -> "" | Some p -> phase_sep ^ p)

(* A round helper name: its register, its code (multi-code files) and its phase. *)
type helper_kind = { hport : bool; hcode : string option; hphase : string option }

(* `contact-rounds` (off by default; with `cat-checks`, `seam-layer` and `seam-rounds`; GidneyEkera2021 F18,
   Jacinto2026 F14 and F17, Gidney2025 F22 and F23): in a merge's fused trip, the cat's contacts with one
   block go into a variant of that block's round helper, `<helper>__ct<hash>(dbase, abase, cbase, kbase)`,
   whose body is the base round with the contacts first, each from cat qubit kbase + j onto site i of the
   block: so they share the round's route and run beside its first layer.  The registry: each variant's base
   helper and its contacts (gate, site, cat offset).  A variant is the base helper's kind (register, code,
   phase) to every pass that reads a round helper's name; C2 and L1 check that its contacts come before
   every operation of a check on their qubits and then check the rest as the base round. *)
let contact_rounds = ref false
let contact_variants : (string, string * (string * int * int) list) Hashtbl.t = Hashtbl.create 8
let rec round_helper_info (n : string) : helper_kind option =
  match Hashtbl.find_opt contact_variants n with
  | Some (base, _) -> round_helper_info base
  | None -> base_helper_info n
and base_helper_info (n : string) : helper_kind option =
  let after p = String.sub n (String.length p) (String.length n - String.length p) in
  let tail ~port rest =
    if not (is_multi ()) then Some { hport = port; hcode = None; hphase = Some rest } else
    (* `<Code>` or `<Code>__<phase>` *)
    let rec split i =
      if i + 1 >= String.length rest then (rest, None)
      else if rest.[i] = '_' && rest.[i + 1] = '_' then
        (String.sub rest 0 i, Some (String.sub rest (i + 2) (String.length rest - i - 2)))
      else split (i + 1) in
    match split 0 with
    | c, phase when find_code c <> None -> Some { hport = port; hcode = Some c; hphase = phase }
    | _ -> Some { hport = port; hcode = None; hphase = Some rest } in
  if n = round_data then Some { hport = false; hcode = None; hphase = None }
  else if n = round_port then Some { hport = true; hcode = None; hphase = None }
  else if has_prefix (round_port ^ phase_sep) n then tail ~port:true (after (round_port ^ phase_sep))
  else if has_prefix (round_data ^ phase_sep) n then tail ~port:false (after (round_data ^ phase_sep))
  else None
(* (port, phase) of a round helper name; None for every other name. *)
let round_helper_kind (n : string) : (bool * string option) option =
  Option.map (fun k -> (k.hport, k.hphase)) (round_helper_info n)
let is_round_helper n = round_helper_kind n <> None
(* The code a round helper's name carries, else [default] (the file's one code). *)
let helper_code (default : Code.block) (n : string) : Code.block =
  match round_helper_info n with
  | Some { hcode = Some c; _ } -> (match find_code c with Some b -> b | None -> default)
  | _ -> default
(* The checks a round helper measures, in declared order: every check, or one phase's. *)
let helper_checks (code : Code.block) (n : string) : Code.oper list =
  match round_helper_info n with
  | Some k -> Code.phase_checks (helper_code code n) k.hphase
  | None -> invalid_arg ("helper_checks: `" ^ n ^ "` is not a round helper")
(* The code tag of a representative helper (`...__<Code>`), else [default]. *)
let tagged_code (default : Code.block) (n : string) : Code.block =
  if not (is_multi ()) then default else
  match List.find_opt (fun (c : Code.block) ->
      let s = phase_sep ^ c.Code.name in
      String.length n > String.length s
      && String.sub n (String.length n - String.length s) (String.length s) = s) !file_codes with
  | Some c -> c | None -> default
let code_tag (c : Code.block) : string option = if is_multi () then Some c.Code.name else None

(* Representative helpers (a symbolic logical index, resolved from the declared rows). *)
let ladder_prefix = "logicalLadder"
let frame_prefix = "logicalFrame"
(* `fan-ladders`: a ladder helper whose arms fan the check qubit out over a workspace *)
let fan_prefix = "fanLadder"
let is_dispatch_helper n = has_prefix ladder_prefix n || has_prefix frame_prefix n || has_prefix fan_prefix n
(* The word walk of a synthesized rotation, per sign and axis shape (a framed gadget). *)
let is_walk n = has_prefix "synthRot" n
(* Helpers the compiler introduces, whose header and contract it derives. *)
let is_derived_helper n = is_dispatch_helper n
let is_local_helper n = is_round_helper n || is_derived_helper n

(* What C2 must validate about one emitted merge: the actual round loop, the
   helper qubit, and the declared product it must measure. *)
type merge_cert =
  { mc_unit : string
  ; mc_rounds : int
  ; mc_loop : prog                                    (* the emitted For over rounds *)
  ; mc_helper : qubit
  ; mc_factors : (idx * Qec_ast.lfactor * int) list  (* block, factor, literal logical *)
  ; mc_sites : (qubit * Code.pauli) list list        (* each factor's emitted sites *)
  ; mc_parity : string * idx                         (* the round binder and outcome band base *)
  ; mc_commuting : bool                               (* R1 proved the factors commute *)
  ; mc_dispatched : bool    (* a symbolic factor: checked at one representative; its ladder per
                               representative is checked on the helper (C2) *)
  ; mc_emitted : prog       (* the statements P2 emits for the merge: its rounds and their tail *)
  ; mc_fan : Qec_ast.fan option   (* its family of members *)
  ; mc_fixed : int          (* how many of mc_factors are the fixed factors (the rest: the member
                               the certificate was built at) *)
  ; mc_parametric : bool    (* a symbolic factor may share a block with another: only the
                               instance with distinct blocks is simulated; the others follow by
                               the template lemma (design 4.2a) *)
  ; mc_multi : merge_codes option
  ; mc_build : string       (* how the certificate measures each fixed factor (l: the inline
                               ladder, t: the inline fan tree of `fan-literals`, s: a symbolic
                               factor at its representative) and whether the rounds are a cat
                               check: part of C2's shape key, so a merge is never taken as
                               checked by one of the same shape built otherwise (review of
                               `fan-literals`, 2026-10-13) *) }

(* A merge of a multi-code file (P2-sys): the factors' codes and the data address of each factor's
   block (qubit 0), in `mc_factors` order.  Its blocks are identified by family and patch: two
   families never share a block. *)
and merge_codes = { mcodes : Code.block list; mbases : idx list }

let merge_certs : merge_cert list ref = ref []

(* Each gadget's carried precondition (`requires`, Qec_requires), for P6's disjointness facts. *)
let unit_requires : (string, Requires.t) Hashtbl.t = Hashtbl.create 64

(* The representative helpers this file needs, by name. *)
let dispatch_units : (string, unit_) Hashtbl.t = Hashtbl.create 8

(* (unit, group) of every logical-ancilla block: a maintained patch under P3. *)
let port_groups : (string * string) list ref = ref []
let unverified : string list ref = ref []

type seam =
  { helper : qubit
  ; parity : band
  ; target : Qec_ast.ltarget
  ; mname : string option
  ; fan : Qec_ast.fan option    (* a merge's parametric family: its extraction covers every member *)
  ; more_helpers : qubit list } (* a `mergebatch`'s helpers after the first: the split reads each *)

type env =
  { code : Code.block
  ; machine : Sysc_machine.t
  ; data_family : string
  ; unit_name : string
  ; program : bool
  ; reserved : string list
  ; formals : string list                (* the unit's .qec scalar formals *)
  ; mutable counter : int
  ; mutable anc : (string * (string * idx * idx)) list   (* key -> group, offset, capacity *)
  ; mutable port : (string * (string * idx)) list        (* key -> group, offset *)
  ; mutable port_bands : (idx * int * string) list      (* every `alloc LogicalAncilla[lo, lo + w)` in scope, w literal *)
  ; mutable loops : (string * idx * idx) list           (* the enclosing loops, innermost first *)
  ; mutable seam : seam option
  ; mutable helpers : string list
  ; mutable pending : prog list        (* a cat check's decode and parities, deferred past its extraction *)
  ; qec_gadgets : (string * Qec_ast.formal list) list
  ; data_count : idx option            (* the blocks of the unit's data register *)
  ; data_base : idx                    (* the patch index of its first block *)
  ; families : Qec_families.t option   (* a multi-code file: its typed families (P2-sys) *)
  ; family_counts : (string * idx) list }  (* multi-code: each data family's blocks in this unit *)

let flush_pending (e : env) : prog =
  let p = seq_all e.pending in
  e.pending <- []; p

let fresh (e : env) (stem : string) : string =
  let rec go () =
    e.counter <- e.counter + 1;
    let n = Printf.sprintf "%s%d" stem e.counter in
    if List.mem n e.reserved then go () else n in
  go ()

let n_of (e : env) = e.code.Code.n
(* The code of a factor's block: the file's one code, or (multi-code) its family's; a
   LogicalAncilla factor is a block of the encoded-ancilla code `e.code`. *)
let code_of_family (e : env) (fam : string) : Code.block =
  match e.families with
  | None -> e.code
  | Some fs ->
      if fam = "LogicalAncilla" then e.code
      else (try Qec_families.code fs fam with Qec_families.Invalid m -> refuse "%s" m)
let factor_code (e : env) (f : Qec_ast.lfactor) : Code.block = code_of_family e f.Qec_ast.lfam
let per_round (e : env) = Code.check_count e.code
let rounds_of (e : env) = Code.rounds e.code
let key reg (lo : idx) = reg ^ "|" ^ pp (fold lo)
let width_of (b : Qec_ast.band) : idx = Sysc_lin.simplify (Sub (b.Qec_ast.hi, b.Qec_ast.lo))

(* The .qec frame of a register: zero in the program, the renamed frame formal in a gadget. *)
let qframe (e : env) (k : ckind) : idx =
  let formal, renamed = match k with
    | Syn -> Qec_ast.syn_base_formal, qec_syn_frame | Rec -> Qec_ast.rec_base_formal, qec_rec_frame in
  if e.program || not (List.mem formal e.formals) then Lit 0 else Var renamed

let lit_eq (a : idx) (b : idx) : bool = Sysc_lin.equal a b

let require_width label (b : Qec_ast.band) (w : idx) =
  if not (lit_eq (width_of b) w) then
    refuse "%s must declare exactly %s entries, got [%s,%s)" label (pp w) (pp b.Qec_ast.lo) (pp b.Qec_ast.hi)

(* ---- operand resolution ---- *)

let anc_group (e : env) (b : Qec_ast.band) : string * idx =
  match List.assoc_opt (key "ancilla" b.Qec_ast.lo) e.anc with
  | Some (g, off, cap) ->
      (match fold (width_of b), fold cap with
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
   `LogicalAncilla[w v + c]` of a band allocated once before its loop (the exact form alone refused it). *)
let port_of ?last (e : env) (patch : idx) : string * idx =
  match List.assoc_opt (key "LogicalAncilla" patch) e.port with
  | Some x -> x
  | None ->
      (* a block inside an allocation of symbolic width (`transversal-ghz`'s copies): the latest such
         allocation that provably starts at or before it; the VM checks the group's bounds *)
      let in_symbolic () =
        List.find_map (fun (lo, w, g) ->
            let at_or_after =
              let sl, cl = Sysc_lin.split lo and sp, cp = Sysc_lin.split patch in
              let tl = Sysc_lin.sig_terms sl and tp = Sysc_lin.sig_terms sp in
              cp >= cl && List.for_all (fun (_, k) -> k >= 0) tp
              && List.for_all (fun (v, k) -> Option.value ~default:0 (List.assoc_opt v tp) >= k) tl in
            if w < 0 && at_or_after
            then Some (g, fold (Mul (Sub (patch, lo), Lit (n_of e)))) else None) e.port_bands in
      let no () = match in_symbolic () with
        | Some _ -> raise Exit
        | None -> refuse "LogicalAncilla[%s] has no allocation in unit `%s`" (pp patch) e.unit_name in
      try
      let ib = List.map (fun (v, lo, hi) -> (v, (lo, hi))) e.loops in
      let range x = Code_layout.interval ib (fold x) in
      let last = match last with Some l -> l | None -> patch in
      match range patch, range last with
      | Some (a, _), Some (_, b) when a <= b ->
          let rec find = function
            | [] -> None
            | (lo, w, _) :: rest when w < 0 ->
                (* an allocation of symbolic width: passed over only when it provably starts after the blocks *)
                (match range lo with Some (l0, _) when l0 > b -> find rest | _ -> None)
            | (lo, w, g) :: rest ->
                (match range lo, range (Add (lo, Lit (w - 1))) with
                 | Some (l0, _), Some (_, l1) when l1 < a || l0 > b -> find rest
                 | _ ->
                     (match fold lo with
                      | Lit l when l <= a && b < l + w -> Some (lo, g)
                      | _ -> None)) in
          (match find e.port_bands with
           | None -> no ()
           | Some (lo, g) ->
               let literal_key k = match String.index_opt k '|' with
                 | Some i -> int_of_string_opt (String.sub k (i + 1) (String.length k - i - 1))
                 | None -> None in
               if List.exists (fun (k, (g', _)) -> g' <> g && (match literal_key k with Some n -> a <= n && n <= b | None -> false)) e.port
               then no ()
               else (g, fold (Mul (Sub (patch, lo), Lit (n_of e)))))
      | _ -> no ()
      with Exit -> Option.get (in_symbolic ())

let is_port (f : Qec_ast.lfactor) = String.equal f.Qec_ast.lfam "LogicalAncilla"

let check_family (e : env) (f : Qec_ast.lfactor) =
  (match e.families with
   | None ->
       if not (is_port f) && f.Qec_ast.lfam <> e.data_family then
         refuse "factor family `%s` is neither the data family `%s` nor LogicalAncilla" f.lfam e.data_family
   | Some fs ->
       if not (List.exists (fun (x : Qec_families.family) -> x.Qec_families.name = f.Qec_ast.lfam) fs) then
         refuse "factor family `%s` is not a declared family of `%s`" f.Qec_ast.lfam e.unit_name);
  if f.Qec_ast.lsel <> None then
    refuse "a record-selected factor is an optional R2 extension outside the staged core"

(* Multi-code: the data address of a data factor's block, its family's base plus the patch times
   its code's block size (Qec_families.base, R2's layout). *)
let family_address (e : env) (f : Qec_ast.lfactor) : idx =
  match e.families with
  | Some fs -> (try Qec_families.base fs f with Qec_families.Invalid m -> refuse "%s" m)
  | None -> fold (Mul (f.Qec_ast.patch, Lit (n_of e)))

(* The physical qubit i of the block a factor names; i may be symbolic (a loop over the block). *)
let block_qubit_at (e : env) (f : Qec_ast.lfactor) (i : idx) : qubit =
  check_family e f;
  if is_port f then let g, off = port_of e f.Qec_ast.patch in QG (g, fold (Add (off, i)))
  else if e.families <> None then QD (fold (Add (family_address e f, i)))
  else QD (fold (Add (Mul (f.Qec_ast.patch, Lit (n_of e)), i)))
let block_qubit (e : env) (f : Qec_ast.lfactor) (i : int) : qubit = block_qubit_at e f (Lit i)

(* The base address of a factor's block, as a helper-call argument. *)
let block_base (e : env) (f : Qec_ast.lfactor) : idx =
  check_family e f;
  if is_port f then let g, off = port_of e f.Qec_ast.patch in fold (Add (Var (base_var g), off))
  else if e.families <> None then family_address e f
  else fold (Mul (f.Qec_ast.patch, Lit (n_of e)))

let paxis_of = function Code.PX -> Sys_ast.PaX | Code.PY -> Sys_ast.PaY | Code.PZ -> Sys_ast.PaZ
let ctrl_gate = function Code.PX -> "CNOT" | Code.PY -> "CY" | Code.PZ -> "CZ"

(* The declared signed row of a factor at a literal logical index; Y is the
   Hermitian i X Z, folded into one signed row. *)
let factor_row_of (code : Code.block) (kind : Qppm_ast.pkind) (j : int) : Code.oper =
  if j < 0 || j >= code.Code.k then
    refuse "logical index %d is outside code `%s` (k=%d)" j code.Code.name code.Code.k;
  let row k = match Code.logical_row code k j with
    | Some r -> r
    | None -> refuse "code `%s` declares no %s representative for logical %d"
                code.Code.name (Code.pauli_pretty k) j in
  match kind with
  | Qppm_ast.X -> row Code.PX
  | Qppm_ast.Z -> row Code.PZ
  | Qppm_ast.Y ->
      let a = row Code.PX and b = row Code.PZ in
      let phase = ref ((if a.Code.negative then 2 else 0) + (if b.Code.negative then 2 else 0) + 1) in
      let mul p q = match p, q with
        | Code.PX, Code.PZ -> Some Code.PY, 3 | Code.PZ, Code.PX -> Some Code.PY, 1
        | Code.PX, Code.PY -> Some Code.PZ, 1 | Code.PY, Code.PX -> Some Code.PZ, 3
        | Code.PY, Code.PZ -> Some Code.PX, 1 | Code.PZ, Code.PY -> Some Code.PX, 3
        | _ -> None, 0 in
      let first = List.filter_map (fun (q, p) -> match Code.letter_at b q with
        | None -> Some (q, p)
        | Some p' -> let r, k = mul p p' in phase := !phase + k; Option.map (fun r -> (q, r)) r)
        a.Code.sites in
      let rest = List.filter (fun (q, _) -> Code.letter_at a q = None) b.Code.sites in
      (match !phase mod 4 with
       | 0 -> { Code.negative = false; sites = first @ rest }
       | 2 -> { Code.negative = true; sites = first @ rest }
       | _ -> refuse "logical Y of code `%s` at index %d is not Hermitian" code.Code.name j)

(* `factor_row_of`, kept by code (the block itself, not its name), kind and index.  A row is a
   function of those three only, and it is asked for every logical index of the code by each
   helper that spells a ladder or a frame out, by the dispatch limit, and by `fan_width` at every
   merge; reading one walks the code's representatives up to the index, and a Y row looks each
   site of X up in Z.  On a code of k logical qubits and row weight w that is k*(k + w^2) steps a
   pass over the indices (CainXu2026's LP24: three of its rotation gadgets spent two thirds of
   their expansion there).  A refusal is not kept.  `kept_widths`: `fan_width` by kind and cap. *)
type code_rows = { kept_rows : (Qppm_ast.pkind * int, Code.oper) Hashtbl.t
                 ; kept_widths : (Qppm_ast.pkind * int, int) Hashtbl.t }
let code_rows : (Code.block * code_rows) list ref = ref []
(* (at most 64 blocks are kept: a caller that built a new block at every call would otherwise
   grow the list; beyond them a row is computed as before) *)
let rows_of (code : Code.block) : code_rows option =
  match List.find_opt (fun (c, _) -> c == code) !code_rows with
  | Some (_, t) -> Some t
  | None ->
      if List.length !code_rows >= 64 then None
      else begin
        let t = { kept_rows = Hashtbl.create 64; kept_widths = Hashtbl.create 4 } in
        code_rows := (code, t) :: !code_rows; Some t
      end
let factor_row (code : Code.block) (kind : Qppm_ast.pkind) (j : int) : Code.oper =
  match rows_of code with
  | None -> factor_row_of code kind j
  | Some t ->
      match Hashtbl.find_opt t.kept_rows (kind, j) with
      | Some r -> r
      | None -> let r = factor_row_of code kind j in Hashtbl.replace t.kept_rows (kind, j) r; r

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
      let sites = List.fold_left (fun acc j ->
        acc + List.length (factor_row code f.Qec_ast.lkind j).Code.sites) 0 (List.init code.Code.k Fun.id) in
      if sites > dispatch_limit then
        refuse "`%s`: the symbolic logical index `%s` of a %s factor ranges over the %d representatives of \
                code `%s`; dispatching it inline would spell out %d sites in one statement (limit %d).  \
                The .sysprog has no form that names a representative by its index"
          e.unit_name (pp l) (Qppm_ast.pkind_pretty f.Qec_ast.lkind) code.Code.k code.Code.name sites dispatch_limit;
      List.init code.Code.k (fun j -> (fold (Qec_ast.idx_equal l (Lit j)), j))

(* Run `body` only when the 0/1 presence is 1: a zero-or-one-trip loop. *)
let when_present (e : env) (present : idx) (body : prog) : prog =
  match fold present with
  | Lit 0 -> Skip
  | Lit 1 -> body
  | p -> if body = Skip then Skip else For (fresh e "rv_case", Lit 0, p, body)

(* A member's presence in a family merge.  A compile-time mask is a 0/1 index expression
   (`when_present`).  With `mask=input` (fan.finput, owner decision 2026-10-06, option A) the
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

(* ---- representative helpers ----

   `logicalLadder<K>[LogicalAncilla](sel, cq, dbase)`: alternative j is the controlled
   ladder of the declared row K[j] from check qubit `cq` onto the block at `dbase`,
   exactly the gates a literal index j inlines.  `logicalFrame<K>[LogicalAncilla]_<reads>
   (sel, dbase, r0, n0, ...)`: alternative j is the frame update of row K[j] conditioned
   on the read bands [r_i, r_i + n_i).  Every declared representative is one alternative,
   so the helper is linear in the declared basis. *)
let kind_name (k : Qppm_ast.pkind) = Qppm_ast.pkind_pretty k
(* one value per (register, offset): a helper's alternatives name the same qubits (1480 LP24 rows of ~1668 sites
   each), so their operands, and the gates on them, are shared, not allocated per site.  Sharing is invisible to
   the passes: every table keyed by physical identity (Sysc_lin.Phys, Sysc_ir.PhysNode, Gexpr's memos) holds a
   function of the value alone. *)
let helper_blocks : (bool * int, qubit) Hashtbl.t = Hashtbl.create 1024
let helper_block ~(port : bool) (q : int) : qubit =
  match Hashtbl.find_opt helper_blocks (port, q) with
  | Some b -> b
  | None ->
      let x = fold (Add (Var "dbase", Lit q)) in
      let b = if port then QP x else QD x in
      Hashtbl.replace helper_blocks (port, q) b; b
let shared_ops : (string * qubit * qubit, prog) Hashtbl.t = Hashtbl.create 1024
let shared_g2 (g : string) (a : qubit) (b : qubit) : prog =
  match Hashtbl.find_opt shared_ops (g, a, b) with
  | Some o -> o
  | None -> let o = Op (G2 (g, a, b)) in Hashtbl.replace shared_ops (g, a, b) o; o

(* `tag`: the code, in a multi-code file *)
let tag_suffix = function None -> "" | Some c -> phase_sep ^ c
let ladder_name ?tag kind ~port = ladder_prefix ^ kind_name kind ^ (if port then "LogicalAncilla" else "")
                                  ^ tag_suffix tag

let ladder_alt (code : Code.block) (kind : Qppm_ast.pkind) ~port ~(cq : qubit) (j : int) : prog =
  let row = factor_row code kind j in
  seq_all (List.map (fun (q, p) -> shared_g2 (ctrl_gate p) cq (helper_block ~port q)) row.Code.sites
           @ (if row.Code.negative then [ Op (G1 ("Z", cq)) ] else []))

let ladder_helper (code : Code.block) (kind : Qppm_ast.pkind) ~(port : bool) : unit_ =
  { uname = ladder_name ?tag:(code_tag code) kind ~port
  ; uformals = [ "sel"; "cq"; "dbase" ]
  ; ubody = Cases (Var "sel", List.init code.Code.k (fun j ->
      (j, ladder_alt code kind ~port ~cq:(QP (Var "cq")) j)))
  ; uprogram = false }

type read_kind = RSyn | RRec | RSrc of Qppm_ast.creg

let read_kind_name = function
  | RSyn -> "s" | RRec -> "c"
  | RSrc r -> "src" ^ String.map (fun c -> if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
                                              || (c >= '0' && c <= '9') then c else '_')
                                   (Qppm_ast.creg_pretty r)

(* ---- fan-out ladders (`fan-ladders`) ----

   `fanLadder<K>[LogicalAncilla](sel, cq, dbase, cw)`: alternative j is controlled-K[j] from
   `cq` with the workspace [cw, cw + M) returned to |0>, as the fan tree

     CNOT cq -> cw;  F_m;  chunk c of the row controlled by cw + c (c < m);  F_m^-1;  CNOT cq -> cw;
     Z cq iff the row is negative

   with F_m the ceil(log2 m) doubling layers CNOT cw + i -> cw + i + 2^l (i < 2^l, i + 2^l < m)
   and the row's sites cut in order into m chunks of ceil(w/m).  The tree is rooted in the
   workspace, so cq carries two CNOTs and the sign only (P6 does not relate cq and cw, and would
   serialise a tree rooted at cq).  m is the power of two up to the cap that minimises
   2 + 2 log2 m + ceil(w/m) (m = 1: the plain ladder from cq, w layers).  M = the largest m of
   the helper's arms.  The caller passes the base of a fresh group of width M that only these
   calls touch (C2/L1 check the arm by copy tracking and the caller by `check_fan_callers`). *)
let ceil_log2 m = let rec go l = if 1 lsl l >= m then l else go (l + 1) in if m <= 1 then 0 else go 0
let fan_cap = ref 256
let fan_ladders = ref false
(* `fan-literals` (with `fan-ladders`): in a merge that dispatches a symbolic fixed factor, a
   fixed factor named by a literal representative whose row the fan tree shortens is measured by
   the fan tree inline (`expand_merge`), not by the plain ladder: one controlled gate after another
   from the check qubit, Cain-Xu's LP24 X representatives 1,670 a round in series. *)
let fan_literals = ref false
(* each emitted fan helper's M, for its header and contract *)
let fan_widths : (string, int) Hashtbl.t = Hashtbl.create 8

let fan_size (w : int) : int =
  let cost m = if m = 1 then w else 2 + 2 * ceil_log2 m + (w + m - 1) / m in
  let rec go m best = if m > !fan_cap then best else go (2 * m) (if cost m < cost best then m else best) in
  go 2 1

let fan_name ?tag kind ~port = fan_prefix ^ kind_name kind ^ (if port then "LogicalAncilla" else "")
                               ^ tag_suffix tag

(* M: the workspace width of a kind's helper (1: no arm fans, the plain ladder is used) *)
let fan_width (code : Code.block) (kind : Qppm_ast.pkind) : int =
  let width () =
    List.fold_left (fun acc j -> max acc (fan_size (List.length (factor_row code kind j).Code.sites)))
      1 (List.init code.Code.k Fun.id) in
  match rows_of code with
  | None -> width ()
  | Some t ->
      match Hashtbl.find_opt t.kept_widths (kind, !fan_cap) with
      | Some w -> w
      | None -> let w = width () in Hashtbl.replace t.kept_widths (kind, !fan_cap) w; w

(* The fan tree of a row (m = fan_size of its width > 1) from the control [ctl], over the workspace
   [cw 0 ..], its chunk gates on [site q]: a helper's arm, or a literal factor inline
   (`fan-literals`) *)
let fan_tree ~(ctl : qubit) ~(cw : int -> qubit) ~(site : int -> qubit) (row : Code.oper) : prog =
  let w = List.length row.Code.sites in
  let m = fan_size w in
  let size = (w + m - 1) / m in
  let layers = List.init (ceil_log2 m) Fun.id in
  let layer l = List.filter_map (fun i ->
    if i + (1 lsl l) < m then Some (shared_g2 "CNOT" (cw i) (cw (i + (1 lsl l)))) else None)
    (List.init (1 lsl l) Fun.id) in
  let fan = List.concat_map layer layers and unfan = List.concat_map layer (List.rev layers) in
  let chunks = List.mapi (fun i (q, p) -> shared_g2 (ctrl_gate p) (cw (i / size)) (site q)) row.Code.sites in
  seq_all ([ Op (G2 ("CNOT", ctl, cw 0)) ] @ fan @ chunks @ unfan @ [ Op (G2 ("CNOT", ctl, cw 0)) ]
           @ (if row.Code.negative then [ Op (G1 ("Z", ctl)) ] else []))

let fan_alt (code : Code.block) (kind : Qppm_ast.pkind) ~port ~(cq : qubit) ~(cw : int -> qubit) (j : int) : prog =
  let row = factor_row code kind j in
  if fan_size (List.length row.Code.sites) = 1 then ladder_alt code kind ~port ~cq j
  else fan_tree ~ctl:cq ~cw ~site:(helper_block ~port) row

let fan_helper (code : Code.block) (kind : Qppm_ast.pkind) ~(port : bool) : unit_ =
  Hashtbl.replace fan_widths (fan_name ?tag:(code_tag code) kind ~port) (fan_width code kind);
  { uname = fan_name ?tag:(code_tag code) kind ~port
  ; uformals = [ "sel"; "cq"; "dbase"; "cw" ]
  ; ubody = Cases (Var "sel", List.init code.Code.k (fun j ->
      (j, fan_alt code kind ~port ~cq:(QP (Var "cq")) ~cw:(fun i -> QP (fold (Add (Var "cw", Lit i)))) j)))
  ; uprogram = false }

let frame_name ?tag kind ~port (shape : read_kind list) =
  frame_prefix ^ kind_name kind ^ (if port then "LogicalAncilla" else "")
  ^ "_" ^ String.concat "" (List.map read_kind_name shape) ^ tag_suffix tag

let frame_helper (code : Code.block) (kind : Qppm_ast.pkind) ~(port : bool) (shape : read_kind list) : unit_ =
  let reads = List.mapi (fun i k ->
    let r = Var ("r" ^ string_of_int i) and n = Var ("n" ^ string_of_int i) in
    match k with RSyn -> BQ (Syn, r, n) | RRec -> BQ (Rec, r, n) | RSrc c -> BS (c, r)) shape in
  let formals = List.concat (List.mapi (fun i k ->
    let r = "r" ^ string_of_int i in match k with RSrc _ -> [ r ] | _ -> [ r; "n" ^ string_of_int i ]) shape) in
  { uname = frame_name ?tag:(code_tag code) kind ~port shape
  ; uformals = "sel" :: "dbase" :: formals
  ; ubody = Cases (Var "sel", List.init code.Code.k (fun j ->
      let sites = List.map (fun (q, p) -> (helper_block ~port q, paxis_of p))
          (factor_row code kind j).Code.sites in
      (j, Op (Frame (reads, sites)))))
  ; uprogram = false }

let need_helper (u : unit_ Lazy.t) (name : string) =
  if not (Hashtbl.mem dispatch_units name) then Hashtbl.replace dispatch_units name (Lazy.force u)

(* ---- selectors ---- *)

let sel_band (e : env) : Qec_ast.csel -> band = function
  | Qec_ast.SelBits (Qec_ast.CSyn, b, _) -> BQ (Syn, b.Qec_ast.lo, width_of b)
  | Qec_ast.SelBits (Qec_ast.CRec, b, _) -> BQ (Rec, b.Qec_ast.lo, width_of b)
  | Qec_ast.SelSrc (r, i) -> BS (r, i)
  | Qec_ast.SelSeam -> (match e.seam with
      | Some s -> s.parity
      | None -> refuse "a selector names a merge's parity and no merge is open in `%s`" e.unit_name)
  | Qec_ast.SelNot _ -> refuse "a negated selector outside a Pauli frame has no .sysprog form"

let sel_bands e sels =
  if sels = [] then refuse "an empty selector list";
  List.map (sel_band e) sels

(* ---- templates ---- *)

(* One check of the declared code (design 4.2). *)
let rec check_circuit ~(anc : qubit) ~(dq : int -> qubit) ~(out : band) (h : Code.oper) : prog =
  let prep, ladder, meas = check_parts ~anc ~dq ~out h in
  seq_all (prep @ ladder @ meas)

and check_parts ~(anc : qubit) ~(dq : int -> qubit) ~(out : band) (h : Code.oper) : prog list * prog list * prog list =
  let kind = Code.uniform_kind h in
  let general = h.Code.negative || not (kind = Some Code.PX || kind = Some Code.PZ) in
  let read_x = general || kind = Some Code.PX in
  let prep = (if read_x then [ Op (G1 ("H", anc)) ] else [])
             @ (if h.Code.negative then [ Op (G1 ("Z", anc)) ] else []) in
  let ladder =
    if general then List.map (fun (i, p) -> Op (G2 (ctrl_gate p, anc, dq i))) h.Code.sites
    else if kind = Some Code.PX then List.map (fun i -> Op (G2 ("CNOT", anc, dq i))) (Code.support h)
    else List.map (fun i -> Op (G2 ("CNOT", dq i, anc))) (Code.support h) in
  (prep, ladder, [ Op (Meas ((if read_x then Sys_ast.BX else Sys_ast.BZ), anc, out)) ])

(* Optimization `colour-rounds` (off by default, design 4.6a): a round's checks are emitted
   colour by colour, a greedy colouring (largest degree first) of the graph in which two
   checks conflict when their supports share a qubit.  Declared order puts neighbouring rows
   next to each other, so program-order list scheduling chains them row after row; in colour
   order every check of one colour is independent of the others and they run together.  The
   stabilizers commute (A1), so the order of their measurements is immaterial; each check
   keeps its index j (ancilla abase + j, outcome cbase + j), and C2 matches checks by the
   outcome they write. *)
let colour_rounds = ref false

(* Optimization `route-rounds` (off by default, design 4.6a): a round requests every check
   ancilla first, then runs every preparation, every ladder (colour order) and every
   measurement, so its gates form one run that P4 covers with one route over the round's
   qubits (when that fits the machine's route capacity).  Program order on every shared
   qubit is the colour order's, so the round is the colour-ordered round; C2 checks the
   grouped round as a whole against the measurement of every declared row. *)
let route_rounds = ref false

(* Optimization `round-major` (off by default, design 4.6a): an extraction over several
   parent blocks runs round by round, every present block's round in each, instead of all
   rounds of one block and then the next.  The present slots name distinct blocks
   (Qec_ast.distinct_block_slots gives a later slot on an equal block presence 0), and every
   call keeps its own ancilla and syndrome slice, so the two orders differ only by commuting
   operations on disjoint qubits and records; the blocks' rounds may then run together. *)
let round_major = ref false

(* The live check ancillas a round helper's contract allows (contract qubits - n), when
   declared: the grouped round holds every check ancilla at once, so it is emitted only
   when they fit; otherwise the round keeps one check at a time. *)
let round_room : (string -> int option) ref = ref (fun _ -> None)

(* Optimization `parallel-decode` (off by default, design 4.6a): a syndrome decode whose band is
   k whole block slots (k * rounds * |S| bits, as an extraction lays them out) becomes k
   decode jobs, one per block, in a loop whose trips read disjoint slots; with
   `pipeline-loops` the jobs run on separate decoders at once.  Every job is still charged
   its input transfer at the decoder bandwidth, its latency, one decoder, and the classical
   rate, so the machine's decoder count bounds the parallelism. *)
let parallel_decode = ref false
(* `independent-decodes` (with `parallel-decode`): the per-block jobs' loop is marked independent
   (`trips_independent`), so its trips start together without `pipeline-loops` (Beverland2022 F29: a word's
   W + 1 target blocks decoded one after another at the decoder latency each).  Trip v reads the slot
   [lo + v*slot, lo + (v + 1)*slot) and writes nothing, so trips touch disjoint records; the decoders they
   hold together are the machine's to bound, and the VM charges and checks them.  Such a loop is pipelined
   (Sysc_schedule) even without `pipeline-loops`. *)
let independent_decodes = ref false
let decode_binders : (string, unit) Hashtbl.t = Hashtbl.create 8
(* `parallel-decode` in a multi-family file: the syndrome bands (by unit and start) whose
   extraction gives every parent block, fixed or member, the same number of checks per round.
   Such a band is whole slots of that size, one per block, and its decode is cut into one job
   per slot as in a single-code file; a band of mixed codes stays one job.  Filled by
   `expand_extract_multi`; L3 checks afterwards that every decode band is tiled by its writes. *)
let uniform_syndrome : (string * string, int) Hashtbl.t = Hashtbl.create 64

(* Optimization `cell-decode` (with `parallel-decode`; off unless named): the decode of an
   extraction is cut by the independent parts of what was extracted.  `parallel-decode` cuts it
   by parent block where every parent has the same number of checks a round.  With this option an
   extraction whose parents are all surely present and literal in number is cut slot by slot,
   whatever their codes, and a slot whose extracted checks fall into decode cells
   (`Code.decode_cells`: runs of consecutive checks that share no qubit with the other runs) is
   cut cell by cell: one job per cell, reading that cell's bits of every round.  A cell's
   syndrome comes from qubits no other cell's does, as a block's does; a decoder of an inner
   patch of a concatenated block is a patch's decoder.  The jobs read exactly the bits the one
   job read (L3 tiles them by the rounds' writes), and each is charged by its own bits and names
   the round helper that wrote them, so that a streamed job's window is that of its own block's
   rounds (`Sysc_schedule.stream_decodes`): a block with slow rounds needs fewer decoders to keep
   pace than the compile's shortest round would charge it.  It
   applies when the extraction's rounds are a literal and some slot has cells; otherwise the
   decode is as without the option.  Idle maintenance and its contract are not changed.
   Gidney2025: a copy between a yoked block and a hot patch decoded ten rounds of the block's
   34,680 inner checks as one job, 0.57 ms through one decoder after the last round; the block's
   289 inner patches are cells of 120 checks. *)
let cell_decode = ref false
(* an extraction's syndrome layout, kept for its decode (by unit and band start): the band's
   width, and per slot its presence, its offset in the band, its checks a round, its cell and
   the round helper the extraction calls on it *)
type decode_slot = { ds_first : idx; ds_slice : idx; ds_per : int; ds_cell : int option; ds_round : string }
let decode_plans : (string * string, idx * decode_slot list) Hashtbl.t = Hashtbl.create 64
(* the cell of a code's extracted checks (by code name and phase) *)
let cell_memo : (string * string option, int option) Hashtbl.t = Hashtbl.create 8
let decode_cell (code : Code.block) (phase : string option) : int option =
  let k = (code.Code.name, phase) in
  match Hashtbl.find_opt cell_memo k with
  | Some c -> c
  | None ->
      let c = try Code.decode_cells (Code.phase_checks code phase) with Failure _ -> None in
      Hashtbl.replace cell_memo k c; c

(* Binders of the loops that extract a family merge's members, member v's block at a
   (possibly nonlinear) function of v.  The canonical product requires the members to be
   distinct blocks (`blocks=distinct(family,block)`), so two trips' member blocks are
   disjoint wherever the program is defined; scheduling may use it, and the report states it
   as a side condition. *)
let family_binders : (string, unit) Hashtbl.t = Hashtbl.create 8

(* Optimization `cat-checks` (off by default, design 4.6a): a family merge's product check
   is measured through a cat state of one check qubit per member plus a root, instead of
   one check qubit laddering onto every member in turn.  The cat is prepared in
   ceil(log2 m) doubling layers (layer l: CNOT k_i -> k_{i + 2^l}), each member's ladder
   runs from its own cat qubit, every cat qubit is read in X into an invented record band,
   and one record parity writes the declared outcome.  The layer count is read from a
   listing table indexed by the cat size (the syntax has no logarithm).
   A merge of literal factors only (no family, no dispatched index) whose product has more than
   2 * cat_chunk sites is measured the same way: its ladder, in factor order, is cut into
   chunks of cat_chunk gates (more when the cat's parity, m + 1 bits in one frame update,
   would exceed the machine's classical capacity), chunk c laddered from cat qubit c (the
   root carries chunk 0 and the rows' signs), the cat of literal size read in literal
   ceil(log2 m) layers. *)
let cat_checks = ref false
let cat_chunk = 4
(* `seam-layer` (off by default, with `cat-checks`; GidneyEkera2021 F18, Gidney2025 F22, Jacinto2026 F14): the cat has
   one qubit per site of the product, not one per block, so its checks meet the data in a single layer of gates
   and the row ladders leave the path.  The cat's preparation and readout touch only its own qubits, which is what
   lets `seam-rounds` run them beside the blocks' rounds.  The cost is qubits: (sites of the product) per round. *)
let seam_layer = ref false
(* `seam-rounds` (Sysc_seam_rounds): a merge's product checks and its extraction in one loop *)
let seam_rounds = ref false
(* the last cat round expanded: its loop binder and its preparation, which `seam-rounds` staggers *)
let seam_cat : (string * prog) option ref = ref None

(* Binders of loops the compiler builds as matchings: every trip touches qubits no other trip
   of the same loop touches (a cat layer: sources i < 2^l, targets i + 2^l). *)
let transversal_layers_ref = ref false
let independent_binders : (string, unit) Hashtbl.t = Hashtbl.create 8
(* Whether a loop's trips touch separate blocks by construction: a binder recorded here, or under
   `transversal-layers` the member loops `Rules1.lower_fanout_ghz` prints, or a loop the pass `parallel-copies`
   renamed.  Scheduling hints; the VM decides. *)
let trips_independent (v : string) = Hashtbl.mem independent_binders v
  || (!transversal_layers_ref && String.starts_with ~prefix:"rv_ghz" v)
  || String.starts_with ~prefix:"partrip_" v
let cat_layers_table = "rvCatLayers"
let cat_pow_table = "rvPow2"
let ensure_cat_table () =
  if not (Hashtbl.mem Sys_ast.listing_tables cat_layers_table) then
    Sys_ast.register_table cat_layers_table (Array.init 65537 ceil_log2);
  (* a layer's stride 2^l read from a table: a trip clock sums table reads (DECLARED_TRIP_CLOCKS),
     not powers of its index, so each layer is charged its own width *)
  if not (Hashtbl.mem Sys_ast.listing_tables cat_pow_table) then
    Sys_ast.register_table cat_pow_table (Array.init 41 (fun l -> 1 lsl l))
let family_conditions : string list ref = ref []

(* The members of a family name different blocks.  Only then may they run together
   (`family_binders`, the cat); otherwise they run one after another, and P6 orders them by their
   accesses.  The number of families proved so is reported.  Proved in one of two ways:

   - linearly: patch(v + d) - patch(v) is exactly c d with c <> 0 (Sysc_lin's linear forms; a
     patch that reads v through a quotient, a remainder or a table has no such form);
   - from the unit's carried precondition (every call establishes it): a clause
     `forall m < B . forall n < B . m <> n -> g(m) <> g(n)`, when the patch is R + g(u) with R free
     of v and u an argument injective in v (v + c, or A - (v + c) with the subtraction exact on
     the family's range) that stays below B on that range.  GE2021's lookup targets
     `posBase + posStride*(u % segLen) + segStride*(u / segLen)`, u = W - (j + 1), are distinct
     by exactly such a clause (finding F43: without this rule they ran one after another). *)
let families_proved = ref 0
(* `clone-requires`: a clone-by-value copy (`Split_residues`, named `g__x_v1_y_v2048`) has its formals
   substituted in its body while its carried `requires` still names them, so a clause about `x` says
   nothing about the body.  These are the literal values the copy's name records, for reading its clauses
   (Beverland2022 F20: its lookup leaf's targets were not told apart, so no cat, one probe per round). *)
let clone_requires = ref false
let clone_literals (unit_name : string) : (string * idx) list =
  if not !clone_requires then [] else
  let tail =
    let n = String.length unit_name in
    let rec find i = if i + 1 >= n then None else if unit_name.[i] = '_' && unit_name.[i + 1] = '_' then Some (i + 2) else find (i + 1) in
    match find 0 with Some i -> String.sub unit_name i (n - i) | None -> "" in
  let rec pairs = function
    | x :: v :: rest when String.length v >= 2 && v.[0] = 'v' ->
        (match int_of_string_opt (String.sub v 1 (String.length v - 1)) with
         | Some k -> (x, Lit k) :: pairs rest
         | None -> pairs (v :: rest))
    | _ :: rest -> pairs rest
    | [] -> [] in
  pairs (String.split_on_char '_' tail)
(* The copy's formals bound to an expression its name records only as a hash (`segStride_ecb5a3b`), with
   that hash. *)
let clone_expression_formals (unit_name : string) : (string * string) list =
  if not !clone_requires then [] else
  let n = String.length unit_name in
  let rec find i = if i + 1 >= n then None else if unit_name.[i] = '_' && unit_name.[i + 1] = '_' then Some (i + 2) else find (i + 1) in
  let tail = match find 0 with Some i -> String.sub unit_name i (n - i) | None -> "" in
  let hex c = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') in
  let rec names = function
    | x :: v :: rest when String.length v >= 2 && v.[0] = 'e' && String.for_all hex (String.sub v 1 (String.length v - 1)) ->
        (x, String.sub v 1 (String.length v - 1)) :: names rest
    | _ :: rest -> names rest
    | [] -> [] in
  names (String.split_on_char '_' tail)
(* Whether [c] is the expression a copy's name records as [hex] (`Split_residues.apply`'s `fact_name`). *)
let names_hash (hex : string) (c : idx) : bool =
  List.exists (fun e -> Printf.sprintf "%x" (Hashtbl.hash (pp e) land 0xffffff) = hex) [ c; fold c ]
(* [g] with each such formal replaced by what the copy's own body [p] has in its place, kept only when the
   copy's name records that expression (so a formal is never bound to a value it does not have):
   - the coefficient on the same factor: `segStride*e` of the clause and `(cm + 2049)*e` of the merge make
     segStride = cm + 2049;
   - the divisor of the same quotient or remainder: `u/segLen` of the clause and `u/gSep` of the merge make
     segLen = gSep.
   A binding can expose the next (`segStride*(u/segLen)` needs segLen first), so the formals are tried again
   while one is bound. *)
let bind_expression_formals (unit_name : string) (p : idx) (g : idx) : idx =
  let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
  let rec subterms e = e :: (match e with
    | Add (a, b) | Sub (a, b) | Mul (a, b) | Div (a, b) | Mod (a, b) | Pow (a, b) -> subterms a @ subterms b
    | _ -> []) in
  let factors = function Mul (a, b) -> [ (a, b); (b, a) ] | _ -> [] in
  let targets = List.concat_map factors (summands p) in
  let quotients e = List.filter_map (function Div (a, d) | Mod (a, d) -> Some (fold a, d) | _ -> None) (subterms (fold e)) in
  let candidates g x =
    List.concat_map (fun t ->
        List.concat_map (fun (c, e) -> if fold c = Var x then
            List.filter_map (fun (c', e') -> if fold e' = fold e then Some c' else None) targets
          else []) (factors t)) (summands (fold g))
    @ List.concat_map (fun (a, d) -> if fold d = Var x then
          List.filter_map (fun (a', c) -> if a' = a then Some c else None) (quotients p)
        else []) (quotients g) in
  let rec bind g pending =
    let bound, g = List.fold_left (fun (bound, g) (x, hex) ->
        match List.find_opt (names_hash hex) (candidates g x) with
        | Some c -> (x :: bound, fold (subst_idx [ (x, c) ] g))
        | None -> (bound, g)) ([], g) pending in
    if bound = [] then g else bind g (List.filter (fun (x, _) -> not (List.mem x bound)) pending) in
  bind g (clone_expression_formals unit_name)
(* `literal-members`: a family of literal range whose patch is R + h(v), R free of v and h naming v and
   literals only, has distinct members when h takes distinct values over the range, each counted
   (`Sysc_prove.eval_bounded`, natural arithmetic as the VM's).  GE2021's leaf write
   `(9 - (j + 1))%4 + (9 - (j + 1))/4*7` at a point: no linear form, and its copy's `requires` names
   formals the copy no longer has, so its 9 members ran one after another on one check qubit. *)
let literal_members = ref false
let max_enumerated_members = 4096
let members_enumerated (fn : Qec_ast.fan) (p : idx) : bool =
  !literal_members &&
  match fold fn.Qec_ast.flo, fold fn.Qec_ast.fhi with
  | Lit lo, Lit hi when hi - lo >= 2 && hi - lo <= max_enumerated_members ->
      let v = fn.Qec_ast.fbinder in
      let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
      let h = List.filter (fun t -> List.mem v (expr_vars t)) (summands p) in
      h <> [] && List.for_all (fun t -> List.for_all (( = ) v) (expr_vars t)) h &&
      (let seen = Hashtbl.create 64 in
       try
         for x = lo to hi - 1 do
           let n = List.fold_left (fun s t ->
               s + Sysc_prove.eval_bounded (fun y -> if y = v then x else failwith "free") t) 0 h in
           if Hashtbl.mem seen n then raise Exit;
           Hashtbl.replace seen n ()
         done; true
       with _ -> false)
  | _ -> false
let members_injective ?(unit_name = "") (fn : Qec_ast.fan) : bool =
  let v = fn.Qec_ast.fbinder and d = "rv_member_gap" in
  let p = fold fn.Qec_ast.ffactor.Qec_ast.patch in
  let p' = fold (subst_idx [ (v, Add (Var v, Var d)) ] p) in
  let linear = match Sysc_lin.fsub (Sysc_lin.form_of p') (Sysc_lin.form_of p) with
    | [ (x, c) ], 0 -> x = d && c <> 0
    | _ -> false in
  let mentions e = List.mem v (expr_vars e) in
  let by_requires () = match Hashtbl.find_opt unit_requires unit_name with
    | None -> false
    | Some r ->
        (* lo <= v <= hi - 1 and the unit's unconditional comparisons, for the second prover *)
        let c0 = Sysc_prove.empty () in
        let pv = Sysc_prove.poly c0 (Var v) in
        let ctx = List.fold_left (fun c (x, y) ->
            Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
            (Sysc_prove.extend (Sysc_prove.extend c0 (Sysc_prove.psub pv (Sysc_prove.poly c0 fn.Qec_ast.flo)))
               (Sysc_prove.psub (Sysc_prove.psub (Sysc_prove.poly c0 fn.Qec_ast.fhi) pv) (Sysc_prove.pconst 1)))
            (Sysc_lin.ge_pairs r) in
        let geq a b = try Sysc_prove.geq ~ctx a b with _ -> false in
        (* the arguments of the quotients and remainders of the patch, and v itself *)
        let args = ref [ Var v ] in
        let rec scan (e : idx) = match e with
          | Div (a, b) | Mod (a, b) -> if mentions a && not (List.mem a !args) then args := a :: !args; scan a; scan b
          | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) -> scan a; scan b
          | _ -> () in
        scan p;
        let injective_arg u = match fold u with
          | Var x -> x = v
          | Add (Var x, c) | Add (c, Var x) when x = v -> not (mentions c)
          | Sub (a, w) when not (mentions a) ->
              (match fold w with
               | Var x when x = v -> geq a w
               | Add (Var x, c) | Add (c, Var x) when x = v && not (mentions c) -> geq a w
               | _ -> false)
          | _ -> false in
        let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
        (* with `clone-requires`, only the summands of g(u) that mention v: g(u) = A + h(u) with A free of v,
           so the clause's g(m) <> g(n) for m <> n is h(m) <> h(n), and the patch B + h(v), B free of v, is
           injective whatever A is (a copy's formal standing alone, `posBase`, need not be bound) *)
        let keys e = List.filter_map (fun t ->
            if !clone_requires && not (mentions t) then None else Some (Sysc_lin.canon_key (fold t)))
            (summands (fold e)) in
        List.exists (fun (cl : Requires.clause) -> match cl with
          | { Requires.qvars = [ (m, b1); (n, b2) ]
            ; premise = [ { Requires.rel = Requires.Ne; lhs = pl; rhs = pr } ]
            ; disj = [ { Requires.rel = Requires.Ne; lhs = gl; rhs = gr } ] }
            when fold b1 = fold b2
                 && ((fold pl = Var m && fold pr = Var n) || (fold pl = Var n && fold pr = Var m))
                 && fold gr = fold (subst_idx [ (m, Var n) ] gl) ->
              let gl = subst_idx (clone_literals unit_name) gl in
              (* the quantifier's bound too: a copy's `W_v16` makes `∀ m < W` range below 16 *)
              let b1 = fold (subst_idx (clone_literals unit_name) b1) in
              List.exists (fun u ->
                injective_arg u
                && geq b1 (Add (u, Lit 1))
                && (let gk = keys (bind_expression_formals unit_name p (subst_idx [ (m, u) ] gl)) in
                    (* the patch is g(u) plus summands free of v *)
                    let rest = List.fold_left (fun rest k -> match rest with
                        | None -> None
                        | Some ts ->
                            let rec drop = function
                              | [] -> None
                              | t :: r -> if Sysc_lin.canon_key (fold t) = k then Some r
                                  else Option.map (fun r -> t :: r) (drop r) in
                            drop ts) (Some (summands p)) gk in
                    match rest with
                    | Some ts -> List.for_all (fun t -> not (mentions t)) ts
                    | None -> false)) !args
          | _ -> false) r in
  (* linear once the unit's requires make its truncated subtractions exact (`F - 1376` with
     `1376 <= F` carried): under those facts and lo <= v, 1 <= d, v + d <= hi - 1, the patch at
     v + d is the patch at v plus a nonzero multiple of d (Sysc_lin.exact reads a subtraction
     linearly only where the facts prove it does not truncate) *)
  let linear_exact () = match Hashtbl.find_opt unit_requires unit_name with
    | None -> false
    | Some r ->
        let ge, ne = Sysc_lin.facts_of_requires r in
        (try
           Sysc_lin.with_facts ~ge ~ne (fun () ->
             let lo = Sysc_lin.exact (fold fn.Qec_ast.flo) and hi = Sysc_lin.exact (fold fn.Qec_ast.fhi) in
             let range = [ Sysc_lin.fsub ([ (v, 1) ], 0) lo
                         ; ([ (d, 1) ], -1)
                         ; Sysc_lin.fsub hi ([ (v, 1); (d, 1) ], 1) ] in
             Sysc_lin.with_facts ~ge:range (fun () ->
               match Sysc_lin.fsub (Sysc_lin.exact p') (Sysc_lin.exact p) with
               | [ (x, c) ], 0 -> x = d && c <> 0
               | _ -> false))
         with _ -> false) in
  let by_exact = (not linear) && linear_exact () in
  let by_req = (not linear) && (not by_exact) && by_requires () in
  let by_enum = (not linear) && (not by_exact) && (not by_req) && members_enumerated fn p in
  let ok = linear || by_exact || by_req || by_enum in
  if Sys.getenv_opt "SYSC_FAMILY_TRACE" <> None then
    Printf.eprintf "[family] %s: members over %s, patch %s: %s
%!" unit_name v (pp p)
      (if linear then "distinct (linear)" else if by_exact then "distinct (linear, its subtractions exact by the unit's requires)" else if by_req then "distinct (by the unit's requires)" else if by_enum then "distinct (every member's block counted)" else "not proved distinct: serial");
  if ok then incr families_proved;
  ok

let colour_order ?(checks : Code.oper list option) (code : Code.block) : int list =
  let stabs = Array.of_list (Option.value ~default:code.Code.stabs checks) in
  let n = Array.length stabs in
  let holders = Hashtbl.create 1024 in
  Array.iteri (fun j (h : Code.oper) -> List.iter (fun q ->
    Hashtbl.replace holders q (j :: Option.value ~default:[] (Hashtbl.find_opt holders q)))
    (Code.support h)) stabs;
  let nbrs = Array.init n (fun j -> List.sort_uniq compare (List.filter (fun k -> k <> j)
    (List.concat_map (fun q -> Option.value ~default:[] (Hashtbl.find_opt holders q)) (Code.support stabs.(j))))) in
  let by_degree = List.stable_sort (fun a b -> compare (List.length nbrs.(b)) (List.length nbrs.(a)))
      (List.init n Fun.id) in
  let colour = Array.make n (-1) in
  List.iter (fun j ->
    let used = List.filter_map (fun k -> if colour.(k) >= 0 then Some colour.(k) else None) nbrs.(j) in
    let rec least c = if List.mem c used then least (c + 1) else c in
    colour.(j) <- least 0) by_degree;
  List.stable_sort (fun a b -> compare colour.(a) colour.(b)) (List.init n Fun.id)

(* Optimization `layered-rounds` (with `route-rounds`, design 4.6a): the grouped round's
   ladders are emitted step by step.  Each check's gates get steps greedily, in a check order
   chosen among a few candidates for the fewest steps: a gate takes the least step its
   check's ancilla and its data qubit have free and that follows every gate of an earlier
   check that acts on the same data qubit with another Pauli (CNOT target: X; control or CZ:
   Z; CY target: Y).  Gates of one Pauli on a qubit commute, so on every qubit the operations
   that do not commute keep the check order, and the round is the checks run one after
   another in that order, up to commuting gates; C2 checks exactly that.  The check order is
   also the ancillas' definition order. *)
let layered_rounds = ref false
(* `reset-once`: a destructive readout followed at once by a `prepare` of the same block keeps one
   re-encoding, the `prepare`'s.  The readout's own 27 rounds would protect a block about to be reset. *)
let reset_once = ref false
let read_before_reset = ref false
(* the readouts that keep no rounds of their own, per unit and band, for the listing's demand (L2) *)
let reads_before_reset : (string * string, unit) Hashtbl.t = Hashtbl.create 16
(* `merge-prep`: a fresh block prepared right before a merge takes it (J26 F21, the merged-code argument:
   the merge's own rounds establish the block's checks, so the preparation keeps only its physical layer) *)
let merge_prep = ref false
let prep_before_merge = ref false
let preps_before_merge : (string * string, unit) Hashtbl.t = Hashtbl.create 16
(* `transversal-layers` (`expand_transversal`) *)
let transversal_layers = transversal_layers_ref
(* The machine's route capacity: a layered round is emitted only when its qubits fit one route
   (step-major order puts few consecutive gates on shared qubits, so P4's per-bundle routes
   would otherwise route nearly every gate on its own). *)
let route_capacity = ref max_int

(* Optimization `heavy-route` (with `route-rounds`; off unless named): a grouped round too large
   for one route, so not layered as a whole, runs its heavy checks (more than [heavy_weight]
   sites) after the others and packed.  The heavy checks' ancillas are defined after the light
   checks' operations, so P4 gives the heavy gates a run of their own and one route over their
   qubits, which must fit one route; their ladders are emitted step by step, as `layered-rounds`
   emits a whole round's (`layer_ladders`).  Without it P4 routes each heavy check's ladder on
   its own, and a qubit is in one live route at a time: two heavy checks that share a qubit run
   their whole ladders one after the other.  On every qubit the operations that do not commute
   keep the checks' definition order (the light checks, then the heavy ones in the layering's
   order), so the round is the checks run one after another in that order; C2 checks exactly
   that (`Sysc_templates.check_helper`), and L1 the timed round.
   Gidney2025's yoked block [[34969,194,44]]: 62 checks of 176 sites over 5,739 qubits; its
   round took 37,325 ns, four ladders of 8,800 ns in a row. *)
let heavy_route = ref false
let heavy_weight = 16

(* Optimization `local-rounds` (off by default; owner decision 2026-10-04): a syndrome round
   inside one patch is not routed.  The rule, general over codes and helpers: a two-qubit gate
   of a round helper whose two operands both lie in that helper's own patch extraction (a
   data qubit `dbase + i`, i < n of the helper's own code, in the helper's block register, or
   a check ancilla the helper requests itself) needs no route.  Every other two-qubit gate,
   in particular every gate with an operand outside the patch, still needs a completed route.
   P4 applies it (Sysc_syscall.patch_local); C4 (Sysc_check.syscalls) and L1
   (Sysc_listing.check_round) derive the same operand set from the helper's own name, code
   and requests, independently.  P2 is unchanged: the templates it chooses (and the route
   capacity that gates `layered-rounds`) are the same with the option on or off.
   SCOPE: the rule holds only for a helper whose checks each lie in one patch (`local_round`
   below, read from the code's declaration and the helper's phase alone): the code is one
   planar patch, or its block is tiled into equal planar patches and every check the helper
   measures is a face of one of them (a yoked block's inner phase).  A helper with a check that
   couples several patches, or reaches across its block (the yoked outer phase), keeps every
   route with the option on. *)
let local_rounds = ref false

(* `local-rounds`: are [checks], on a block of [n] data qubits, faces of w x w planar patches
   tiling the block?  Read from the declared `[[n,k,d]]` and `stab` rows only:
     - w * w divides n: tile t holds the block's data qubits t * w^2 .. (t + 1) * w^2 - 1 on its
       own w x w grid, offset r * w + c at row r, column c (the index convention of
       `Code.rotated_surface`, per tile);
     - every check's support is exactly the data qubits of one face (a, b), 0 <= a, b <= w, of
       one tile's grid: the grid points (r, c) with r in {a - 1, a} and c in {b - 1, b} (a face
       on the border keeps the points inside the grid), each qubit at most once;
     - no two checks have the same face of the same tile, so each check's measure qubit has a
       face of its own, at distance one from every data qubit it couples to.
   Such a round's two-qubit gates are each between a measure qubit and a data qubit of its own
   face (C2 holds every gate of a round helper to its check's template): the native
   nearest-neighbour couplers of one patch, which the owner's decision does not route.  A check
   over several tiles, a long-range check or two checks on one face is not one, and the rounds
   that measure it keep their routes.  No code is named: the test is the same function of the
   declaration for every code. *)
let faces_of_tiles ~(n : int) ~(w : int) (checks : Code.oper list) : bool =
  checks <> [] && n >= 1 && w >= 1 && n mod (w * w) = 0 &&
  let area = w * w in
  let faces : (int list, unit) Hashtbl.t = Hashtbl.create (2 * (w + 1) * (w + 1)) in
  for a = 0 to w do
    for b = 0 to w do
      let pts = List.concat_map (fun r -> List.filter_map (fun col ->
          if r >= 0 && r < w && col >= 0 && col < w then Some (r * w + col) else None) [ b - 1; b ])
          [ a - 1; a ] in
      if pts <> [] then Hashtbl.replace faces (List.sort compare pts) ()
    done
  done;
  let used : (int * int list, unit) Hashtbl.t = Hashtbl.create 64 in
  List.for_all (fun (s : Code.oper) ->
    let q = List.map fst s.Code.sites in
    let supp = List.sort_uniq compare q in
    List.length supp = List.length q && supp <> [] &&
    (let t = List.hd supp / area in
     List.for_all (fun x -> x >= 0 && x < n && x / area = t) supp &&
     let local = List.map (fun x -> x - t * area) supp in
     Hashtbl.mem faces local && not (Hashtbl.mem used (t, local))
     && (Hashtbl.replace used (t, local) (); true))) checks

(* One planar patch: w * w = n, every check of every phase a face of it. *)
let planar_patch (c : Code.block) : bool =
  let n = c.Code.n in
  let w = int_of_float (Float.round (sqrt (float_of_int n))) in
  w >= 1 && w * w = n && faces_of_tiles ~n ~w c.Code.stabs

(* The checks of round helper [name] (every check of its code, or its phase's) are faces of
   tiles of one width: the widths tried are every w >= 1 whose square divides n.  A code that is
   one planar patch passes with w * w = n; a yoked block's inner phase (its checks inside d x d
   patches laid out patch by patch) with w = d; its outer phase, whose checks join patches, with
   none. *)
let local_round (code : Code.block) (name : string) : bool =
  (* a contact variant's contacts reach the caller's cat qubits: it keeps its route *)
  not (Hashtbl.mem contact_variants name) &&
  let c = helper_code code name in
  let n = c.Code.n in
  let rec widths w acc = if w * w > n then acc else widths (w + 1) (if n mod (w * w) = 0 then w :: acc else acc) in
  let checks = helper_checks code name in
  List.exists (fun w -> faces_of_tiles ~n ~w checks) (widths 1 [])

(* `local-rounds`: the round helpers that keep every route in this compile.  L2b
   (Sysc_listing.round_blocks) did not prove that some call of each names one block of its code
   that the calling unit holds, so the rule does not apply to them: `Sysc.compile` compiles
   again with them here.  Empty unless that happened. *)
let routed_helpers : string list ref = ref []

(* `local-rounds` applies to round helper [name] (its own code, else the file's [code]). *)
let patch_local_helper (code : Code.block) (name : string) : bool =
  !local_rounds && is_round_helper name && not (List.mem name !routed_helpers)
  && local_round code name

(* C4's rule for unit [name]: the code to read the rule from, or None when the rule is off or the
   unit is a round helper that keeps its routes (C4 then requires a route for every gate of it). *)
let c4_local_rounds (code : Code.block) (name : string) : Code.block option =
  if !local_rounds && not (List.mem name !routed_helpers) then Some code else None

(* The file's code while `local-rounds` is on (set with it by `Sysc.compile`), for a pass that
   has no code at hand (P6's contract cap). *)
let local_rounds_code : Code.block option ref = ref None

let layer_ladders (stabs : Code.oper array) (orders : int list list)
    (ladder : int -> (int * char * prog) list) : int list * (int * int * prog) list =
  let best = ref None in
  List.iter (fun order ->
    let occupied = Hashtbl.create 4096 and last = Hashtbl.create 4096 in
    let placed = ref [] and depth = ref 0 in
    List.iter (fun j ->
      let used = Hashtbl.create 8 in
      let lb (q, c, _) = List.fold_left (fun m c' ->
        if c' = c then m else max m (Option.value ~default:0 (Hashtbl.find_opt last (q, c')))) 0 [ 'X'; 'Y'; 'Z' ] in
      let gates = List.stable_sort (fun a b -> compare (lb a) (lb b)) (ladder j) in
      List.iter (fun ((q, c, op) as g) ->
        let rec free t = if Hashtbl.mem used t || Hashtbl.mem occupied (q, t) then free (t + 1) else t in
        let t = free (lb g + 1) in
        Hashtbl.replace used t (); Hashtbl.replace occupied (q, t) ();
        Hashtbl.replace last (q, c) (max t (Option.value ~default:0 (Hashtbl.find_opt last (q, c))));
        depth := max !depth t;
        placed := (t, j, op) :: !placed) gates) order;
    match !best with
    | Some (d, _, _) when d <= !depth -> ()
    | _ -> best := Some (!depth, order, List.rev !placed)) orders;
  ignore stabs;
  match !best with
  | Some (_, order, placed) -> (order, List.stable_sort (fun (a, _, _) (b, _, _) -> compare a b) placed)
  | None -> ([], [])

(* The round helper: one round of every declared check on the block at `dbase`
   (in `data`, or in `ancilla` for a logical-ancilla block), check ancilla j at
   `abase + j`, outcome j at `syndrome[cbase + j]`.  Built frame-local: the
   printer adds `abase` and `cbase` (Sys_ast.extraction_body_for_export).
   With a check phase, one round of that phase's checks only: check j of the phase
   (declared check lo + j) at `abase + j`, its outcome at `syndrome[cbase + j]`. *)
let round_helper ?(phase : string option) (code : Code.block) ~(port : bool) : unit_ =
  let name = round_helper_name ?code:(code_tag code) ~port phase in
  let checks = Code.phase_checks code phase in
  let stabs = Array.of_list checks in
  let order = if !colour_rounds then colour_order ~checks code else List.init (Array.length stabs) Fun.id in
  let dq i = let e = fold (Add (Var "dbase", Lit i)) in if port then QP e else QD e in
  let grouped = !route_rounds &&
    (match !round_room name with
     | Some r -> r >= Array.length stabs | None -> true) in
  (* `heavy-route`: the heavy checks, in the round's order, when their qubits fit one route *)
  let heavy =
    if not (grouped && !heavy_route && !layered_rounds) || code.Code.n + Array.length stabs <= !route_capacity then []
    else begin
      let hs = List.filter (fun j -> List.length stabs.(j).Code.sites > heavy_weight) order in
      let qubits = Hashtbl.create 1024 in
      List.iter (fun j -> List.iter (fun i -> Hashtbl.replace qubits i ()) (Code.support stabs.(j))) hs;
      if hs <> [] && Hashtbl.length qubits + List.length hs <= !route_capacity then hs else []
    end in
  let body =
    if heavy <> [] then begin
      let anc j = QG ("c" ^ string_of_int j, Lit 0) in
      let part j = check_parts ~anc:(anc j) ~dq ~out:(BA (Syn, Lit j, Lit 1)) stabs.(j) in
      let is_heavy = Hashtbl.create 64 in
      List.iter (fun j -> Hashtbl.replace is_heavy j (part j)) heavy;
      let light = List.map (fun j -> (j, part j)) (List.filter (fun j -> not (Hashtbl.mem is_heavy j)) order) in
      let data_index (q : qubit) = match q with
        | QD e | QP e -> (match fold (Sub (e, Var "dbase")) with Lit i -> i | _ -> -1)
        | _ -> -1 in
      (* the Pauli each ladder gate applies to its data qubit *)
      let ladder j = let _, l, _ = Hashtbl.find is_heavy j in List.map (fun op -> match op with
        | Op (G2 (g, a, b)) when a = anc j -> (data_index b, (match g with "CNOT" -> 'X' | "CY" -> 'Y' | _ -> 'Z'), op)
        | Op (G2 (_, a, _)) -> (data_index a, 'Z', op)
        | _ -> refuse "a round ladder holds a non-gate operation") l in
      let support_key j = match Code.support stabs.(j) with [] -> 0 | l -> List.fold_left min max_int l in
      let by f = List.stable_sort (fun a b -> compare (f a) (f b)) heavy in
      let candidates = [ heavy; List.rev heavy; List.sort compare heavy; by support_key;
                         by (fun j -> - support_key j);
                         by (fun j -> (Code.uniform_kind stabs.(j) = Some Code.PZ, support_key j));
                         by (fun j -> (Code.uniform_kind stabs.(j) = Some Code.PX, support_key j)) ] in
      let horder, placed = layer_ladders stabs candidates ladder in
      let of_heavy j = Hashtbl.find is_heavy j in
      seq_all (List.map (fun (j, _) -> Def ("c" ^ string_of_int j, Lit 1, GPhys)) light
               @ List.concat_map (fun (_, (p, _, _)) -> p) light
               @ List.concat_map (fun (_, (_, l, _)) -> l) light
               @ List.concat_map (fun (_, (_, _, m)) -> m) light
               @ List.map (fun j -> Def ("c" ^ string_of_int j, Lit 1, GPhys)) horder
               @ List.concat_map (fun j -> let p, _, _ = of_heavy j in p) horder
               @ List.map (fun (_, _, op) -> op) placed
               @ List.concat_map (fun j -> let _, _, m = of_heavy j in m) horder)
    end else
    if grouped && !layered_rounds && code.Code.n + Array.length stabs <= !route_capacity then begin
      let n = Array.length stabs in
      let anc j = QG ("c" ^ string_of_int j, Lit 0) in
      let parts = Array.init n (fun j -> check_parts ~anc:(anc j) ~dq ~out:(BA (Syn, Lit j, Lit 1)) stabs.(j)) in
      let data_index (q : qubit) = match q with
        | QD e | QP e -> (match fold (Sub (e, Var "dbase")) with Lit i -> i | _ -> -1)
        | _ -> -1 in
      (* the Pauli each ladder gate applies to its data qubit *)
      let ladder j = let _, l, _ = parts.(j) in List.map (fun op -> match op with
        | Op (G2 (g, a, b)) when a = anc j -> (data_index b, (match g with "CNOT" -> 'X' | "CY" -> 'Y' | _ -> 'Z'), op)
        | Op (G2 (_, a, _)) -> (data_index a, 'Z', op)
        | _ -> refuse "a round ladder holds a non-gate operation") l in
      let support_key j = match Code.support stabs.(j) with [] -> 0 | l -> List.fold_left min max_int l in
      let by f = List.stable_sort (fun a b -> compare (f a) (f b)) (List.init n Fun.id) in
      let candidates = [ order; List.rev order; List.init n Fun.id; by support_key;
                         by (fun j -> - support_key j);
                         by (fun j -> (Code.uniform_kind stabs.(j) = Some Code.PZ, support_key j));
                         by (fun j -> (Code.uniform_kind stabs.(j) = Some Code.PX, support_key j)) ] in
      let order, placed = layer_ladders stabs candidates ladder in
      seq_all (List.map (fun j -> Def ("c" ^ string_of_int j, Lit 1, GPhys)) order
               @ List.concat_map (fun j -> let p, _, _ = parts.(j) in p) order
               @ List.map (fun (_, _, op) -> op) placed
               @ List.concat_map (fun j -> let _, _, m = parts.(j) in m) order)
    end else
    if grouped then begin
      let parts = List.map (fun j ->
        (j, check_parts ~anc:(QG ("c" ^ string_of_int j, Lit 0)) ~dq ~out:(BA (Syn, Lit j, Lit 1)) stabs.(j))) order in
      seq_all (List.map (fun (j, _) -> Def ("c" ^ string_of_int j, Lit 1, GPhys)) parts
               @ List.concat_map (fun (_, (p, _, _)) -> p) parts
               @ List.concat_map (fun (_, (_, l, _)) -> l) parts
               @ List.concat_map (fun (_, (_, _, m)) -> m) parts)
    end else
    seq_all (List.map (fun j ->
    let h = stabs.(j) in
    let a = "c" ^ string_of_int j in
    seq_all
      [ Def (a, Lit 1, GPhys)
      ; check_circuit ~anc:(QG (a, Lit 0)) ~dq ~out:(BA (Syn, Lit j, Lit 1)) h ]) order) in
  { uname = name
  ; uformals = [ "dbase"; "abase"; "cbase" ]
  ; ubody = body
  ; uprogram = false }

(* The round helper a name denotes: its register, its code (multi-code files; else [default]) and
   its phase. *)
let rec round_helper_named (default : Code.block) (name : string) : unit_ =
  match Hashtbl.find_opt contact_variants name with
  | Some (base, contacts) ->
      (* the base round with its contacts first *)
      let u = round_helper_named default base in
      let port = match round_helper_info base with Some k -> k.hport | None -> false in
      let dq i = let e = fold (Add (Var "dbase", Lit i)) in if port then QP e else QD e in
      let ops = List.map (fun (g, i, j) -> Op (G2 (g, QP (fold (Add (Var "kbase", Lit j))), dq i))) contacts in
      { u with uname = name; uformals = u.uformals @ [ "kbase" ]; ubody = seq_all (ops @ [ u.ubody ]) }
  | None ->
  match round_helper_info name with
  | Some k ->
      let u = round_helper ?phase:k.hphase (helper_code default name) ~port:k.hport in
      if u.uname <> name then refuse "`%s` names no round helper of this file's codes" name;
      u
  | None -> refuse "`%s` is not a round helper" name

(* The variant of round helper [base] with [contacts], registered *)
let contact_variant (base : string) (contacts : (string * int * int) list) : string =
  let rec name k =
    let n = Printf.sprintf "%s__ct%07x%s" base (Hashtbl.hash (base, contacts) land 0xfffffff)
        (if k = 0 then "" else string_of_int k) in
    match Hashtbl.find_opt contact_variants n with
    | Some (b, c) when b = base && c = contacts -> n
    | Some _ -> name (k + 1)
    | None -> Hashtbl.replace contact_variants n (base, contacts); n in
  name 0

(* The qubits a program names, and whether it reaches others this does not read (a call, a magic state,
   a route). *)
let prog_qubits (p : prog) : qubit list * bool =
  let qs = ref [] and opaque = ref false in
  let rec go = function
    | Skip -> ()
    | Op (G1 (_, q)) | Op (Meas (_, q, _)) -> qs := q :: !qs
    | Op (G2 (_, a, b)) -> qs := a :: b :: !qs
    | Op (Frame (_, sites)) | Op (Rotate (_, _, _, _, _, sites)) -> List.iter (fun (q, _) -> qs := q :: !qs) sites
    | Op (Premise (_, q, _)) -> qs := List.rev_append q !qs
    | Op (Magic _) | Op (Route _) -> opaque := true
    | Op _ -> ()
    | Seq (a, b) -> go a; go b
    | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> go b
    | Cases (_, arms) -> List.iter (fun (_, b) -> go b) arms
    | Call _ | Def _ | IDef _ -> opaque := true in
  go p; (!qs, !opaque)

(* `contact-rounds`, on a fused trip [rest] (the product check without the cat's preparation) and
   [rounds] (the blocks' rounds): each contact of [rest] with a block whose round [rounds] calls at
   its top level moves into that call's variant.  Returns (pre, rounds', post): [pre] the rest's
   statements that touch a block (the members' contacts), [post] those that touch none (the root's
   read-out, the cat's reads), which commute with the rounds; None when nothing moves or a
   statement's order cannot be kept. *)
let contact_trip (e : env) ~(rest : prog) ~(rounds : prog) : (prog * prog * prog) option =
  if not !contact_rounds then None else
  let calls = List.filter_map (function
      | Call (h, [ db; _; _ ]) when is_round_helper h && not (Hashtbl.mem contact_variants h) ->
          let port = match round_helper_info h with Some k -> k.hport | None -> false in
          Some (h, db, port, (helper_code e.code h).Code.n)
      | _ -> None) (items rounds) in
  (* a qubit's address as a round call names its block: data[x], or a port group's element *)
  let address = function
    | QD x -> Some (false, x)
    | QP x -> Some (true, x)
    | QG (g, x) -> Some (true, fold (Add (Var (base_var g), x)))
    | QA _ -> None in
  let diff x db = try Some (Sysc_lin.fsub (Sysc_lin.form_of x) (Sysc_lin.form_of db)) with _ -> None in
  let site_of q = match address q with
    | Some (port, x) ->
        List.find_map (fun (h, db, p, n) ->
          if p <> port then None else
          match diff x db with Some ([], i) when i >= 0 && i < n -> Some (h, i) | _ -> None) calls
    | None -> None in
  (* may a qubit lie in a block a round of [rounds] names: provably inside one, or not provably outside *)
  let may_touch q = match q, address q with
    | QG (g, _), Some (_, x) ->
        List.exists (fun (_, db, p, n) -> p && (match diff x db with
          | Some ([], i) -> i >= 0 && i < n
          | Some _ -> List.mem (base_var g) (expr_vars db)
          | None -> true)) calls
    | (QD _ | QP _), Some (port, x) ->
        List.exists (fun (_, db, p, n) -> p = port && (match diff x db with
          | Some ([], i) -> i >= 0 && i < n
          | _ -> true)) calls
    | _ -> false in
  let contact = function
    | Op (G2 (("CNOT" | "CZ" | "CY") as g, (QG (cg, ci) as k), q)) when site_of k = None ->
        Option.map (fun (h, i) -> (h, (g, i, cg, ci))) (site_of q)
    | _ -> None in
  let its = items rest in
  let moved = List.filter_map contact its in
  if moved = [] then None else
  let others = List.filter (fun it -> contact it = None) its in
  (* the statements that reach a block a round names, then those that do not: their order is kept *)
  let touches it = let qs, opaque = prog_qubits it in opaque || List.exists may_touch qs in
  let rec split pre = function
    | it :: rest when touches it -> split (it :: pre) rest
    | rest -> (List.rev pre, rest) in
  let pre, post = split [] others in
  if List.exists touches post then None else
  (* a statement of [pre] that may reach a moved call's block: nothing moves *)
  let moved_calls = List.sort_uniq compare (List.map fst moved) in
  let clash it = let qs, _ = prog_qubits it in
    List.exists (fun q -> match address q with
      | Some (port, x) -> List.exists (fun (h, db, p, n) ->
          List.mem h moved_calls && p = port && (match diff x db with
            | Some ([], i) -> i >= 0 && i < n
            | Some (_, _) -> (match q with QG (g, _) -> List.mem (base_var g) (expr_vars db) | _ -> true)
            | None -> true)) calls
      | None -> false) qs in
  if List.exists clash pre then None else
  (* per call: one cat group, offsets from the least *)
  let per = List.map (fun h ->
      let cs = List.filter_map (fun (h', c) -> if h' = h then Some c else None) moved in
      let groups = List.sort_uniq compare (List.map (fun (_, _, cg, _) -> cg) cs) in
      match groups, cs with
      | [ cg ], (_, _, _, c0) :: _ ->
          let off c = match diff c c0 with Some ([], k) -> Some k | _ -> None in
          let offs = List.map (fun (g, i, _, ci) -> Option.map (fun k -> (g, i, k, ci)) (off ci)) cs in
          if List.mem None offs then None else
          let offs = List.map Option.get offs in
          let lo = List.fold_left (fun m (_, _, k, _) -> min m k) max_int offs in
          let _, _, _, cmin = List.find (fun (_, _, k, _) -> k = lo) offs in
          let contacts = List.map (fun (g, i, k, _) -> (g, i, k - lo)) offs in
          if List.length (List.sort_uniq compare (List.map (fun (_, _, j) -> j) contacts)) <> List.length contacts then None
          else Some (h, (contacts, fold (Add (Var (base_var cg), cmin))))
      | _ -> None) moved_calls in
  if List.mem None per then None else
  let per = List.map Option.get per in
  let rounds' = seq_all (List.map (function
      | Call (h, [ db; ab; cb ]) as c when List.mem_assoc h per ->
          (match List.assoc_opt h per with
           | Some (contacts, kbase) ->
               let v = contact_variant h contacts in
               if not (List.mem v e.helpers) then e.helpers <- e.helpers @ [ v ];
               Call (v, [ db; ab; cb; kbase ])
           | None -> c)
      | it -> it) (items rounds)) in
  Some (seq_all pre, rounds', seq_all post)

let use_helper (e : env) (name : string) =
  if not (List.mem name e.helpers) then e.helpers <- e.helpers @ [ name ]

(* The decode of `rounds` complete syndrome rounds of invented group `syn` from element
   `off`, as decoder jobs whose input fits the classical bandwidth times the decoder
   latency (Decode_batch, the rule R2 applies; owner decision 2026-10-01).  When one round
   alone exceeds that product, each job is one round.  Authored decodes are not split. *)
(* the most decode jobs a re-encoding writes out instead of looping over them *)
let job_unroll = 64

(* `per`: the checks of one round, every declared check unless a check phase's round is
   decoded (YOKED_COLD_STORAGE_PROPOSAL.md, P3). *)
let job_limit ?per (e : env) : int =
  let m = e.machine in
  let per = match per with Some p -> p | None -> per_round e in
  match Decode_batch.rounds_per_job ~bits_per_us:m.Sysc_machine.classical_bw
      ~latency_ns:m.Sysc_machine.decoder_ns ~checks:per with Ok l -> l | Error _ -> 1

let decode_jobs ?per (e : env) (rounds : idx) (syn : string) (off : idx) : prog =
  let limit = job_limit ?per e in
  let per = match per with Some p -> p | None -> per_round e in
  match fold rounds with
  | Lit 0 -> Skip
  | Lit r when r <= limit -> Op (Decode (Lit r, [ BI (syn, off, Lit (r * per)) ], None))
  | Lit r ->
      seq_all (List.init (Decode_batch.count r limit) (fun j ->
        let size = Decode_batch.size r limit j in
        Op (Decode (Lit size, [ BI (syn, fold (Add (off, Lit (j * limit * per))), Lit (size * per)) ], None))))
  | r ->
      (* r / limit full jobs (every trip alike, so the loop needs no trip clock), then the
         remainder r % limit as one more job when it is nonzero *)
      let j = fresh e "rv_job" in
      let full = fold (Div (r, Lit limit)) and rest = fold (Mod (r, Lit limit)) in
      let tail = fold (Add (off, Mul (full, Lit (limit * per)))) in
      seq_all
        [ For (j, Lit 0, full,
            Op (Decode (Lit limit, [ BI (syn, fold (Add (off, Mul (Var j, Lit (limit * per)))), Lit (limit * per)) ], None)))
        ; when_present e (fold (Sub (Lit 1, Sub (Lit 1, rest))))
            (Op (Decode (rest, [ BI (syn, tail, fold (Mul (rest, Lit per))) ], None))) ]

(* `--maintenance explicit` (owner decision 2026-10-01; R2's rule): while an extraction runs
   `rounds` rounds, every other block of the unit's data register gets the same rounds of its
   checks, decoded in jobs, so an idle block is not left uncorrected.  [covered] lists the
   extracted blocks with the presence of each.  The machine then needs no background
   maintenance service. *)
let explicit_maintenance = ref false

(* The idle patch indices of [0, count), as disjoint ranges between the covered indices
   (R2's `idle_segments`): [0, min e) and, for each first occurrence e_i, [e_i + 1, next_i)
   with next_i the least covered index above e_i, or count.  Monus arithmetic makes the
   ranges correct for any order, repetition, or index at or above count. *)
let idle_segments (count : idx) (excl : idx list) : (idx * idx) list =
  let sub a b = fold (Sub (a, b)) and add a b = fold (Add (a, b)) and mul a b = fold (Mul (a, b)) in
  let gt a b = sub (Lit 1) (sub (Lit 1) (sub a b)) in
  let lower a b = sub a (sub a b) in
  let indexed = List.mapi (fun i x -> (i, x)) excl in
  let segment (i, x) =
    let first = List.fold_left (fun acc (j, f) ->
      if j >= i then acc else mul acc (add (gt f x) (gt x f))) (Lit 1) indexed in
    let next = List.fold_left (fun acc (j, f) ->
      if j = i then acc else lower acc (sub count (mul (gt f x) (sub count f)))) count indexed in
    let lo = add x (Lit 1) in
    (lo, add lo (mul first (sub next lo))) in
  (Lit 0, List.fold_left lower count excl) :: List.map segment indexed

(* The scheduled span (ns) of each round helper of a multi-code file, compiled on its own before
   P2 when maintenance is explicit (Sysc.compile; the same passes as an emitted helper). *)
let helper_spans : (string, int) Hashtbl.t = Hashtbl.create 16
let helper_span (name : string) : int =
  match Hashtbl.find_opt helper_spans name with
  | Some s -> s
  | None -> refuse "explicit maintenance of a multi-code file needs the scheduled span of the round \
                    helper `%s`, and it was not compiled" name

(* ceil(rounds * wall / span): the rounds of a helper of span [span] that cover [rounds] rounds of
   span [wall]; exactly [rounds] when the spans are equal. *)
let covering_rounds (rounds : idx) ~(wall : idx) ~(span : int) : idx =
  if fold wall = Lit span then rounds
  else fold (Div (Add (Mul (rounds, wall), Lit (span - 1)), Lit (max 1 span)))

(* What the idle cadence of one multi-code extraction assumed about the schedule: the loops of
   its slots (by binder) end within [cc_wall] ns of the first one's start.  Checked on the
   scheduled units after P6 (Sysc.compile, "C6 idle cadence"): the scheduler places the slot
   loops, P2 does not. *)
type cadence_cert = { cc_unit : string; cc_loops : string list; cc_wall : idx }
let cadence_certs : cadence_cert list ref = ref []

(* Explicit maintenance of one register of blocks of [code]: [count] blocks from patch
   [data_base], block at patch p addressed at [address p].  [wall] (multi-code files only): the
   scheduled span of one extraction round, the sum of the spans of the helpers its slots run
   (the scheduler runs the slot loops one after another); an idle block then gets the rounds of
   its own helpers that cover the extraction's wall time, rounds * wall, instead of [rounds]
   (R2's rule, still the single-code one: there every span is the same). *)
let maintain_register ?phase ?wall (e : env) ~(code : Code.block) ~(count : idx) ~(data_base : idx)
    ~(address : idx -> idx) (rounds : idx) (covered : (idx * idx) list) : prog =
      if fold rounds = Lit 0 || fold count = Lit 0 then Skip else begin
        (* a block whose slot is surely present is covered; one under a symbolic presence is
           maintained too (an over-count, never an omission) *)
        let excl = List.filter_map (fun (present, x) ->
            if fold present = Lit 1 then Some (fold (Sub (x, data_base))) else None) covered in
        (* `trips` rounds of `helper` (`per` checks each) on every block but `excl`, decoded
           in jobs *)
        let maintain ~helper ~per ~trips excl =
          let width = fold (Mul (trips, Lit per)) in
          let syn = fresh e "s" and work = fresh e "w" in
          let block (pi : idx) =
            let v = fresh e "rv_maint_round" in
            let patch = fold (Add (data_base, pi)) and off = fold (Mul (pi, width)) in
            seq_all
              [ For (v, Lit 0, trips,
                  Call (helper,
                    [ address patch
                    ; fold (Add (Add (Var (base_var work), off), Mul (Var v, Lit per)))
                    ; fold (Add (Add (Var (base_var syn), off), Mul (Var v, Lit per))) ]))
              ; decode_jobs ~per e trips syn off ] in
          let defs = [ IDef (syn, fold (Mul (count, width)), Syn)
                     ; Def (work, fold (Mul (count, width)), GFrame) ] in
          match excl with
          | [ x ] ->
              (* one covered block, inside the register (it is one of its blocks): count - 1
                 trips, trip q maintaining block q + [q >= x], so the loop's length does not
                 move with x *)
              let q = fresh e "rv_maint_slot" in
              let skip = fold (Sub (Lit 1, Sub (Lit 1, Sub (Add (Var q, Lit 1), x)))) in
              seq_all (defs @ [ For (q, Lit 0, fold (Sub (count, Lit 1)),
                                  block (fold (Add (Var q, skip)))) ])
          | _ ->
              seq_all (defs @ List.filter_map (fun (lo, hi) ->
                  if fold (Sub (hi, lo)) = Lit 0 then None
                  else let p = fresh e "rv_maint_patch" in Some (For (p, lo, hi, block (Var p))))
                  (idle_segments count excl)) in
        let tag = code_tag code in
        match code.Code.phases with
        | [] ->
            let helper = round_helper_name ?code:tag ~port:false None in
            use_helper e helper;
            let trips = match wall with
              | None -> rounds
              | Some wall -> covering_rounds rounds ~wall ~span:(helper_span helper) in
            maintain ~helper ~per:(Code.check_count code) ~trips excl
        | phases ->
            (* A phased code (YOKED_COLD_STORAGE_PROPOSAL.md, P3): each phase with its own round
               helper and decode jobs.  A period-1 phase runs every one of the `rounds` rounds;
               a phase of period P runs once every P rounds, at rounds 0, P, 2P, ... below
               `rounds`: ceil(rounds / P) times, so a short extraction still maintains it (an
               over-count, never an omission).  The extracted blocks are covered only for the
               phase the extraction measures (all phases when it measures every check).
               With [wall] (multi-code), `rounds` above is counted in base rounds: the period-1
               phase's (else the phase with the shortest helper, which counts the most rounds),
               ceil(rounds * wall / its span) of them; so an extraction of another phase, or of
               every check, keeps the cadence its own wall time asks for. *)
            let base_rounds = match wall with
              | None -> rounds
              | Some wall ->
                  let span (ph : Code.phase) =
                    helper_span (round_helper_name ?code:tag ~port:false (Some ph.Code.pname)) in
                  let base = match List.find_opt (fun (ph : Code.phase) -> fold ph.Code.period = Lit 1) phases with
                    | Some ph -> span ph
                    | None -> List.fold_left (fun m ph -> min m (span ph)) max_int phases in
                  covering_rounds rounds ~wall ~span:base in
            seq_all (List.map (fun (ph : Code.phase) ->
              let helper = round_helper_name ?code:tag ~port:false (Some ph.Code.pname) in
              use_helper e helper;
              let per = List.length (Code.phase_checks code (Some ph.Code.pname)) in
              let trips = match fold ph.Code.period with
                | Lit 1 -> base_rounds
                | p -> fold (Div (Add (base_rounds, Sub (p, Lit 1)), p)) in
              let covers = match phase with None -> true | Some q -> q = ph.Code.pname in
              maintain ~helper ~per ~trips (if covers then excl else [])) phases)
      end

let idle_maintenance ?phase (e : env) (rounds : idx) (covered : (idx * idx) list) : prog =
  match e.data_count with
  | _ when not !explicit_maintenance -> Skip
  | None -> Skip
  | Some count ->
      maintain_register ?phase e ~code:e.code ~count ~data_base:e.data_base
        ~address:(fun patch -> fold (Mul (patch, Lit (n_of e)))) rounds covered

(* Multi-code (P2-sys): every data family of the unit, with its own code's helpers and cadence;
   [covered] names each extracted block's family.  A family's patches are its global indices
   (Qec_families: every gadget keeps the global binding), so its register starts at patch 0. *)
let idle_maintenance_families ?phase (e : env) ~(wall : idx) (rounds : idx)
    (covered : (string * idx * idx) list) : prog =
  if not !explicit_maintenance then Skip else
  match e.families with
  | None -> Skip
  | Some fs ->
      seq_all (List.map (fun (fam, count) ->
        let code = code_of_family e fam in
        let address patch = family_address e
            { Qec_ast.lfam = fam; patch; logical = Lit 0; lkind = Qppm_ast.Z; bound_depth = 0; lsel = None } in
        ignore fs;
        maintain_register ?phase ~wall e ~code ~count ~data_base:(Lit 0) ~address rounds
          (List.filter_map (fun (f, present, x) -> if f = fam then Some (present, x) else None) covered))
        e.family_counts)

(* The binder of `reencode`'s round loops; the scheduler's `late-prep` knows them by it. *)
let reencode_binder = "rv_round"

(* `r` rounds of the declared checks on one block, into fresh invented syndrome
   bits, and their decode: the re-encoding after a preparation or a destructive
   read.  The workspace is a frame the helper requests from.  [code]: the block's code (the
   file's one code, or in a multi-code file its family's). *)
let reencode ?code (e : env) ~(port : bool) (base : idx) : prog =
  let code = Option.value ~default:e.code code in
  let r = Code.rounds code and per = Code.check_count code in
  let helper = round_helper_name ?code:(code_tag code) ~port None in
  use_helper e helper;
  let syn = fresh e "s" and work = fresh e "w" and v = fresh e reencode_binder in
  let round at = Call (helper,
      [ base
      ; fold (Add (Var (base_var work), Mul (at, Lit per)))
      ; fold (Add (Var (base_var syn), Mul (at, Lit per))) ]) in
  let limit = job_limit ~per e in
  let body =
    if r <= limit then
      [ For (v, Lit 0, Lit r, round (Var v)); decode_jobs ~per e (Lit r) syn (Lit 0) ]
    else begin
      (* job by job, each job's rounds then its decode, so one job's decode can run while
         the next job's rounds do *)
      let j = fresh e "rv_job" and full = r / limit and rest = r mod limit in
      let job (jx : idx) =
        seq_all
          [ For (v, Lit 0, Lit limit, round (Add (Mul (jx, Lit limit), Var v)))
          ; Op (Decode (Lit limit, [ BI (syn, fold (Mul (jx, Lit (limit * per))), Lit (limit * per)) ], None)) ] in
      (* a few jobs are written out, so they share one segment and a job's decode can run
         beside the next job's rounds; `unroll-small` keeps longer loops whole *)
      (if full <= job_unroll then List.init full (fun i -> job (Lit i))
       else [ For (j, Lit 0, Lit full, job (Var j)) ])
      @ (if rest = 0 then [] else
         let w = fresh e reencode_binder in
         [ For (w, Lit 0, Lit rest, round (Add (Lit (full * limit), Var w)))
         ; Op (Decode (Lit rest, [ BI (syn, Lit (full * limit * per), Lit (rest * per)) ], None)) ])
    end in
  seq_all ([ IDef (syn, Lit (r * per), Syn); Def (work, Lit (r * per), GFrame) ] @ body)

(* ---- statements ---- *)

let expand_merge (e : env) (tgt : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : prog =
  if tgt = [] then refuse "canonical surgery requires a nonempty Pauli product";
  (* multi-code: the most rounds any participating code needs (Qec_families.rounds, as R1 sizes
     the merge's bands) *)
  let r = if e.families = None then rounds_of e else Qec_families.rounds (code_of_family e) tgt in
  require_width "canonical surgery ancilla" m.manc (Lit 1);
  require_width "canonical surgery check workspace" m.mcheck_anc (Lit (2 * r));
  require_width "canonical surgery outcomes" m.mout (Lit (2 * r));
  let gh, oh = anc_group e m.manc and gc, oc = anc_group e m.mcheck_anc in
  let helper = QG (gh, oh) in
  let s = fresh e "rv_s" in
  let chk j = QG (gc, fold (Add (oc, Add (Mul (Var s, Lit 2), Lit j)))) in
  let out j = BQ (Rec, fold (Add (m.mout.lo, Add (Mul (Var s, Lit 2), Lit j))), Lit 1) in
  let c0 = chk 0 and c1 = chk 1 in
  let nf = List.length tgt in
  (* the controlled ladder of representative j of factor f, inlined *)
  let inline ?(ctl = c0) f j =
    let row = factor_row (factor_code e f) f.Qec_ast.lkind j in
    let gates = List.map (fun (q, p) ->
      Op (G2 (ctrl_gate p, ctl, block_qubit e f q))) row.Code.sites in
    let sign = if row.Code.negative then [ Op (G1 ("Z", ctl)) ] else [] in
    seq_all (gates @ sign) in
  (* `fan-ladders`: one workspace for the merge's fanned calls, defined before its rounds (each
     call returns it to |0>) *)
  let fan_ws = ref None in
  (* a symbolic index calls the representative helper with the check qubit and block *)
  let dispatch f l =
    check_family e f;
    let port = is_port f in
    let code = factor_code e f in
    let cq = match c0 with QG (g, x) -> fold (Add (Var (base_var g), x)) | _ -> assert false in
    let width = if !fan_ladders then fan_width code f.Qec_ast.lkind else 1 in
    if width > 1 then begin
      let name = fan_name ?tag:(code_tag code) f.Qec_ast.lkind ~port in
      need_helper (lazy (fan_helper code f.Qec_ast.lkind ~port)) name;
      let g = match !fan_ws with
        | Some (g, w) -> fan_ws := Some (g, max w width); g
        | None -> let g = fresh e "fanw" in fan_ws := Some (g, width); g in
      Call (name, [ l; cq; block_base e f; Var (base_var g) ])
    end else begin
      let name = ladder_name ?tag:(code_tag code) f.Qec_ast.lkind ~port in
      need_helper (lazy (ladder_helper code f.Qec_ast.lkind ~port)) name;
      Call (name, [ l; cq; block_base e f ])
    end in
  let round_of ladders =
    seq_all ([ Op (G1 ("H", c0)) ] @ ladders
             @ [ Op (G2 ("CNOT", c0, helper)) ] @ [ Op (Meas (Sys_ast.BX, c0, out 0))
               ; Op (G1 ("H", c1)); Op (G2 ("CNOT", c1, helper)); Op (Meas (Sys_ast.BX, c1, out 1)) ]) in
  (* The cat version of a round: `m` cat qubits (root 0, member u at 1 + u), `fixed` the
     fixed factors' ladders from a control, `member_ladders` the members' from theirs. *)
  let cat_round ?hoisted ~(rg : string) ~(m : idx) ~(layers : idx) (fixed : qubit -> prog list) (member_ladders : (idx -> qubit) -> prog) =
    (* a hoisted cat: every round's cat qubits in one group defined before the rounds, round s
       at offset s * m *)
    let g, at = match hoisted with
      | Some g -> g, (fun i -> fold (Add (Mul (Var s, m), i)))
      | None -> fresh e "cat", (fun i -> fold i) in
    let k i = QG (g, at i) in
    let root = k (Lit 0) in
    let l = fresh e "rv_layer" and i = fresh e "rv_cat" in
    let step = (ensure_cat_table (); Arr (cat_pow_table, Var l)) in
    (* layer l: CNOT k_i -> k_{i + 2^l} for i < 2^l while i + 2^l < m *)
    Hashtbl.replace independent_binders i ();
    let literal = match fold m, fold layers with Lit mm, Lit ll -> Some (mm, ll) | _ -> None in
    (* a literal cat is written out: one run, so P4 gives the whole round one route *)
    let prep = match literal with
      (* a wide literal cat stays one loop per layer: the scheduler packs each as one item *)
      | Some (mm, ll) when mm > 64 && !seam_layer ->
          seq_all (List.init ll (fun lv ->
            let i = fresh e "rv_cat" and st = 1 lsl lv in
            Hashtbl.replace independent_binders i ();
            For (i, Lit 0, Lit (min st (max 0 (mm - st))),
              Op (G2 ("CNOT", k (Var i), k (Add (Var i, Lit st)))))))
      | Some (mm, ll) ->
          seq_all (List.concat_map (fun lv -> List.filter_map (fun iv ->
            if iv + (1 lsl lv) < mm then Some (Op (G2 ("CNOT", k (Lit iv), k (Lit (iv + (1 lsl lv))))))
            else None) (List.init (1 lsl lv) Fun.id)) (List.init ll Fun.id))
      | None ->
          (* i < min(2^l, m - 2^l), as a loop bound (min(a, b) = a - (a - b)): no trip reaches
             past the cat, so no footprint does (a 0/1 guard kept the trips, and the VM's
             all-taken envelope of the guarded CNOTs ran 2^L - m past the band) *)
          For (l, Lit 0, layers,
            For (i, Lit 0, fold (Sub (step, Sub (step, Sub (m, step)))),
              Op (G2 ("CNOT", k (Var i), k (Add (Var i, step)))))) in
    let r = fresh e "rv_catm" in
    let read x = Op (Meas (Sys_ast.BX, k x, BI (rg, fold (Add (Mul (Var s, m), x)), Lit 1))) in
    let reads = match literal with
      | Some (mm, _) when mm <= 64 || not !seam_layer -> seq_all (List.init mm (fun x -> read (Lit x)))
      | _ ->
          if !seam_layer then Hashtbl.replace independent_binders r ();
          For (r, Lit 0, m, read (Var r)) in
    let preparation = seq_all [ Op (G1 ("H", root)); prep ] in
    let checks = seq_all (fixed root
             @ [ member_ladders (fun u -> k (Add (Lit 1, u)))
               ; Op (G2 ("CNOT", root, helper))
               ; reads
               ; Op (G1 ("H", c1)); Op (G2 ("CNOT", c1, helper)); Op (Meas (Sys_ast.BX, c1, out 1)) ]) in
    seam_cat := Some (s, preparation);
    seq_all ((if hoisted = None then [ Def (g, m, GPhys) ] else []) @ [ preparation; checks ]) in
  (* The rounds of a cat check: each round's m cat bits go to one invented band for the
     whole merge; after the rounds one decode reads it (a record parity consumes decoded
     records only), and one parity per round writes the declared outcome.  The merge's own
     decode of its outcome band comes after its extraction, so this decode runs beside it. *)
  let cat_loop ~(m : idx) ~(layers : idx) fixed member_ladders : prog * prog =
    let rg = fresh e "catrec" and pv = fresh e "rv_catp" in
    let total = fold (Mul (Lit r, m)) in
    (* a cat of symbolic size is allocated once for all rounds: its layers stay loops, and a
       loop that also allocated them was beyond the VM's summary (DOUBLE_ALLOCATION) *)
    let hoisted = match fold m with Lit _ when not !seam_rounds -> None | _ -> Some (fresh e "cat") in
    ( seq_all
        ((match hoisted with
          (* `seam-rounds` names the next trip's cat inside a trip: C4 reads (s + 1) * m + i with s < r *)
          | Some g when !seam_rounds -> [ Def (g, fold (Mul (Lit (r + 1), m)), GPhys) ]
          | Some g -> [ Def (g, total, GPhys) ]
          | None -> [])
         @ [ IDef (rg, total, Rec)
           ; For (s, Lit 0, Lit r, cat_round ?hoisted ~rg ~m ~layers fixed member_ladders) ])
    , seq_all
        [ Op (Decode (Lit r, [ BI (rg, Lit 0, total) ], None))
        ; For (s, Lit 0, Lit r,
            Op (Parity (pv, m, Lit 1, [ BI (rg, fold (Add (Mul (Var s, m), Var pv)), Lit 1) ], out 0, m))) ] ) in
  (* A symbolic factor is instantiated at a representative distinct from every other
     symbolic factor's on a syntactically equal block, so the simulated product is not
     trivially the identity (P0 P0 = I). *)
  let reps =
    let used = ref [] in
    List.map (fun f -> match fold f.Qec_ast.logical with
      | Lit j -> (f, j, None)
      | l ->
          let key = (is_port f, (if e.families = None then "" else f.Qec_ast.lfam), Sysc_lin.canon_key f.Qec_ast.patch) in
          let j = List.length (List.filter (( = ) key) !used) in
          used := key :: !used;
          if j >= (factor_code e f).Code.k then
            refuse "`%s`: a merge names more symbolic factors on one block than the code has logical qubits"
              e.unit_name;
          (f, j, Some l)) tgt in
  (* `fan-literals`: in a merge that dispatches a symbolic factor, a literal factor whose row the
     fan tree shortens is measured by the fan tree inline, on a workspace group of its own (not
     the fan calls' workspace, which nothing else may touch), defined before the rounds.  The
     certificate carries the same tree, so C2 simulates what is emitted.  A merge of literal
     factors only is left to the cat check or the inline ladder, as without the option. *)
  let mixed = List.exists (fun (_, _, sym) -> sym <> None) reps in
  let lit_ws = ref None in
  let fanned (f, j, sym) =
    !fan_literals && !fan_ladders && mixed && sym = None
    && fan_size (List.length (factor_row (factor_code e f) f.Qec_ast.lkind j).Code.sites) > 1 in
  let inline_fan f j =
    let row = factor_row (factor_code e f) f.Qec_ast.lkind j in
    let m = fan_size (List.length row.Code.sites) in
    let g = match !lit_ws with
      | Some (g, w) -> lit_ws := Some (g, max w m); g
      | None -> let g = fresh e "fanl" in lit_ws := Some (g, m); g in
    fan_tree ~ctl:c0 ~cw:(fun i -> QG (g, Lit i)) ~site:(block_qubit e f) row in
  let literal_ladder ((f, j, _) as r) = if fanned r then inline_fan f j else inline f j in
  let ladders = List.mapi (fun fi ((f, j, sym) as r) ->
    match sym with None -> literal_ladder r | Some l -> dispatch f l) reps in
  (* the literal fan trees' workspace, defined before a loop of rounds *)
  let with_lit_ws (p : prog) = match !lit_ws with Some (g, w) -> seq (Def (g, Lit w, GPhys)) p | None -> p in
  (* A parametric family (`* PROD v from lo to hi if mask . F`): the same check also carries
     the ladder of every member whose mask is 1 (one joint check, as R2 lowers it).  A member
     names its representative by a literal index. *)
  let member (fn : Qec_ast.fan) (at : idx) =
    let sub e = fold (subst_idx [ (fn.Qec_ast.fbinder, at) ] e) in
    let f = { fn.Qec_ast.ffactor with Qec_ast.patch = sub fn.Qec_ast.ffactor.Qec_ast.patch
                                    ; logical = sub fn.Qec_ast.ffactor.Qec_ast.logical } in
    (* a symbolic index (a code with several logicals per block) is dispatched: None *)
    let j = match fold f.Qec_ast.logical with Lit j -> Some j | _ -> None in
    (f, j, sub fn.Qec_ast.fmask) in
  let member_ladder f j = match j with Some j -> inline f j | None -> dispatch f f.Qec_ast.logical in
  let fan_ladder = match m.Qec_ast.mfan with
    | None -> []
    | Some fn ->
        let v = fresh e "rv_fan" in
        let f, j, _ = member fn (Var v) in
        [ For (v, fn.Qec_ast.flo, fn.Qec_ast.fhi, member_present e fn (Var v) (member_ladder f j)) ] in
  let ladders = ladders @ fan_ladder in
  e.seam <- Some { helper; parity = BQ (Rec, fold (Add (m.mout.lo, Lit (2 * (r - 1)))), Lit 2)
                 ; target = tgt; mname = Some m.mname; fan = m.Qec_ast.mfan; more_helpers = [] };
  (* cat checks: a family merge whose fixed factors name literal representatives *)
  let cat = match m.Qec_ast.mfan with
    | Some fn when !cat_checks && List.for_all (fun (_, _, sym) -> sym = None) reps
                   && (let _, j, _ = member fn fn.Qec_ast.flo in j <> None) && members_injective ~unit_name:e.unit_name fn -> Some fn
    | _ -> None in
  let fixed_from root = List.map (fun (f, j, _) -> inline ~ctl:root f j) reps in
  (* `seam-layer`: the gates of the fixed factors and of one member, each site from a cat qubit of its own:
     the root carries the first fixed site, cat qubit q + 1 the fixed site q + 1, and member u its row after those *)
  let spread_gates f j =
    let row = factor_row (factor_code e f) f.Qec_ast.lkind j in
    (List.map (fun (q, p) -> (ctrl_gate p, block_qubit e f q)) row.Code.sites, row.Code.negative) in
  let fixed_gates = List.map (fun (f, j, _) -> spread_gates f j) reps in
  let fixed_sites = List.concat_map fst fixed_gates in
  let fixed_negative = List.length (List.filter snd fixed_gates) mod 2 = 1 in
  let nfixed = List.length fixed_sites in
  let spread_root root = match fixed_sites with
    | (g, q) :: _ -> Op (G2 (g, root, q)) :: (if fixed_negative then [ Op (G1 ("Z", root)) ] else [])
    | [] -> if fixed_negative then [ Op (G1 ("Z", root)) ] else [] in
  let spread_fixed kq = seq_all (List.mapi (fun i (g, q) -> Op (G2 (g, kq (Lit i), q)))
      (match fixed_sites with [] -> [] | _ :: tl -> tl)) in
  let spread_member kq at f j =
    let gates, negative = spread_gates f j in
    let ms = List.length gates in
    let from i = fold (Add (Lit (max 0 (nfixed - 1)), Add (Mul (at, Lit ms), Lit i))) in
    seq_all (List.mapi (fun i (g, q) -> Op (G2 (g, kq (from i), q))) gates
             @ (if negative && ms > 0 then [ Op (G1 ("Z", kq (from 0))) ] else [])) in
  (* cat checks for a product of literal factors: the flattened ladder in chunks *)
  let fixed_cat =
    if not !cat_checks || m.Qec_ast.mfan <> None
       || not (List.for_all (fun (_, _, sym) -> sym = None) reps) then None else
    let gates = List.concat_map (fun (f, j, _) ->
      List.map (fun (q, p) -> (ctrl_gate p, block_qubit e f q))
        (factor_row (factor_code e f) f.Qec_ast.lkind j).Code.sites) reps in
    let negatives = List.length (List.filter (fun (f, j, _) ->
      (factor_row (factor_code e f) f.Qec_ast.lkind j).Code.negative) reps) in
    (* the parity reads m cat bits and writes one in a frame update: m + 1 bits within the
       machine's classical capacity *)
    let m_max = e.machine.Sysc_machine.classical_bw * e.machine.Sysc_machine.frame_ns / 1000 - 1 in
    let sites = List.length gates in
    let size = max (if !seam_layer then 1 else cat_chunk) ((sites + m_max - 1) / max 1 m_max) in
    if (if !seam_layer then sites < 2 else sites <= 2 * cat_chunk) || m_max < 3 then None else
    let rec chunks acc cur n = function
      | [] -> List.rev (if cur = [] then acc else List.rev cur :: acc)
      | g :: rest -> if n = size then chunks (List.rev cur :: acc) [ g ] 1 rest
                     else chunks acc (g :: cur) (n + 1) rest in
    Some (chunks [] [] 0 gates, negatives mod 2 = 1) in
  let loop, tail = match cat, fixed_cat with
    | None, Some (chs, negative) ->
        let mm = List.length chs in
        let ladder ctl ch = List.map (fun (g, q) -> Op (G2 (g, ctl, q))) ch in
        cat_loop ~m:(Lit mm) ~layers:(Lit (ceil_log2 mm))
          (fun root -> ladder root (List.hd chs) @ (if negative then [ Op (G1 ("Z", root)) ] else []))
          (fun kq -> seq_all (List.mapi (fun c ch -> seq_all (ladder (kq (Lit c)) ch)) (List.tl chs)))
    | None, None ->
        let rounds = with_lit_ws (For (s, Lit 0, Lit r, round_of ladders)) in
        ((match !fan_ws with Some (g, w) -> seq (Def (g, Lit w, GPhys)) rounds | None -> rounds), Skip)
    | Some fn, _ ->
        ensure_cat_table ();
        let size = fold (Add (Lit 1, Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo))) in
        let v = fresh e "rv_fan" in
        let f, j, mask = member fn (Var v) in
        let present body = if fn.Qec_ast.frec = None then when_present e mask body else member_present e fn (Var v) body in
        let j = Option.get j in
        (* the members are distinct blocks: proved by `members_injective` (the cat's condition) *)
        Hashtbl.replace family_binders v ();
        if !seam_layer then begin
          (* the table's layers for the members, and enough more for the sites of each *)
          let ms = List.length (fst (spread_gates f j)) in
          let m = fold (Add (Lit (max 1 nfixed), Mul (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo), Lit ms))) in
          let layers = match fold m with
            | Lit mm -> Lit (ceil_log2 mm)
            | _ -> fold (Add (Arr (cat_layers_table, size), Lit (ceil_log2 (max (max 1 nfixed) ms)))) in
          cat_loop ~m ~layers spread_root
            (fun kq -> seq (spread_fixed kq)
               (For (v, fn.Qec_ast.flo, fn.Qec_ast.fhi,
                  present (spread_member kq (fold (Sub (Var v, fn.Qec_ast.flo))) f j))))
        end else
        cat_loop ~m:size ~layers:(Arr (cat_layers_table, size)) fixed_from
          (fun kq -> For (v, fn.Qec_ast.flo, fn.Qec_ast.fhi,
             present (inline ~ctl:(kq (fold (Sub (Var v, fn.Qec_ast.flo)))) f j))) in
  (* the certificate below expands a cat of its own *)
  let emitted_cat = !seam_cat in
  (* C2 certificate.  A dispatched factor is checked at representative 0 (the round is
     the same for every representative but the ladder, which C2 checks per representative
     on the helper).  That argument needs the symbolic factor's block to be distinct from
     every other factor's block of the same register; otherwise the merge is reported. *)
  let dispatched = List.exists (fun (_, _, sym) -> sym <> None) reps in
  let distinct (a : Qec_ast.lfactor) (b : Qec_ast.lfactor) =
    is_port a <> is_port b || (e.families <> None && a.Qec_ast.lfam <> b.Qec_ast.lfam) ||
    (let ta, ca = Sysc_lin.exact (fold a.Qec_ast.patch) and tb, cb = Sysc_lin.exact (fold b.Qec_ast.patch) in
     ta = tb && ca <> cb) in
  let separable = List.for_all (fun (f, _, sym) ->
    sym = None || List.for_all (fun (g, _, _) -> g == f || distinct f g) reps) reps in
  begin
    (* A family is certified at one member, its first (mask ignored), with the fixed factors:
       the members' ladders compose to the ladder of their product (Ladder.ctrl_list_prod)
       when their blocks are distinct, the side condition of a parametric merge. *)
    let rep_member = match m.Qec_ast.mfan with
      | None -> []
      | Some fn -> let f, j, _ = member fn fn.Qec_ast.flo in [ (f, Option.value ~default:0 j) ] in
    let fixed = List.map literal_ladder reps in
    let cert_loop = match cat, rep_member with
      | Some _, [ (f, j) ] when !seam_layer ->
          (* the same spread at one member *)
          (let mm = max 1 nfixed + List.length (fst (spread_gates f j)) in
           let a, b = cat_loop ~m:(Lit mm) ~layers:(Lit (ceil_log2 mm)) spread_root
               (fun kq -> seq (spread_fixed kq) (spread_member kq (Lit 0) f j)) in
           seq a b)
      | Some _, [ (f, j) ] ->
          (* the cat at one member: a root and one member qubit, one doubling layer *)
          (let a, b = cat_loop ~m:(Lit 2) ~layers:(Lit 1) fixed_from (fun kq -> inline ~ctl:(kq (Lit 0)) f j) in
           seq a b)
      | _ ->
          if not dispatched && rep_member = [] then seq loop tail else
          with_lit_ws (For (s, Lit 0, Lit r, round_of (fixed @ List.map (fun (f, j) -> inline f j) rep_member))) in
    let all = List.map (fun (f, j, _) -> (f, j)) reps @ rep_member in
    merge_certs := { mc_unit = e.unit_name; mc_rounds = r; mc_loop = cert_loop; mc_helper = helper
                   ; mc_factors = List.map (fun (f, j) -> (f.Qec_ast.patch, f, j)) all
                   ; mc_sites = List.map (fun (f, j) -> factor_sites e f j) all
                   ; mc_parity = (s, m.mout.lo); mc_commuting = m.mcommuting
                   ; mc_emitted = seq loop tail; mc_fan = m.Qec_ast.mfan; mc_fixed = List.length reps
                   ; mc_dispatched = dispatched || rep_member <> []
                   ; mc_parametric = (dispatched && not separable) || rep_member <> []
                   ; mc_multi = (if e.families = None then None else
                       Some { mcodes = List.map (fun (f, _) -> factor_code e f) all
                            ; mbases = List.map (fun (f, _) ->
                                if is_port f then Lit 0 else family_address e f) all })
                   ; mc_build = String.concat "" (List.map (fun ((_, _, sym) as rp) ->
                         if sym <> None then "s" else if fanned rp then "t" else "l") reps)
                       ^ (match cat, fixed_cat with None, None -> "" | _ -> "+cat") } :: !merge_certs
  end;
  seam_cat := emitted_cat;
  (* the cat tail (its decode and parities) waits for the next statement that is not the
     merge's extraction: they touch only the invented band and the outcome records *)
  if tail <> Skip then e.pending <- e.pending @ [ tail ];
  loop

(* A `mergebatch` (`Merge_batches`): each product is a merge on its own slice of the descriptor (helper i, checks
   and outcomes [i*w, (i+1)*w), w = 2r), each with its own certificate.  Returns the products' loops, for
   `Sysc_seam_rounds.fuse_batch`.  The seam is the union of the products, and the split reads every helper. *)
let expand_batch (e : env) (products : Qec_ast.ltarget list) (m : Qec_ast.merged_blk) : prog list =
  let t = List.length products in
  if t = 0 then refuse "a joint measurement batch needs at least one product";
  let all = List.concat products in
  let r = if e.families = None then rounds_of e else Qec_families.rounds (code_of_family e) all in
  let w = 2 * r in
  require_width "joint surgery helpers" m.manc (Lit t);
  require_width "joint surgery check workspace" m.mcheck_anc (Lit (t * w));
  require_width "joint surgery outcomes" m.mout (Lit (t * w));
  let gh, oh = anc_group e m.manc and gc, oc = anc_group e m.mcheck_anc in
  let slice (b : Qec_ast.band) n i =
    { Qec_ast.lo = fold (Add (b.Qec_ast.lo, Lit (i * n))); hi = fold (Add (b.Qec_ast.lo, Lit ((i + 1) * n))) } in
  let helpers = ref [] in
  let loops = List.mapi (fun i tgt ->
      let h = slice m.manc 1 i and c = slice m.mcheck_anc w i in
      if i > 0 then e.anc <- (key "ancilla" h.Qec_ast.lo, (gh, fold (Add (oh, Lit i)), Lit 1)) :: e.anc;
      e.anc <- (key "ancilla" c.Qec_ast.lo, (gc, fold (Add (oc, Lit (i * w))), Lit w)) :: e.anc;
      let loop = expand_merge e tgt { m with Qec_ast.manc = h; mcheck_anc = c; mout = slice m.mout w i; mfan = None } in
      (match e.seam with Some s -> helpers := s.helper :: !helpers | None -> ());
      loop) products in
  (match List.rev !helpers, e.seam with
   | first :: more, Some s ->
       e.seam <- Some { s with helper = first; target = all; mname = Some m.mname; fan = None; more_helpers = more }
   | _ -> ());
  loops

(* Multi-code (P2-sys): each parent block is extracted with the round helper of its own code, in
   R2's weighted layout (Qec_families.weighted_slots): with W_i the checks of the present slots
   before slot i (slot j counting first_j * |S_j|), slot i's rounds write syndrome
   [cbase + rounds * W_i + v * |S_i|), so the band holds rounds * W bits, W every present slot's
   checks.  A family merge's members follow the parents, member v at W + (v - lo) * |S_member|.
   A phase selects that phase's checks of every parent's code; on a merge's extraction, of every
   parent whose code declares check phases, a parent of an unphased code being extracted in full
   (`Code.parent_phase`). *)
let expand_extract_multi (e : env) (rounds : idx) (st : Qec_ast.extract_site) : prog =
  let last_name, last_parents = match e.seam with
    | Some s -> s.mname, Some s.target | None -> None, None in
  (* a direct extraction of a declared data family names that family *)
  let data_family = match e.families with
    | Some fs when st.Qec_ast.eblk.Qec_ast.fam <> "LogicalAncilla"
                   && List.exists (fun (x : Qec_families.family) -> x.Qec_families.name = st.Qec_ast.eblk.Qec_ast.fam) fs ->
        st.Qec_ast.eblk.Qec_ast.fam
    | _ -> e.data_family in
  let plan = match Qec_extraction_targets.resolve ~data_family ~last_name ~last_parents (Some st) with
    | Ok p -> p | Error m -> refuse "%s" m in
  let slots, _ = Qec_extraction_targets.slots plan in
  let fan = match e.seam with
    | Some { fan = Some fn; mname = Some n; _ } when st.Qec_ast.eblk.Qec_ast.fam = n -> Some fn
    | _ -> None in
  if st.Qec_ast.erange <> None then
    refuse "%s: `over` in a multi-family file is not lowered yet" e.unit_name;
  let phase = st.Qec_ast.ephase in
  let of_merge = match e.seam with
    | Some { mname = Some n; _ } -> st.Qec_ast.eblk.Qec_ast.fam = n
    | _ -> false in
  (* the phase of one parent *)
  let phase_of (f : Qec_ast.lfactor) : string option =
    if not of_merge then phase
    else try Code.parent_phase (factor_code e f) phase with Failure m -> refuse "%s" m in
  (match phase with
   | Some p when of_merge && not (List.exists (fun (f, _, _) -> phase_of f <> None) slots) ->
       refuse "%s: `phase=%s` on a merge none of whose parents' codes declares check phases" e.unit_name p
   | _ -> ());
  let per_of (f : Qec_ast.lfactor) =
    try List.length (Code.phase_checks (factor_code e f) (phase_of f)) with Failure m -> refuse "%s" m in
  let wslots, total = List.fold_left (fun (acc, prefix) (f, first, _) ->
      let per = per_of f in
      (acc @ [ (f, first, prefix, per) ], fold (Add (prefix, Mul (first, Lit per))))) ([], Lit 0) slots in
  let members, member_per = match fan with
    | Some fn -> fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)), per_of fn.Qec_ast.ffactor
    | None -> Lit 0, 0 in
  (let pers = List.map (fun (_, _, _, per) -> per) wslots @ (if fan = None then [] else [ member_per ]) in
   let k = (e.unit_name, pp (fold st.Qec_ast.edst.Qec_ast.lo)) in
   match List.sort_uniq compare pers with
   | [ per ] when per > 0 -> Hashtbl.replace uniform_syndrome k per
   | _ -> Hashtbl.remove uniform_syndrome k);
  let helper_of f = round_helper_name ?code:(code_tag (factor_code e f)) ~port:(is_port f) (phase_of f) in
  let required = fold (Mul (rounds, Add (total, Mul (members, Lit member_per)))) in
  (* `cell-decode`: the layout, for the band's decode *)
  (let k = (e.unit_name, pp (fold st.Qec_ast.edst.Qec_ast.lo)) in
   if !cell_decode && fan = None then
     Hashtbl.replace decode_plans k (required, List.map (fun (f, first, prefix, per) ->
       { ds_first = first; ds_slice = fold (Mul (rounds, prefix)); ds_per = per
       ; ds_cell = (if per = 0 then None else decode_cell (factor_code e f) (phase_of f))
       ; ds_round = helper_of f }) wslots)
   else Hashtbl.remove decode_plans k);
  let width_ok (b : Qec_ast.band) =
    lit_eq (width_of b) required
    || (lit_eq (fold (bound_all_presence (fold (width_of b)))) required
        && (family_conditions := Printf.sprintf "%s: an extraction band counts its blocks assuming they are distinct (the canonical product's `blocks=distinct`)" e.unit_name :: !family_conditions; true)) in
  if not (width_ok st.Qec_ast.edst) then require_width "extraction syndrome band" st.Qec_ast.edst required;
  let work = fresh e "w" in
  let wdef = match st.Qec_ast.eanc with
    | Some b -> if not (width_ok b) then require_width "extraction workspace band" b required;
        Def (work, width_of b, GFrame)
    | None -> Def (work, required, GFrame) in
  let cbase = fold (Add (qframe e Syn, st.Qec_ast.edst.Qec_ast.lo)) in
  (* the binders of the emitted slot loops, for the idle cadence's certificate *)
  let loops = ref [] in
  let one (f, first, prefix, per) =
    let helper = helper_of f in
    use_helper e helper;
    let slice = fold (Mul (rounds, prefix)) in
    let v = fresh e "rv_r" in
    if fold first <> Lit 0 then loops := v :: !loops;
    when_present e first
      (For (v, Lit 0, rounds,
         Call (helper,
           [ block_base e f
           ; fold (Add (Add (Var (base_var work), slice), Mul (Var v, Lit per)))
           ; fold (Add (Add (cbase, slice), Mul (Var v, Lit per))) ]))) in
  let round_major_slots () =
    let rr = fresh e "rv_r" in
    loops := rr :: !loops;
    let always, maybe = List.partition (fun (_, first, _, _) -> fold first = Lit 1) wslots in
    (* ancillas round-major (round rr's slots in one stride of W), syndrome bits slot-major *)
    For (rr, Lit 0, rounds, seq_all (List.map (fun (f, first, prefix, per) ->
      let helper = helper_of f in
      use_helper e helper;
      let slice = fold (Mul (rounds, prefix)) in
      when_present e first
        (Call (helper,
           [ block_base e f
           ; fold (Add (Var (base_var work), Add (Mul (Var rr, total), prefix)))
           ; fold (Add (Add (cbase, slice), Mul (Var rr, Lit per))) ]))) (always @ maybe))) in
  let family = match fan with
    | None -> []
    | Some fn ->
        let v = fresh e "rv_fan" in
        let sub x = fold (subst_idx [ (fn.Qec_ast.fbinder, Var v) ] x) in
        let f = { fn.Qec_ast.ffactor with Qec_ast.patch = sub fn.Qec_ast.ffactor.Qec_ast.patch
                                        ; logical = sub fn.Qec_ast.ffactor.Qec_ast.logical } in
        let at = fold (Sub (Var v, fn.Qec_ast.flo)) in
        let prefix = fold (Add (total, Mul (at, Lit member_per))) in
        let helper = helper_of f in
        use_helper e helper;
        let slice = fold (Mul (rounds, prefix)) in
        let rr = fresh e "rv_r" in
        loops := rr :: !loops;
        let work_at = fold (Add (Add (Var (base_var work), Mul (rounds, total)),
                                 Mul (Add (Mul (Var rr, members), at), Lit member_per))) in
        (* together only when the members are proved distinct blocks; otherwise one after another
           (a block shared by members is extracted once per member, in the member's own slot) *)
        if members_injective ~unit_name:e.unit_name fn then Hashtbl.replace family_binders v ();
        [ For (rr, Lit 0, rounds,
            For (v, fn.Qec_ast.flo, fn.Qec_ast.fhi, member_rounds e fn (Var v)
              (Call (helper,
                 [ block_base e f
                 ; work_at
                 ; fold (Add (Add (cbase, slice), Mul (Var rr, Lit member_per))) ])))) ] in
  let covered = List.filter_map (fun (f, first, _, _) ->
      if is_port f then None else Some (f.Qec_ast.lfam, first, f.Qec_ast.patch)) wslots in
  (* One extraction round as the scheduler runs it: every slot's helper one after another, then
     every member's.  A slot under a symbolic presence and a member under its mask count as
     present (an over-count, never an omission; the idle trip counts stay literal).  Summing is
     what makes the idle count never fall below what the wall time requires; C6 (idle cadence)
     checks the scheduled loops against it. *)
  let wall = if not !explicit_maintenance then Lit 0 else
      fold (List.fold_left (fun acc (f, first, _, _) ->
          if fold first = Lit 0 then acc else Add (acc, Lit (helper_span (helper_of f))))
        (match fan with
         | Some fn -> Mul (members, Lit (helper_span (helper_of fn.Qec_ast.ffactor)))
         | None -> Lit 0) wslots) in
  let idle = idle_maintenance_families ?phase e ~wall rounds covered in
  let body =
    if !round_major && List.length wslots > 1 then seq_all (wdef :: round_major_slots () :: family @ [ idle ])
    else seq_all (wdef :: List.map one wslots @ family @ [ idle ]) in
  if idle <> Skip && !loops <> [] then
    cadence_certs := { cc_unit = e.unit_name; cc_loops = List.rev !loops; cc_wall = fold (Mul (rounds, wall)) }
                     :: !cadence_certs;
  body

(* `over FAM[PLO, PHI)` (R1, owner decision 2026-10-06): the members of a family merge are
   extracted per block of the block range [PLO, PHI) instead of per member.  This is the
   AUTHORITATIVE check that the range covers every member's block: for lo <= v < hi,
   PLO <= patch(v) <= PHI - 1, proved from the bounds of patch over the family (natural interval
   arithmetic, Gexpr.extremes, divisions tight) under the unit's carried requires; a floor
   quotient (a + b)/k with a literal k > 0 is also bounded by a/k + b/k + 1.  A member outside
   the range would lose its block's checks from the merged code. *)
let range_covers ~(unit_name : string) (fn : Qec_ast.fan) (plo : idx) (phi : idx) : bool =
  let v = fn.Qec_ast.fbinder in
  let patch = fold fn.Qec_ast.ffactor.Qec_ast.patch in
  let c0 = Sysc_prove.empty () in
  let ctx = match Hashtbl.find_opt unit_requires unit_name with
    | None -> c0
    | Some r -> List.fold_left (fun c (x, y) ->
        Sysc_prove.extend c (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y))) c0 (Sysc_lin.ge_pairs r) in
  let geq a b = try Sysc_prove.geq ~ctx (fold a) (fold b) with _ -> false in
  (* upper bounds of a quotient of a sum: (a + b)/k <= a/k + b/k + 1 *)
  let rec split_div (e : idx) : idx list = match e with
    | Div (Add (a, b), Lit k) when k > 0 ->
        e :: List.map (fun b' -> fold (Add (Add (Div (a, Lit k), b'), Lit 1))) (split_div (fold (Div (b, Lit k))))
    | _ -> [ e ] in
  let saved = !Gexpr.tight_division in
  Gexpr.tight_division := true;
  Fun.protect ~finally:(fun () -> Gexpr.tight_division := saved) @@ fun () ->
  (* the numerators, when the range and the bounds are quotients by one literal k: PLO = y/k;
     pmin = x0/k, pmax = x1/k; PHI = y/k + X/k + c with c >= 2.  Then x0 >= y gives pmin >= PLO,
     and x1 <= y + X gives pmax <= y/k + (x1 - y)/k + 1 <= PHI - 1 (floor(a/k) <= floor(b/k)
     + floor((a - b)/k) + 1 for a >= b; a < b is covered by the first) *)
  let by_numerators (pmin : idx) (pmax : idx) =
    match fold plo, fold pmin, fold pmax with
    | Div (y, Lit k), Div (x0, Lit k0), Div (x1, Lit k1) when k > 0 && k0 = k && k1 = k ->
        let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
        let ts = summands (fold phi) in
        let same a b = fold a = fold b || (try Sysc_prove.equal ~ctx a b with _ -> false) in
        let has_y = List.exists (fun t -> same t (Div (y, Lit k))) ts in
        let xs = List.filter_map (function Div (x, Lit k') when k' = k && not (same (Div (x, Lit k')) (Div (y, Lit k))) -> Some x | _ -> None) ts in
        let c = List.fold_left (fun a t -> match t with Lit n -> a + n | _ -> a) 0 ts in
        has_y && c >= 2 && List.length ts = 2 + List.length xs
        && geq x0 y
        && (match xs with [ x ] -> geq (Add (y, x)) x1 | _ -> false)
    | _ -> false in
  match Gexpr.extremes ~v ~lo:fn.Qec_ast.flo ~hi:fn.Qec_ast.fhi patch with
  | None -> false
  | Some (pmin, pmax) ->
      (geq pmin plo
       && List.exists (fun u -> geq (Sub (phi, Lit 1)) u) (split_div (fold pmax)))
      || by_numerators pmin pmax

(* The number of blocks of `over FAM[PLO, PHI)`, free of the range's placement: PHI's summands
   less the one equal to PLO (R1 prints PHI = PLO + width).  `PHI - PLO` folded keeps both
   copies of a quotient base such as (rv_database + b)/1480, so the count, the loop over the
   blocks and every span above it would read the base, a formal of the gadget, which callers
   substitute level by level (F63: refused by the scope check of a caller two levels up). *)
let range_width (plo : idx) (phi : idx) : idx =
  let rec summands = function Add (a, b) -> summands a @ summands b | e -> [ e ] in
  let lo = fold plo in
  let rec drop = function
    | [] -> None
    | t :: r -> if fold t = lo then Some r else Option.map (fun r -> t :: r) (drop r) in
  match drop (summands (fold phi)) with
  | Some (t :: r) -> fold (List.fold_left (fun a x -> Add (a, x)) t r)
  | _ -> fold (Sub (phi, plo))

let expand_extract (e : env) (rounds : idx) (site : Qec_ast.extract_site option) : prog =
  let st = match site with Some st -> st | None -> refuse "an extraction must name its syndrome band" in
  if e.families <> None then expand_extract_multi e rounds st else
  let last_name, last_parents = match e.seam with
    | Some s -> s.mname, Some s.target | None -> None, None in
  let plan = match Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name
      ~last_parents site with
    | Ok p -> p | Error m -> refuse "%s" m in
  let slots, parents = Qec_extraction_targets.slots plan in
  (* The extraction of a family merge's merged block also extracts every member's block
     (mask 1), member v in slot parents + (v - lo) of the declared band. *)
  let fan = match e.seam, site with
    | Some { fan = Some fn; mname = Some n; _ }, Some st when st.Qec_ast.eblk.Qec_ast.fam = n -> Some fn
    | _ -> None in
  (* `over FAM[PLO, PHI)`: the members' part of the band is one slot per block of the range *)
  let over = match st.Qec_ast.erange, fan with
    | None, _ -> None
    | Some _, None -> refuse "`over` on an extraction that is not a family merge's (%s)" e.unit_name
    | Some (fam, b), Some fn ->
        if fam <> fn.Qec_ast.ffactor.Qec_ast.lfam then
          refuse "%s: `over %s[..)` names a family other than the members' (%s)" e.unit_name fam fn.Qec_ast.ffactor.Qec_ast.lfam;
        if not (range_covers ~unit_name:e.unit_name fn b.Qec_ast.lo b.Qec_ast.hi) then
          refuse "%s: the members' blocks are not proved inside `over %s[%s, %s)`" e.unit_name fam
            (pp (fold b.Qec_ast.lo)) (pp (fold b.Qec_ast.hi));
        Some (fold b.Qec_ast.lo, range_width b.Qec_ast.lo b.Qec_ast.hi) in
  let members = match over, fan with
    | Some (_, nb), _ -> nb
    | None, Some fn -> fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo))
    | None, None -> Lit 0 in
  (* A check phase (`phase=NAME`) extracts that phase's checks with its own round helper; on a
     merge's extraction, of every parent block (the file's one code is every parent's). *)
  let phase = st.Qec_ast.ephase in
  let per = match phase with
    | None -> per_round e
    | Some _ -> (try List.length (Code.phase_checks e.code phase) with Failure m -> refuse "%s" m) in
  let helper_of f = round_helper_name ~port:(is_port f) phase in
  let required = fold (Mul (Add (parents, members), Mul (rounds, Lit per))) in
  (* `cell-decode`: the layout, for the band's decode *)
  (let k = (e.unit_name, pp (fold st.Qec_ast.edst.Qec_ast.lo)) in
   if !cell_decode && fan = None then
     Hashtbl.replace decode_plans k (required, List.map (fun (f, first, prefix) ->
       { ds_first = first; ds_slice = fold (Mul (rounds, Mul (prefix, Lit per))); ds_per = per
       ; ds_cell = (if per = 0 then None else decode_cell e.code phase)
       ; ds_round = helper_of f }) slots)
   else Hashtbl.remove decode_plans k);
  (* A band may count its blocks with distinct-block presences (`1 - (1 - (a - b + (b - a)))`);
     under the canonical product's `blocks=distinct` those are 1, so the band is accepted when
     it then has the required width, and the assumption is reported. *)
  let width_ok (b : Qec_ast.band) =
    lit_eq (width_of b) required
    || (lit_eq (fold (bound_all_presence (fold (width_of b)))) required
        && (family_conditions := Printf.sprintf "%s: an extraction band counts its blocks assuming they are               distinct (the canonical product's `blocks=distinct`)" e.unit_name :: !family_conditions; true)) in
  if not (width_ok st.edst) then require_width "extraction syndrome band" st.edst required;
  let work = fresh e "w" in
  let wdef = match st.eanc with
    | Some b -> if not (width_ok b) then require_width "extraction workspace band" b required;
        Def (work, width_of b, GFrame)
    | None -> Def (work, required, GFrame) in
  let cbase = fold (Add (qframe e Syn, st.edst.lo)) in
  let calls f prefix =
    let helper = helper_of f in
    use_helper e helper;
    let slice = fold (Mul (rounds, Mul (prefix, Lit per))) in
    let v = fresh e "rv_r" in
    For (v, Lit 0, rounds,
      Call (helper,
        [ block_base e f
        ; fold (Add (Add (Var (base_var work), slice), Mul (Var v, Lit per)))
        ; fold (Add (Add (cbase, slice), Mul (Var v, Lit per))) ])) in
  let one (f, first, prefix) = when_present e first (calls f prefix) in
  let round_major_slots () =
    let rr = fresh e "rv_r" in
    (* the always-present slots first: a presence loop is a barrier of its trip *)
    let always, maybe = List.partition (fun (_, first, _) -> fold first = Lit 1) slots in
    For (rr, Lit 0, rounds, seq_all (List.map (fun (f, first, prefix) ->
      let helper = helper_of f in
      use_helper e helper;
      let slice = fold (Mul (rounds, Mul (prefix, Lit per))) in
      (* ancillas round-major (round rr's slots in one stride of parents * per: the VM's
         loop-private rule); syndrome bits slot-major, as the decodes read them *)
      when_present e first
        (Call (helper,
           [ block_base e f
           ; fold (Add (Var (base_var work), Mul (Add (Mul (Var rr, parents), prefix), Lit per)))
           ; fold (Add (Add (cbase, slice), Mul (Var rr, Lit per))) ]))) (always @ maybe))) in
  let family = match fan, over with
    | None, _ -> []
    | Some fn, Some (plo, nb) ->
        (* one round per block of the range; blocks of one range are distinct *)
        let bv = fresh e "rv_blk" and rr = fresh e "rv_r" in
        Hashtbl.replace family_binders bv ();
        let f = { fn.Qec_ast.ffactor with Qec_ast.patch = fold (Add (plo, Var bv)); logical = Lit 0 } in
        let helper = helper_of f in
        use_helper e helper;
        let prefix = fold (Add (parents, Var bv)) in
        let slice = fold (Mul (rounds, Mul (prefix, Lit per))) in
        let work_at = fold (Add (Add (Var (base_var work), Mul (rounds, Mul (parents, Lit per))),
                                 Mul (Add (Mul (Var rr, nb), Var bv), Lit per))) in
        [ For (rr, Lit 0, rounds,
            For (bv, Lit 0, nb,
              Call (helper,
                [ block_base e f; work_at; fold (Add (Add (cbase, slice), Mul (Var rr, Lit per))) ]))) ]
    | Some fn, None ->
        let v = fresh e "rv_fan" in
        let sub x = fold (subst_idx [ (fn.Qec_ast.fbinder, Var v) ] x) in
        let f = { fn.Qec_ast.ffactor with Qec_ast.patch = sub fn.Qec_ast.ffactor.Qec_ast.patch
                                        ; logical = sub fn.Qec_ast.ffactor.Qec_ast.logical } in
        let prefix = fold (Add (parents, Sub (Var v, fn.Qec_ast.flo))) in
        (* round-major: in each round every member (mask 1) calls its block's round helper,
           so the members' rounds may run together (their blocks and slots are disjoint) *)
        let helper = helper_of f in
        use_helper e helper;
        let slice = fold (Mul (rounds, Mul (prefix, Lit per))) in
        let rr = fresh e "rv_r" in
        (* the members' workspace round-major after the parents' band: member v of round rr at
           R0 + (rr * members + (v - lo)) * per.  The VM's loop-private rule wants each loop's
           stride at least one trip's private span (per for a member, members * per for a
           round); the syndrome bits stay member-major, as the decodes read them *)
        let members_n = fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)) in
        let work_at = fold (Add (Add (Var (base_var work), Mul (rounds, Mul (parents, Lit per))),
                                 Mul (Add (Mul (Var rr, members_n), Sub (Var v, fn.Qec_ast.flo)), Lit per))) in
        (* together only when the members are proved distinct blocks (as above) *)
        if members_injective ~unit_name:e.unit_name fn then Hashtbl.replace family_binders v ();
        [ For (rr, Lit 0, rounds,
            For (v, fn.Qec_ast.flo, fn.Qec_ast.fhi, member_rounds e fn (Var v)
              (Call (helper,
                 [ block_base e f
                 ; work_at
                 ; fold (Add (Add (cbase, slice), Mul (Var rr, Lit per))) ])))) ] in
  (* the data blocks this extraction covers; a family's members are maintained as idle too,
     an over-count, never an omission *)
  let covered = List.filter_map (fun (f, first, _) ->
      if is_port f then None else Some (first, f.Qec_ast.patch)) slots in
  let idle = idle_maintenance ?phase e rounds covered in
  if !round_major && List.length slots > 1 then seq_all (wdef :: round_major_slots () :: family @ [ idle ])
  else seq_all (wdef :: List.map one slots @ family @ [ idle ])

let expand_split (e : env) (site : Qec_ast.split_site option) : prog =
  let s = match e.seam with
    | Some s -> s
    | None -> refuse "split requires an open merge in this scope of `%s`" e.unit_name in
  (match Qec_split_binding.validate ~last_name:s.mname ~last_parents:(Some s.target) site with
   | Ok () -> () | Error m -> refuse "%s" m);
  e.seam <- None;
  seq_all (List.concat_map (fun helper ->
      let r = fresh e "o" in
      [ IDef (r, Lit 1, Rec); Op (Meas (Sys_ast.BZ, helper, BI (r, Lit 0, Lit 1))) ]) (s.helper :: s.more_helpers))

let expand_measure (e : env) (f : Qec_ast.lfactor) (band : Qec_ast.band) : prog =
  let code = factor_code e f in
  if code.Code.k <> 1 || fold f.Qec_ast.logical <> Lit 0 then
    refuse "a destructive logical readout is supported only at logical 0 of a k=1 code";
  let row = factor_row code f.Qec_ast.lkind 0 in
  let basis = match f.Qec_ast.lkind, Code.uniform_kind row, row.Code.negative with
    | Qppm_ast.Y, _, _ -> refuse "a Y logical has no transversal single-basis readout"
    | _, Some Code.PZ, false -> Sys_ast.BZ
    | _, Some Code.PX, false -> Sys_ast.BX
    | _ -> refuse "a destructive readout needs a positive uniform X or Z representative (code `%s`)"
             code.Code.name in
  let supp = Code.support row in
  require_width "logical readout band" band (Lit (List.length supp));
  let reads = List.mapi (fun i q ->
    Op (Meas (basis, block_qubit e f q, BQ (Rec, fold (Add (band.lo, Lit i)), Lit 1)))) supp in
  (* `reset-once`: the `prepare` right after this readout re-encodes the block itself *)
  let tail = if is_port f || !read_before_reset then [] else [ reencode ~code e ~port:false (block_base e f) ] in
  seq_all (reads @ tail)

(* ---- a runtime if/else (owner-approved negated selectors, design 4.2) ----

   The listing's guards are conjunctions of positive parities, so a negated selector is lowered
   in two general forms:

   * Frames.  `when ... not m ...: frames` is the same frames without `not m`, then again under
     `m`: Pauli frame updates compose by XOR, so a frame applied twice is none, and the two
     together apply the frames exactly when `m` is 0.
   * A complementary readout pair.  `when s: measure P[k] -> a` next to `when not s:
     measure Q[k] -> b` (either order, each branch optionally decoding its own band), on one
     logical-ancilla block, P and Q in {X, Z}.  A readout consumes the block, and the VM
     refuses consuming qubits inside a guard, so the pair is one unconditional readout: an H on
     every qubit of either representative's support, guarded by s when P <> Q, then every one
     of them measured in Q's basis (H turns a Q-basis measurement into a P-basis one).  Band a
     gets the P support's outcomes and band b the Q support's; the band of the branch not taken
     holds outcomes whose readers are guarded out.  Both decodes run. *)
let readout_of (p : Qec_ast.prog) : (Qec_ast.lfactor * Qec_ast.band * bool) option =
  let rec flat = function
    | Qec_ast.Seq (a, b) -> flat a @ flat b | Qec_ast.Skip -> [] | x -> [ x ] in
  match flat p with
  | [ Qec_ast.Stmt (Qec_ast.MeasLogical (f, b)) ] -> Some (f, b, false)
  | [ Qec_ast.Stmt (Qec_ast.MeasLogical (f, b)); Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CRec, d))) ]
    when fold d.Qec_ast.lo = fold b.Qec_ast.lo && fold d.Qec_ast.hi = fold b.Qec_ast.hi -> Some (f, b, true)
  | _ -> None

let readout_pair (a : Qec_ast.prog) (b : Qec_ast.prog) =
  let pair s x y = match readout_of x, readout_of y with
    | Some ((f, _, _) as rx), Some ((g, _, _) as ry)
      when f.Qec_ast.lfam = g.Qec_ast.lfam && fold f.Qec_ast.patch = fold g.Qec_ast.patch -> Some (s, rx, ry)
    | _ -> None in
  match a, b with
  | Qec_ast.Guard ([ s ], x), Qec_ast.Guard ([ Qec_ast.SelNot s2 ], y)
  | Qec_ast.Guard ([ Qec_ast.SelNot s2 ], y), Qec_ast.Guard ([ s ], x)
    when s = s2 && (match s with Qec_ast.SelNot _ -> false | _ -> true) -> pair s x y
  | _ -> None

let complementary_readouts = ref 0

let expand_readout_pair (e : env) (s : Qec_ast.csel) ((fa, ba, da) : Qec_ast.lfactor * Qec_ast.band * bool)
    ((fb, bb, db) : Qec_ast.lfactor * Qec_ast.band * bool) : prog =
  if not (is_port fa) then refuse "a complementary readout pair is lowered for logical-ancilla blocks only";
  if e.code.Code.k <> 1 || fold fa.Qec_ast.logical <> Lit 0 || fold fb.Qec_ast.logical <> Lit 0 then
    refuse "a complementary readout pair reads logical 0 of a k=1 code";
  let support (f : Qec_ast.lfactor) (b : Qec_ast.band) =
    let row = factor_row e.code f.Qec_ast.lkind 0 in
    let basis = match f.Qec_ast.lkind, Code.uniform_kind row, row.Code.negative with
      | Qppm_ast.Z, Some Code.PZ, false -> Sys_ast.BZ
      | Qppm_ast.X, Some Code.PX, false -> Sys_ast.BX
      | _ -> refuse "a complementary readout needs positive uniform X or Z representatives (code `%s`)"
               e.code.Code.name in
    let supp = Code.support row in
    require_width "logical readout band" b (Lit (List.length supp));
    (supp, basis) in
  let sa, basis_a = support fa ba and sb, basis_b = support fb bb in
  incr complementary_readouts;
  let union = List.sort_uniq compare (sa @ sb) in
  let flip = if basis_a = basis_b then Skip
    else Guard ([ sel_band e s ], seq_all (List.map (fun q -> Op (G1 ("H", block_qubit e fa q))) union)) in
  let reads f supp (b : Qec_ast.band) =
    List.mapi (fun i q -> Op (Meas (basis_b, block_qubit e f q, BQ (Rec, fold (Add (b.lo, Lit i)), Lit 1)))) supp in
  let decode (b : Qec_ast.band) = Op (Decode (Lit 1, [ BQ (Rec, b.lo, width_of b) ], None)) in
  seq_all ([ Op (Frame ([ sel_band e s ], [])); flip ] @ reads fa sa ba @ reads fb sb bb
           @ (if da || db then [ decode ba; decode bb ] else []))

(* A guard whose body is Pauli frames only. *)
let rec frames_only = function
  | Qec_ast.Seq (a, b) -> frames_only a && frames_only b
  | Qec_ast.Skip | Qec_ast.Stmt (Qec_ast.Frame _ | Qec_ast.CondFrame _) -> true
  | Qec_ast.Guard (_, b) -> frames_only b
  | _ -> false

(* `when sels: frames` with a negated selector in `sels`: the frames without it, then again
   under the positive selector. *)
let rec positive_frame_guards (sels : Qec_ast.csel list) (body : Qec_ast.prog) : Qec_ast.prog =
  match List.partition (function Qec_ast.SelNot _ -> true | _ -> false) sels with
  | [], _ -> Qec_ast.Guard (sels, body)
  | (Qec_ast.SelNot m as n) :: _, _ ->
      let rest = List.filter (fun x -> x != n) sels in
      let without = if rest = [] then body else positive_frame_guards rest body in
      Qec_ast.Seq (without, positive_frame_guards (m :: rest) body)
  | _ -> Qec_ast.Guard (sels, body)

(* A system request for one resource state (design rule: the machine serves resource states):
   kind 0 |T>, 1 |CCZ>, 2 |AutoCCZ>, 3 |Y+>, delivered encoded into the [out_q] qubits
   [site 0 ..] of group [g] by the kind's factory contract, which fixes its workspace, footprint
   and latency. *)
let request_state (e : env) (kind : int) ~(out_q : int) (g : string) (site : int -> idx) : prog =
  let factory = Sysc_machine.factory_for e.machine kind in
  let supply = Sysc_machine.slot_ns e.machine kind <> None in
  let hold_ns = if supply then Sysc_machine.factory_field factory "latency" else Sysc_machine.magic_hold e.machine kind in
  (match Factory_decl.check_request ~output_qubits:out_q ~hold_ns factory with
   | Ok () -> () | Error m -> refuse "%s" m);
  let out = List.init out_q (fun i -> QG (g, site i)) in
  (* `factory-supply`: the factories' workspace is carried for the whole run, not by the request *)
  if supply then Op (Magic (kind, out, [])) else
  let wq = Factory_decl.workspace_qubits factory in
  let w = fresh e "f" in
  seq (Def (w, Lit wq, GWork)) (Op (Magic (kind, out, List.init wq (fun i -> QG (w, Lit i)))))

(* `transversal G A B` (docs/design/TRANSVERSAL_GATES.md): the physical ops the certificate
   conjugated (`Sysc_transversal.two_block_ops`): for a direct gate qubit i of A with qubit i of B,
   one loop over the block; through H̄, its layer on one block, the CX pairs through the tracked
   layout, the inverse layer.  Admitted only when both blocks have one code whose transversal G is
   certified and are not one block; a block is a data block or a `LogicalAncilla` port, addressed
   as every factor is (`block_qubit_at`).  P4 puts a route before each of its two-qubit gates, as
   before every gate between patches: the route is where the blocks are brought together, on every
   architecture.  The syndrome rounds after the gate are the `.qec`'s own `extract` statements. *)
let expand_transversal (e : env) (gate : string) (blocks : Qec_ast.ltarget) : prog =
  match blocks with
  | [ fa; fb ] ->
      let ca = factor_code e fa and cb = factor_code e fb in
      if ca.Code.name <> cb.Code.name then
        refuse "transversal %s needs both blocks of one code, not `%s` and `%s`" gate ca.Code.name cb.Code.name;
      if fa.Qec_ast.lfam = fb.Qec_ast.lfam && lit_eq fa.Qec_ast.patch fb.Qec_ast.patch then
        refuse "transversal %s on one block twice" gate;
      let n = ca.Code.n in
      let ops = match Sysc_transversal.realise ca gate with
        | Error m -> refuse "%s" m
        | Ok r -> (match Sysc_transversal.two_block_ops n gate r with
                   | Ok ops -> ops
                   | Error m -> refuse "transversal %s: %s" gate m) in
      (* `transversal-layers`: one gate names two blocks (its own refusal above, and a qubit of a
         gate cannot be its own partner), so its ops are told apart whatever the blocks' addresses;
         a pairing a relabelling made non-affine then runs as one layer too.  This only tells the
         scheduler: the VM decides every overlap itself. *)
      if !transversal_layers && not (is_port fa) && not (is_port fb) then
        Sysc_lin.declare_apart (block_base e fa) (block_base e fb) n;
      (* The certified op list (`Sysc_transversal.two_block_ops`; qubit q < n of A, else q - n of B),
         emitted in order.  A run of one 1q gate over every qubit of one block (any order: the
         gates commute) and a run of one 2q gate pairing qubit i of A with qubit i of B are loops;
         anything else (the pairs a relabelling made non-affine) is written out op by op. *)
      let block k = if k = 0 then fa else fb in
      let qubit q = block_qubit_at e (block (q / n)) (Lit (q mod n)) in
      let rec take k l = if k = 0 then Some ([], l) else
          match l with [] -> None | x :: t -> Option.map (fun (a, b) -> (x :: a, b)) (take (k - 1) t) in
      let loop_of g run =
        let qs = List.map snd run in
        if List.exists (fun (g', _) -> g' <> g) run then None
        else if List.for_all (fun q -> List.length q = 1) qs then
          let sorted = List.sort compare (List.concat qs) in
          let k = List.hd sorted / n in
          if sorted <> List.init n (fun i -> (k * n) + i) then None else
          let v = fresh e "rv_tv" in Some (For (v, Lit 0, Lit n, Op (G1 (g, block_qubit_at e (block k) (Var v)))))
        else if qs = List.init n (fun i -> [ i; n + i ]) then
          let v = fresh e "rv_tv" in
          if !transversal_layers then Hashtbl.replace independent_binders v ();
          Some (For (v, Lit 0, Lit n, Op (G2 (g, block_qubit_at e fa (Var v), block_qubit_at e fb (Var v)))))
        else None in
      let rec emit acc = function
        | [] -> seq_all (List.rev acc)
        | ((g, qs) :: tl) as l ->
            match Option.bind (take n l) (fun (run, rest) -> Option.map (fun p -> (p, rest)) (loop_of g run)) with
            | Some (p, rest) -> emit (p :: acc) rest
            | None ->
                let p = match qs with
                  | [ q ] -> Op (G1 (g, qubit q))
                  | [ a; b ] -> Op (G2 (g, qubit a, qubit b))
                  | _ -> refuse "transversal %s: an op %s of arity %d" gate g (List.length qs) in
                emit (p :: acc) tl in
      emit [] ops
  | [ f ] when (match Sysc_transversal.realise (factor_code e f) gate with
      | Ok (Sysc_transversal.Declared { Code.trelabel = None; _ }) -> true | _ -> false) ->
      (* a declared gate with no move: its certified ops on the block, in order *)
      (match Sysc_transversal.realise (factor_code e f) gate with
       | Ok (Sysc_transversal.Declared g) ->
           seq_all (List.map (fun (o, qs) -> match qs with
               | [ q ] -> Op (G1 (o, block_qubit_at e f (Lit q)))
               | [ a; b ] -> Op (G2 (o, block_qubit_at e f (Lit a), block_qubit_at e f (Lit b)))
               | _ -> refuse "transversal %s: an op %s of arity %d" gate o (List.length qs)) g.Code.tops)
       | _ -> assert false)
  | f :: _ ->
      (match Sysc_transversal.admits (code_of_family e f.Qec_ast.lfam) gate with
       | Error m -> refuse "%s" m
       | Ok () -> refuse "transversal %s on one block is not expanded yet (it moves the block's layout)" gate)
  | [] -> refuse "transversal %s names no block" gate

let expand_prepare (e : env) (st : Qec_ast.pstate) (dst : Qec_ast.pdest) : prog =
  let code = e.code and n = n_of e in
  match dst with
  | Qec_ast.PFresh b ->
      require_width "a preparation destination" b (Lit 1);
      let g, off = port_of e b.lo in
      let base = fold (Add (Var (base_var g), off)) in
      let layer = match st with
        | Qec_ast.PSZero ->
            let zrows = List.filter (fun h -> Code.uniform_kind h = Some Code.PZ) code.Code.stabs in
            if not (Code.is_css code) || List.exists (fun (h : Code.oper) -> h.negative) zrows then
              refuse "|0> on fresh qubits needs a CSS code with positive Z-type checks";
            (match code.Code.log_z with
             | op :: _ when Code.uniform_kind op = Some Code.PZ && not op.Code.negative -> ()
             | _ -> refuse "|0> on fresh qubits needs a positive Z-type logical Z representative");
            Skip
        | Qec_ast.PSPlus ->
            let xrows = List.filter (fun h -> Code.uniform_kind h = Some Code.PX) code.Code.stabs in
            if not (Code.is_css code) || List.exists (fun (h : Code.oper) -> h.negative) xrows then
              refuse "transversal |+> needs a CSS code with positive X-type checks";
            (match code.Code.log_x with
             | op :: _ when Code.uniform_kind op = Some Code.PX && not op.Code.negative -> ()
             | _ -> refuse "transversal |+> needs a positive X-type logical X representative");
            let v = fresh e "rv_h" in
            For (v, Lit 0, Lit n, Op (G1 ("H", QG (g, fold (Add (off, Var v))))))
        | Qec_ast.PSYPlus -> Skip in
      (match st with
       (* |Y+> is a resource state: the machine's factory delivers it encoded, as it does |T> *)
       | Qec_ast.PSYPlus -> request_state e 3 ~out_q:n g (fun i -> fold (Add (off, Lit i)))
       | _ when !prep_before_merge -> layer
       | _ -> seq layer (reencode e ~port:true base))
  | Qec_ast.PLogical f ->
      let code = factor_code e f in
      let n = code.Code.n in
      if code.Code.k <> 1 || fold f.Qec_ast.logical <> Lit 0 then
        refuse "preparing an existing logical qubit is supported only at logical 0 of a k=1 code";
      if is_port f then refuse "preparing an existing block addresses a data block";
      if not (Code.is_css code) then refuse "preparing an existing logical qubit needs a CSS code";
      let basis, axis = match st with
        | Qec_ast.PSZero -> Sys_ast.BZ, Sys_ast.PaX
        | Qec_ast.PSPlus -> Sys_ast.BX, Sys_ast.PaZ
        | Qec_ast.PSYPlus -> refuse "|Y+> on an existing block has no single-basis physical preparation" in
      let bits = fresh e "o" and v = fresh e "rv_reset" in
      let site = QD (fold (Add (block_base e f, Var v))) in
      let bit = BI (bits, Var v, Lit 1) in
      seq_all
        [ IDef (bits, Lit n, Rec)
        ; For (v, Lit 0, Lit n, seq (Op (Meas (basis, site, bit))) (Op (Frame ([ bit ], [ (site, axis) ]))))
        ; reencode ~code e ~port:false (block_base e f) ]

let expand_magic (e : env) (k : Qec_ast.magic_kind) (count : idx) (dst : Qec_ast.band option) : prog =
  let kind, per_state = match k with
    | Qec_ast.MTState -> 0, 1 | Qec_ast.MCczState -> 1, 3
    | Qec_ast.MAutoCczState -> 2, 9 in
  let b = match dst with Some b -> b | None -> refuse "a magic statement names no destination block" in
  require_width "magic destination" b (fold (Mul (count, Lit per_state)));
  let out_q = per_state * n_of e in
  let g, off = port_of ~last:(fold (Sub (b.hi, Lit 1))) e b.lo in
  let one (offset : idx) =
    request_state e kind ~out_q g (fun i -> fold (Add (off, Add (offset, Lit i)))) in
  match fold count with
  | Lit 0 -> Skip
  | Lit 1 -> one (Lit 0)
  | c -> let v = fresh e "rv_m" in For (v, Lit 0, c, one (fold (Mul (Var v, Lit out_q))))

let frame_ops (e : env) (reads : band list) (tgt : Qec_ast.ltarget) : prog =
  seq_all (List.map (fun f ->
    match fold f.Qec_ast.logical with
    | Lit j ->
        let sites = List.map (fun (q, p) -> (q, paxis_of p)) (factor_sites e f j) in
        Op (Frame (reads, sites))
    | l ->
        (* a symbolic index: the frame helper, with the reads passed as bands *)
        check_family e f;
        let port = is_port f in
        let shape = List.map (function
          | BQ (Syn, _, _) -> RSyn | BQ (Rec, _, _) -> RRec | BS (r, _) -> RSrc r
          | b -> refuse "a frame with a symbolic logical index reads %s, which has no helper form"
                   (band_pretty b)) reads in
        let args = List.concat_map (function
          | BQ (k, lo, len) -> [ fold (Add (qframe e k, lo)); len ]
          | BS (_, i) -> [ i ]
          | _ -> []) reads in
        let code = factor_code e f in
        let name = frame_name ?tag:(code_tag code) f.Qec_ast.lkind ~port shape in
        need_helper (lazy (frame_helper code f.Qec_ast.lkind ~port shape)) name;
        Call (name, l :: block_base e f :: args)) tgt)

(* ---- synthesized rotations (DECLARED_TRIP_CLOCKS.md §3; Rotation_synthesis) ----

   When the .qec carries the item gadgets of the certified words (`--opt synth-rotations`),
   a rotation is a call of the word walk for its sign and axis shape: a loop over the word's
   positions whose body runs the item of that position's code (`Cases` on a listing table),
   each item ordinary surgery on the rotation's wires.  A wire is the factor's flat qubit
   index W: the factor reads `LogicData[(db + W)/k][(db + W)%k]` (`[db + W][0]` when k = 1),
   which is how an item addresses its formal `w_i`, with `db` the caller's data base.

   A MULTI-CODE FILE carries, per family F of a rotation axis, copies of the items addressed
   family-locally (`Clone_by_family.synth_items`: wire w of F is F's block w / k, logical w mod k).
   A rotation calls the word walk of its axis' family, `synthRot<sign><shape>__F`, with each
   factor's family-local flat wire (`F[b][l]` is wire b * k + l of F) and data base 0; the walk
   runs F's items.  An axis over two families is refused. *)
let walk_requests : (string * bool * Qppm_ast.pkind list * string option) list ref = ref []
let synth_available (e : env) =
  List.exists (fun (n, _) -> has_prefix "synthItem" n) e.qec_gadgets

let flat_wire (e : env) (f : Qec_ast.lfactor) : idx =
  if is_port f then refuse "`%s`: a synthesized rotation about a logical-ancilla factor" e.unit_name;
  let k = e.code.Code.k in
  let flat = match fold f.Qec_ast.patch, fold f.Qec_ast.logical with
    | p, Lit 0 when k = 1 -> p
    | Div (x, Lit k1), Mod (x', Lit k2) when k1 = k && k2 = k && Gexpr.equal_shared x x' -> x
    | p, l -> refuse "`%s`: rotation factor LogicData[%s][%s] is not the flat qubit index an item \
                      addresses" e.unit_name (pp p) (pp l) in
  let db = Qec_ast.data_base_formal in
  if not (List.mem db e.formals) then flat
  else
    let rec spine x acc = match x with Add (a, b) -> spine a (spine b acc) | x -> x :: acc in
    let terms = spine flat [] in
    match List.partition (fun t -> t = Var db) terms with
    | [ _ ], rest -> fold (List.fold_left (fun a t -> Add (a, t)) (Lit 0) rest)
    | _ -> refuse "`%s`: rotation factor `%s` does not add the data base once" e.unit_name (pp flat)

(* Multi-code (`is_multi`, the predicate the L2 census uses too): the one family of a synthesized
   rotation's axis; [None] in a one-code file.  An axis over two families is refused. *)
let synth_family (axis : Qec_ast.ltarget) : string option =
  if not (is_multi ()) || axis = [] then None else
  match List.sort_uniq compare (List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lfam) axis) with
  | [ fam ] -> Some fam
  | fams ->
      refuse "a synthesized rotation's axis spans the families %s; the items of its word address the \
              wires of one family" (String.concat ", " fams)

(* Multi-code: a factor's flat wire within its family, b * k + l for `F[b][l]` (the item copy's
   formal; `Clone_by_family.synth_items`). *)
let family_flat_wire (e : env) (f : Qec_ast.lfactor) : idx =
  if is_port f then refuse "`%s`: a synthesized rotation about a logical-ancilla factor" e.unit_name;
  check_family e f;
  let k = (factor_code e f).Code.k in
  match fold f.Qec_ast.patch, fold f.Qec_ast.logical with
  | p, Lit 0 when k = 1 -> p
  | Div (x, Lit k1), Mod (x', Lit k2) when k1 = k && k2 = k && Gexpr.equal_shared x x' -> x
  | p, l -> fold (Add (Mul (p, Lit k), l))

let expand_synth_rotation (e : env) ~neg ~(axis : Qec_ast.ltarget) ~exp : prog =
  if axis = [] then Skip else begin
    let kinds = List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lkind) axis in
    let shape = Rotation_synthesis.shape kinds in
    let fam = synth_family axis in
    let name = match fam with
      | None -> Rotation_synthesis.rotation_name neg shape
      | Some fam -> Rotation_synthesis.family_rotation_name neg shape fam in
    if not (List.exists (fun (n, _, _, _) -> n = name) !walk_requests) then
      walk_requests := (name, neg, kinds, fam) :: !walk_requests;
    match fam with
    | None ->
        let db = Qec_ast.data_base_formal in
        let db_arg = if List.mem db e.formals then Var db else Lit 0 in
        Call (name, [ fold exp ] @ List.map (flat_wire e) axis @ [ db_arg ])
    | Some _ ->
        (* the family's items address its wires from 0: no data base *)
        Call (name, [ fold exp ] @ List.map (family_flat_wire e) axis @ [ Lit 0 ])
  end

let expand_rotation (e : env) ~neg ~(axis : Qec_ast.ltarget) ~exp ~magic ~rounds : prog =
  if synth_available e then expand_synth_rotation e ~neg ~axis ~exp else begin
  List.iter (fun (f : Qec_ast.lfactor) -> match fold f.Qec_ast.logical with
    | Lit _ -> ()
    | l -> refuse "`%s`: a ppmrot axis names the symbolic logical index `%s`.  A rotation reaches \
                   the .sysprog only as the opaque `ppm_rotate`, whose concrete circuit is the \
                   synthesized word (rotation synthesis v2), which this .qec does not carry"
             e.unit_name (pp l)) axis;
  let combos = List.fold_left (fun acc f ->
    List.concat_map (fun (present, cases) ->
      List.map (fun (p, j) -> (fold (Mul (present, p)), cases @ [ (f, j) ])) (factor_cases e f)) acc)
    [ (Lit 1, []) ] axis in
  if List.length combos > 256 then refuse "a rotation axis has more than 256 representative combinations";
  (* multi-code: the axis' blocks share one code, whose rounds the rotation's records count *)
  let per = match e.families with
    | None -> per_round e
    | Some _ ->
        (match List.sort_uniq compare (List.map (fun f -> (factor_code e f).Code.name) axis) with
         | [ _ ] -> Code.check_count (factor_code e (List.hd axis))
         | names -> refuse "`%s`: a ppmrot axis over the codes %s; a rotation's extraction records count one code's checks" e.unit_name (String.concat ", " names)) in
  let bits = fold (Mul (magic, Mul (rounds, Lit per))) in
  seq_all (List.map (fun (present, cases) ->
    let negative = List.fold_left (fun s (f, j) ->
      s <> (factor_row (factor_code e f) f.Qec_ast.lkind j).Code.negative) neg cases in
    let sites = List.concat_map (fun (f, j) ->
      List.map (fun (q, p) -> (q, paxis_of p)) (factor_sites e f j)) cases in
    when_present e present (Op (Rotate (negative, exp, magic, rounds, bits, sites)))) combos)
  end

let rename_binder (e : env) (v : string) (x : idx) (fresh_v : string) : idx =
  fold (subst_idx [ v, Var fresh_v ] x)

let band_rename (e : env) v fv = function
  | BQ (k, lo, len) -> BQ (k, rename_binder e v lo fv, rename_binder e v len fv)
  | BI (g, lo, len) -> BI (g, rename_binder e v lo fv, rename_binder e v len fv)
  | BA (k, lo, len) -> BA (k, rename_binder e v lo fv, rename_binder e v len fv)
  | BS (r, i) -> BS (r, rename_binder e v i fv)

let band_len = function
  | BQ (_, _, len) | BI (_, _, len) | BA (_, _, len) -> len
  | BS _ -> Lit 1

(* ---- high-rate surgery windows (owner decision 2026-10-07 "Parallel surgery lowering") ----

   A window `SYS W = surgery P.. on B.. with ancilla[..) -> c[..)` binds the system's slots to blocks; its
   ancilla band (already allocated) holds every slot's part ancilla in slot order, then the bridges.  A slot's
   baseline rows in a round are the code's checks in declared order (a deformed check times Z on all
   its declared ancilla sites), then the part's new checks (data site, X on its ancilla sites, X on every
   bridge that names it).  The explicit larger check band selects the certified one-slot graph protocol:
   its cycle rows follow the new checks, and its physical recovery replaces logical split frames.

   First form: the rounds are written in the unit (one fresh check qubit per row and round, as
   `check_circuit` writes a check); the per-part helpers of form B' are the scale step.
   - `extract surgery W rounds=r using U -> syndrome[S)`: round t's row i writes syndrome[S.lo + t*rows + i].
   - the decode of S: the decode, then product j's outcome record c[lo + j], the parity of the last round's
     rows its `gives` rows name (a record parity reads decoded bits only, so the outcomes follow the decode).
   - `split`: every ancilla qubit measured in Z into the readout band, that band decoded, then each `by` row
     (the parts', then the system's) a parity of its readout bits into a fresh record and the frame of its
     logical rows conditioned on that record (a frame's reads are a conjunction, so the parity is explicit).
   The ancilla group is released by P4 after its last use. *)
let file_surgery : Qec_ast.surgery_decl list ref = ref []

type window_slot =
  { ws_part : Qec_ast.surgery_part
  ; ws_factor : Qec_ast.lfactor        (* the bound block, logical 0 *)
  ; ws_n : int                         (* its code's data qubits *)
  ; ws_checks : int                    (* its code's checks *)
  ; ws_aoff : int                      (* its part ancilla in the window band *)
  ; ws_roff : int                      (* its rows in a round *)
  ; ws_bsites : int array              (* its bridge sites: local id j is window bridge ws_bsites.(j) *)
  ; ws_unit : string                   (* the round unit it calls (shared by every slot of one shape) *)
  ; ws_base : Code.oper array          (* its rows: the part's deformed checks (one array for every slot of the
                                          part), then its new checks; data q < n, part ancilla n + k, bridge
                                          site n + pancilla + j *)
  ; ws_news : Code.oper array }

(* a slot's row i, and its rows as a list *)
let slot_row (x : window_slot) (i : int) : Code.oper =
  let nb = Array.length x.ws_base in
  if i < nb then x.ws_base.(i) else x.ws_news.(i - nb)
let slot_rows_list (x : window_slot) : Code.oper list = Array.to_list x.ws_base @ Array.to_list x.ws_news

(* Optimization `layered-windows` (off by default): a window's round unit runs its rows as one
   layered round, as `layered-rounds` runs a round helper's: every row's preparation, then the
   rows' ladder gates by step (`layer_ladders`: a gate after every earlier-placed gate of another
   Pauli on its qubit), then every measurement.  In row order, one check circuit after another, the
   rows of a patch wait row of faces after row of faces (a 25 x 25 part: 26 waves, 8.9 us a round).
   Each row keeps its own check qubit and outcome.  C2 (Sysc_templates.check_window) reads the
   unit's body as emitted: every operation acts on one row's check qubit, on every qubit the
   operations of different Paulis order the rows without a cycle (so the body is the rows'
   circuits one after another, up to commuting operations), and each row's operations measure its
   row.  With `route-rounds` the round is one run that P4 covers with one route, as a round
   helper's (Sysc.compile). *)
let layered_windows = ref false

(* With `layered-windows` and `parallel-decode`, a window of several slots lays its syndrome band out
   slot by slot (slot k's rows of every round together, from k's row offset times the rounds), and
   its decode is one job per slot, as `parallel-decode` decodes an extraction block by block; the
   outcome parities read the last round of each slot where it lies.  Otherwise round by round, one
   job.  Only over a literal count of rounds (extract_window already refuses any other; checked here
   too, since the layout multiplies by it). *)
let slot_major_windows (slots : int) (rounds : idx) : bool =
  !layered_windows && !parallel_decode && slots > 1 && (match fold rounds with Lit r -> r >= 1 | _ -> false)

type window =
  { w_sys : Qec_ast.surgery_system
  ; mutable w_slots : window_slot array
  ; w_group : string; w_off : idx      (* the window band: group and offset *)
  ; w_parts : int                      (* the parts' ancilla; the bridges follow *)
  ; w_anc : int; mutable w_rows : int
  ; mutable w_graph : Qec_surgery_certificate.graph_descriptor option
  ; w_out : Qec_ast.band
  ; w_targets : Qec_ast.ltarget list   (* the statement's products, in outcome order *)
  ; mutable w_syn : (idx * Qec_ast.band) option   (* extracted: rounds, syndrome band *)
  ; mutable w_decoded : bool }

let windows : (string * string, window) Hashtbl.t = Hashtbl.create 4

(* What C2 checks of a round unit (Sysc_templates.check_window): each row's circuit as emitted, the
   qubits and Paulis of the row it must measure, and its sign. *)
type window_cert =
  { wc_unit : string; wc_name : string
  ; wc_rows : (prog * qubit * (qubit * Code.pauli) list * bool) list    (* circuit, check qubit, row, sign *)
  ; wc_layered : bool }   (* `layered-windows`: C2 reads the rows' circuits from the unit's body *)
let window_certs : window_cert list ref = ref []

(* Form B' (design 3.5, revision 3): one round unit per slot SHAPE, shared by every slot and window
   of that shape: the part, whether its block is an encoded ancilla (port), and the pattern of its
   bridge sites (which new checks carry which local bridge id).  Formals: `dbase` its block,
   `pbase` its part ancilla, `cbase` its rows' outcomes (absolute syndrome), `wtop` the end of the
   window band, `bq<j>` bridge site j.  A unit is checked once (row commutation, C2), however many
   slots call it. *)
type window_unit =
  { wu_rows : int; wu_n : int; wu_pancilla : int; wu_bridges : int; wu_port : bool
  ; mutable wu_facts : (string * string * idx) list }
    (* frame facts `a >= b + k` P6 and C6 read (Sysc_schedule.frame_facts), each proved at every
       call after P5 (Sysc.compile): the frame above the window band (and above a port block), the
       part ancilla and the bridge sites inside the band; a port block and the band in the order
       every call places them *)
let window_units : (string, window_unit) Hashtbl.t = Hashtbl.create 4
let window_unit_qubits n = match Hashtbl.find_opt window_units n with
  | Some u -> Some (u.wu_n + u.wu_pancilla + u.wu_bridges + u.wu_rows) | None -> None
let is_window_unit n = Hashtbl.mem window_units n
let bq_formal j = "bq" ^ string_of_int j
(* the calls of round units an `extract surgery` emits, per (unit, window): (round unit, slots) *)
let window_calls : (string * string, (string * int) list) Hashtbl.t = Hashtbl.create 4

let find_window (e : env) (w : string) : window =
  match Hashtbl.find_opt windows (e.unit_name, w) with
  | Some x -> x
  | None -> refuse "%s: no open surgery window `%s`" e.unit_name w

(* per part name: the code's checks with the part's deforms (open_window), shared by every slot of the part *)
let deformed_checks : (string, Code.oper array) Hashtbl.t = Hashtbl.create 8

(* One registration path for the baseline and explicitly selected graph rounds.  C2 later
   checks these same rows against the emitted circuit; declaration and index mistakes fail here. *)
let register_window_unit (e : env) wname (part : Qec_ast.surgery_part)
    ~n ~(base : Code.oper array) ~(news : Code.oper array) ~unit ~nb ~port =
  let nrows = Array.length base + Array.length news in
  (match Hashtbl.find_opt window_units unit with
       | Some u when u.wu_rows <> nrows || u.wu_n <> n || u.wu_bridges <> nb ->
           refuse "%s: window `%s`: round unit `%s` has two shapes" e.unit_name wname unit
       | Some _ -> ()
       | None ->
           (* the unit's rows commute, as placed in it (pairs sharing a qubit): a deform or bridge site
              on the wrong row or qubit shows here.  Rows of two slots share only bridge sites, where
              both carry X, so the units' checks cover the window. *)
           let at = Hashtbl.create 1024 in
           let arr = Array.append base news in
           Array.iteri (fun r (h : Code.oper) ->
               let odd = Hashtbl.create 16 in
               List.iter (fun (q, p) -> List.iter (fun (r', p') ->
                   if p' <> p then Hashtbl.replace odd r' (not (Option.value ~default:false (Hashtbl.find_opt odd r'))))
                   (Hashtbl.find_all at q)) h.Code.sites;
               Hashtbl.iter (fun r' flip -> if flip then
                   refuse "%s: window `%s`: rows %d and %d of part `%s` anticommute (a lowering or declaration error)"
                     e.unit_name wname r' r part.Qec_ast.pname) odd;
               List.iter (fun (q, p) -> Hashtbl.add at q (r, p)) h.Code.sites) arr;
           Hashtbl.replace window_units unit
             { wu_rows = nrows; wu_n = n; wu_pancilla = part.Qec_ast.pancilla; wu_bridges = nb; wu_port = port
             ; wu_facts = [] })

let open_window (e : env) ~(sys : string) ~(wname : string) ~(products : Qec_ast.ltarget list)
    ~(blocks : (string * idx) list) ~(sanc : Qec_ast.band) ~(sout : Qec_ast.band) : prog =
  if Hashtbl.mem windows (e.unit_name, wname) then refuse "%s: surgery window `%s` opened twice" e.unit_name wname;
  let decl what f = match List.find_map f !file_surgery with
    | Some x -> x | None -> refuse "%s: %s is not declared" e.unit_name what in
  let s = decl ("system `" ^ sys ^ "`") (function Qec_ast.SSystem s when s.Qec_ast.sname = sys -> Some s | _ -> None) in
  let nslots = List.length blocks in
  let blocks = Array.of_list blocks in
  let parts = Array.make nslots None in
  List.iter (function
      | Qec_ast.SrSlot (lo, hi, p) ->
          let part = decl ("part `" ^ p ^ "`") (function Qec_ast.SPart q when q.Qec_ast.pname = p -> Some q | _ -> None) in
          for i = lo to hi - 1 do
            if i < 0 || i >= nslots || parts.(i) <> None then
              refuse "%s: window `%s`: slot %d of system `%s` is outside its %d bound blocks or bound twice" e.unit_name wname i sys nslots;
            parts.(i) <- Some part
          done
      | _ -> ()) s.Qec_ast.srows;
  let parts = Array.mapi (fun i p -> match p with
      | Some p -> p | None -> refuse "%s: window `%s`: slot %d has no part" e.unit_name wname i) parts in
  let bridged = Hashtbl.create 8 in
  List.iter (function
      | Qec_ast.SrBridge (b, l) ->
          if b < 0 || b >= s.Qec_ast.sbridges then refuse "%s: window `%s`: bridge %d outside %d" e.unit_name wname b s.Qec_ast.sbridges;
          List.iter (fun key -> Hashtbl.replace bridged key (b :: Option.value ~default:[] (Hashtbl.find_opt bridged key))) l
      | _ -> ()) s.Qec_ast.srows;
  let w_parts = Array.fold_left (fun a (p : Qec_ast.surgery_part) -> a + p.Qec_ast.pancilla) 0 parts in
  let template = match products with (f :: _) :: _ -> f | _ -> refuse "%s: window `%s` measures no product" e.unit_name wname in
  let aoff = ref 0 and roff = ref 0 in
  let slots = Array.mapi (fun sl (part : Qec_ast.surgery_part) ->
      let fam, blk = blocks.(sl) in
      let f = { template with Qec_ast.lfam = fam; patch = blk; logical = Lit 0; lkind = Qppm_ast.Z } in
      check_family e f;
      let code = factor_code e f in
      if code.Code.name <> part.Qec_ast.pcode then
        refuse "%s: window `%s`: slot %d is bound to a `%s` block, its part `%s` is on `%s`" e.unit_name wname sl
          code.Code.name part.Qec_ast.pname part.Qec_ast.pcode;
      let n = code.Code.n in
      let news = List.filter_map (function Qec_ast.PrNew (neg, site, ancs) -> Some (neg, site, ancs) | _ -> None) part.Qec_ast.prows in
      (* the slot's bridge sites, local ids in first-use order (two new checks naming one bridge
         share its id) *)
      let bsites = ref [] in
      let local b = match List.assoc_opt b !bsites with
        | Some j -> j | None -> let j = List.length !bsites in bsites := !bsites @ [ (b, j) ]; j in
      let pattern = List.mapi (fun i _ ->
          (i, List.map local (List.sort_uniq compare (Option.value ~default:[] (Hashtbl.find_opt bridged (sl, i)))))) news in
      let anc k = n + k and bsite j = n + part.Qec_ast.pancilla + j in
      let sorted sites = List.sort (fun (a, _) (b, _) -> compare a b) sites in
      (* the code's checks with the part's deforms, once per part (every slot of a part shares them: a window of
         1,456 port slots searched the part's rows once per check and slot, for hours) *)
      let base = match Hashtbl.find_opt deformed_checks part.Qec_ast.pname with
        | Some b -> b
        | None ->
            let pairs = List.filter_map (function Qec_ast.PrDeform (j, k) -> Some (j, k) | _ -> None)
                part.Qec_ast.prows in
            let deforms =
              try Surgery_algebra.group_deformations ~checks:(List.length code.Code.stabs)
                  ~ancilla:part.Qec_ast.pancilla pairs
              with Invalid_argument m -> refuse "%s: window `%s`: %s" e.unit_name wname m in
            let b = Array.of_list (List.mapi (fun i (h : Code.oper) ->
                { h with Code.sites = sorted (h.Code.sites @ List.map (fun k -> (anc k, Code.PZ)) deforms.(i)) })
                code.Code.stabs) in
            Hashtbl.replace deformed_checks part.Qec_ast.pname b; b in
      let news = List.map2 (fun (neg, site, ancs) (_, js) ->
          { Code.negative = neg
          ; sites = sorted ((match site with Some (l, q) -> [ (q, Surgery_algebra.code_pauli l) ] | None -> [])
                            @ List.map (fun k -> (anc k, Code.PX)) ancs
                            @ List.map (fun j -> (bsite j, Code.PX)) js) }) news pattern in
      (* the slot's rows are the shared base then its news; no copy of the base per slot (a window of 4,440 LP24
         slots held 17M copied rows) *)
      let nrows = Array.length base + List.length news in
      let port = is_port f in
      let shape = String.concat "" (List.filter_map (fun (i, js) ->
          if js = [] then None else Some (Printf.sprintf "_n%db%s" i (String.concat "b" (List.map string_of_int js)))) pattern) in
      let unit = Printf.sprintf "surgeryRound_%s%s%s" part.Qec_ast.pname (if port then "_port" else "") shape in
      let nb = List.length !bsites in
      register_window_unit e wname part ~n ~base ~news:(Array.of_list news) ~unit ~nb ~port;
      let x = { ws_part = part; ws_factor = f; ws_n = n; ws_checks = List.length code.Code.stabs
              ; ws_aoff = !aoff; ws_roff = !roff; ws_bsites = Array.of_list (List.map fst !bsites); ws_unit = unit
              ; ws_base = base; ws_news = Array.of_list news } in
      aoff := !aoff + part.Qec_ast.pancilla; roff := !roff + nrows; x) parts in
  let w_anc = w_parts + s.Qec_ast.sbridges in
  require_width "surgery window ancilla band" sanc (Lit w_anc);
  require_width "surgery window outcome band" sout (Lit s.Qec_ast.smeasures);
  let g, off = anc_group e sanc in
  Hashtbl.replace windows (e.unit_name, wname)
    { w_sys = s; w_slots = slots; w_group = g; w_off = off; w_parts; w_anc; w_rows = !roff; w_out = sout; w_targets = products
    ; w_graph = None; w_syn = None; w_decoded = false };
  Skip

let extract_window (e : env) (wname : string) (rounds : idx) (u : Qec_ast.band) (s : Qec_ast.band) : prog =
  let w = find_window e wname in
  if w.w_syn <> None then refuse "%s: surgery window `%s` extracted twice" e.unit_name wname;
  (* the outcomes read the last round *)
  (match fold rounds with
   | Lit r when r >= 1 -> ()
   | r -> refuse "%s: window `%s` is extracted over %s rounds; a literal count of at least 1 is required" e.unit_name wname (pp r));
  (* The check-band width is the existing serialized protocol selector: baseline rows retain
     legacy split frames; the exact larger width selects the admitted graph cycles and physical
     recovery.  Admission and lowering use one descriptor, never code-name/provider state. *)
  let check_rows = match fold (width_of u) with
    | Lit n -> n
    | n -> refuse "%s: window `%s`: symbolic check-band width %s" e.unit_name wname (pp n) in
  let parts = Array.to_list (Array.map (fun x -> x.ws_part) w.w_slots) in
  let codes = Array.to_list (Array.map (fun x -> factor_code e x.ws_factor) w.w_slots) in
  let graph =
    try Qec_surgery_certificate.select_graph_protocol ~codes ~parts ~system:w.w_sys ~check_rows ()
    with Qec_surgery_certificate.Invalid m -> refuse "%s: window `%s`: %s" e.unit_name wname m in
  (match graph with
   | None -> ()
   | Some g ->
       let x = w.w_slots.(0) in
       let news = Array.append g.Qec_surgery_certificate.gd_new g.gd_cycles in
       let unit = x.ws_unit ^ "_graph" in
       register_window_unit e wname x.ws_part ~n:x.ws_n ~base:g.gd_base ~news ~unit ~nb:0
         ~port:(is_port x.ws_factor);
       w.w_slots <- [| { x with ws_base = g.gd_base; ws_news = news; ws_roff = 0; ws_unit = unit } |];
       w.w_rows <- Array.length g.gd_base + Array.length news;
       w.w_graph <- Some g);
  require_width "surgery check band" u (Lit w.w_rows);
  require_width "surgery syndrome band" s (fold (Mul (rounds, Lit w.w_rows)));
  w.w_syn <- Some (rounds, s);
  (* Each round calls every slot's round unit (one generated unit per slot shape, see `window_unit`).
     A round written inline made C6's trip check compare every two operations of consecutive rounds
     on a common qubit (LP24 window0: over 2,000 s); a call is compared by its footprint. *)
  Array.iter (fun (sl : window_slot) ->
      if List.mem_assoc sl.ws_unit e.qec_gadgets then refuse "gadget `%s` shadows a surgery round unit" sl.ws_unit;
      let u = Hashtbl.find window_units sl.ws_unit in
      if not (Hashtbl.mem dispatch_units sl.ws_unit) then begin
        let qubit i =
          if i < sl.ws_n then (let a = fold (Add (Var "dbase", Lit i)) in if u.wu_port then QP a else QD a)
          else if i < sl.ws_n + u.wu_pancilla then QP (fold (Add (Var "pbase", Lit (i - sl.ws_n))))
          else QP (Var (bq_formal (i - sl.ws_n - u.wu_pancilla))) in
        let wk = "sw" in
        let rows = List.mapi (fun j (h : Code.oper) ->
            let chunk = check_circuit ~anc:(QG (wk, Lit j)) ~dq:qubit ~out:(BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1)) h in
            (chunk, QG (wk, Lit j), List.map (fun (i, p) -> (qubit i, p)) h.Code.sites, h.Code.negative)) (slot_rows_list sl) in
        window_certs := { wc_unit = sl.ws_unit; wc_name = wname; wc_rows = rows; wc_layered = !layered_windows } :: !window_certs;
        (* `layered-windows`: preparations, the ladders by step, measurements (the round helper's
           layered form; the candidate orders are its own, on the window's rows) *)
        let layered () =
          let hs = Array.of_list (slot_rows_list sl) in
          let parts = Array.mapi (fun j h ->
              check_parts ~anc:(QG (wk, Lit j)) ~dq:qubit ~out:(BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1)) h) hs in
          let index = Hashtbl.create 1024 in
          for i = 0 to sl.ws_n + u.wu_pancilla + u.wu_bridges - 1 do Hashtbl.replace index (qubit i) i done;
          let site q = match Hashtbl.find_opt index q with
            | Some i -> i | None -> refuse "%s: a window round ladder names %s, outside its slot" sl.ws_unit (qubit_pretty q) in
          let ladder j = let _, l, _ = parts.(j) in List.map (fun op -> match op with
            | Op (G2 (g, a, b)) when a = QG (wk, Lit j) -> (site b, (match g with "CNOT" -> 'X' | "CY" -> 'Y' | _ -> 'Z'), op)
            | Op (G2 (_, a, _)) -> (site a, 'Z', op)
            | _ -> refuse "%s: a window round ladder holds a non-gate operation" sl.ws_unit) l in
          let n = Array.length hs in
          let support_key j = match Code.support hs.(j) with [] -> 0 | l -> List.fold_left min max_int l in
          let by f = List.stable_sort (fun a b -> compare (f a) (f b)) (List.init n Fun.id) in
          let candidates = [ List.init n Fun.id; List.rev (List.init n Fun.id); by support_key;
                             by (fun j -> - support_key j);
                             by (fun j -> (Code.uniform_kind hs.(j) = Some Code.PZ, support_key j));
                             by (fun j -> (Code.uniform_kind hs.(j) = Some Code.PX, support_key j)) ] in
          let order, placed = layer_ladders hs candidates ladder in
          List.concat_map (fun j -> let p, _, _ = parts.(j) in p) order
          @ List.map (fun (_, _, op) -> op) placed
          @ List.concat_map (fun j -> let _, _, m = parts.(j) in m) order in
        let bqs = List.init u.wu_bridges bq_formal in
        (* the facts every call must establish inside the band (proved after P5); the frame's facts
           and a port block's order against the band are added there (Sysc.compile) *)
        u.wu_facts <- ("wtop", "pbase", Lit u.wu_pancilla)
                      :: List.concat_map (fun q -> [ ("wtop", q, Lit 1); (q, "pbase", Lit u.wu_pancilla) ]) bqs;
        Hashtbl.replace dispatch_units sl.ws_unit
          { uname = sl.ws_unit
          ; uformals = [ "dbase"; "pbase"; "cbase"; "wtop" ] @ bqs
          ; ubody = seq_all (Def (wk, Lit u.wu_rows, GPhys)
                             :: (if !layered_windows then layered () else List.map (fun (c, _, _, _) -> c) rows))
          ; uprogram = false }
      end) w.w_slots;
  let counts = Hashtbl.create 4 in
  Array.iter (fun sl -> Hashtbl.replace counts sl.ws_unit (1 + Option.value ~default:0 (Hashtbl.find_opt counts sl.ws_unit))) w.w_slots;
  Hashtbl.replace window_calls (e.unit_name, wname) (Hashtbl.fold (fun k v acc -> (k, v) :: acc) counts []);
  let band = fold (Add (Var (base_var w.w_group), w.w_off)) in
  let rr = fresh e "rv_r" in
  let lit_rounds = match fold rounds with Lit r -> r | _ -> 0 in
  let args (sl : window_slot) =
    [ block_base e sl.ws_factor
    ; fold (Add (band, Lit sl.ws_aoff))
    ; (if slot_major_windows (Array.length w.w_slots) rounds then
         let nrows = Array.length sl.ws_base + Array.length sl.ws_news in
         fold (Add (qframe e Syn, Add (s.Qec_ast.lo, Add (Lit (sl.ws_roff * lit_rounds), Mul (Var rr, Lit nrows)))))
       else fold (Add (qframe e Syn, Add (s.Qec_ast.lo, Add (Mul (Var rr, Lit w.w_rows), Lit sl.ws_roff)))))
    ; fold (Add (band, Lit w.w_anc)) ]
    @ Array.to_list (Array.map (fun b -> fold (Add (band, Lit (w.w_parts + b)))) sl.ws_bsites) in
  (* A run of consecutive slots of one round unit whose arguments advance by one literal step (a
     family `ALL v . LogicalAncilla[f(v)]`, f affine) is one loop over the run: a window of 1,456
     ports is one call line a round, not 1,456.  Its trips may run together (`family_binders`)
     when every argument that names qubits or outcomes advances by at least what one call covers
     there (a block, the part ancilla, the rows, every bridge site of the unit) and `wtop` does not move:
     disjoint trips, from literals. *)
  (* b - a when it is a literal: equal linear terms (Sysc_lin.exact), the constants' difference *)
  let step a b =
    let ta, ca = Sysc_lin.exact (fold a) and tb, cb = Sysc_lin.exact (fold b) in
    if List.sort compare ta = List.sort compare tb then Some (cb - ca) else None in
  (* the runs, in slot order: (first slot, its arguments, length, common step) *)
  let rec runs acc = function
    | [] -> List.rev acc
    | sl :: rest ->
        let a0 = args sl in
        let rec extend len prev ds = function
          | (sl' : window_slot) :: more when sl'.ws_unit = sl.ws_unit ->
              let a' = args sl' in
              let d' = List.map2 step prev a' in
              if List.mem None d' then (len, ds)
              else (match ds with
                    | Some d when d <> d' -> (len, ds)
                    | _ -> extend (len + 1) a' (Some d') more)
          | _ -> (len, ds) in
        let len, ds = extend 1 a0 None rest in
        runs ((sl, a0, len, ds) :: acc) (List.filteri (fun i _ -> i >= len - 1) rest) in
  let emit (sl, a0, len, ds) = match ds with
    | Some ds when len >= 3 ->
        let d = List.map Option.get ds in
        let u = Hashtbl.find window_units sl.ws_unit in
        let v = fresh e "rv_slot" in
        let cover = u.wu_n :: u.wu_pancilla :: u.wu_rows :: 0 :: List.init u.wu_bridges (fun _ -> u.wu_bridges) in
        if List.nth d 3 = 0 && List.for_all2 (fun d c -> c = 0 || abs d >= c) d cover then Hashtbl.replace family_binders v ();
        [ For (v, Lit 0, Lit len, Call (sl.ws_unit, List.map2 (fun a d -> fold (Add (a, Mul (Lit d, Var v)))) a0 d)) ]
    | Some ds ->
        (* two slots: the second at the first's arguments plus the step *)
        let d = List.map Option.get ds in
        List.init len (fun k -> Call (sl.ws_unit, List.map2 (fun a d -> fold (Add (a, Lit (k * d)))) a0 d))
    | None -> [ Call (sl.ws_unit, a0) ] in
  For (rr, Lit 0, rounds, seq_all (List.concat_map emit (runs [] (Array.to_list w.w_slots))))

(* SYSC_WINDOW_CENSUS=1 (diagnostic): a window phase's emitted size (statements, frame sites, parities,
   loops, calls) and, after a full major GC, the live heap *)
let window_census = Sys.getenv_opt "SYSC_WINDOW_CENSUS" = Some "1"
let census_of (p : prog) : int * int * int * int * int =
  let ops = ref 0 and sites = ref 0 and par = ref 0 and loops = ref 0 and calls = ref 0 in
  let stack = Stack.create () in
  Stack.push p stack;
  while not (Stack.is_empty stack) do
    match Stack.pop stack with
    | Skip | Def _ | IDef _ -> ()
    | Op o -> incr ops; (match o with Frame (_, l) -> sites := !sites + List.length l | Parity _ -> incr par | _ -> ())
    | Seq (a, b) -> Stack.push a stack; Stack.push b stack
    | For (_, _, _, b) -> incr loops; Stack.push b stack
    | Guard (_, b) | GuardNot (_, b) -> Stack.push b stack
    | Call _ -> incr calls
    | Cases (_, arms) -> List.iter (fun (_, b) -> Stack.push b stack) arms
  done;
  (!ops, !sites, !par, !loops, !calls)
let census (what : string) (p : prog) : prog =
  if window_census then begin
    let ops, sites, par, loops, calls = census_of p in
    Gc.full_major ();
    let live = (Gc.stat ()).Gc.live_words * (Sys.word_size / 8) / 1048576 in
    Printf.eprintf "[window] %s: %d ops, %d frame sites, %d parities, %d loops, %d calls; live heap %d MB\n%!"
      what ops sites par loops calls live
  end;
  p

(* the extracted window whose syndrome band this is *)
let window_of_syndrome (e : env) (b : Qec_ast.band) : (string * window) option =
  Hashtbl.fold (fun (u, n) w acc -> match acc, w.w_syn with
      | None, Some (_, s) when u = e.unit_name && lit_eq s.Qec_ast.lo b.Qec_ast.lo && lit_eq s.Qec_ast.hi b.Qec_ast.hi -> Some (n, w)
      | _ -> acc) windows None

(* the bits named an odd number of times, ascending (a row named twice cancels): one sort, not a count per bit
   (a window's product reads thousands of LP24 rows) *)
let odd_bits (bits : int list) : int list =
  let rec go acc = function
    | [] -> List.rev acc
    | x :: rest ->
        let rec skip n = function y :: r when y = x -> skip (n + 1) r | r -> (n, r) in
        let n, r = skip 1 rest in
        go (if n mod 2 = 1 then x :: acc else acc) r in
  go [] (List.sort compare bits)

let mask_tables = ref 0
(* a listing table per content: a window's products of one shape read rows in one pattern *)
let table_by_content : (string, string) Hashtbl.t = Hashtbl.create 64
let content_table (prefix : string) (values : int array) : string =
  let content = prefix ^ ":" ^ String.concat "," (Array.to_list (Array.map string_of_int values)) in
  match Hashtbl.find_opt table_by_content content with
  | Some name -> name
  | None ->
      incr mask_tables;
      let name = Printf.sprintf "%s%d" prefix !mask_tables in
      Sys_ast.register_table name values;
      Hashtbl.replace table_by_content content name;
      name
(* The XOR of the bits at the given offsets of one register band, into `dst`.  A parity's band list is a
   conjunction of the bands' parities (Qec_ast.ParityRec), so a set of scattered bits is never a list of one-bit
   bands: a run is one band; a set dense in its hull a masked parity over the hull, the 0/1 mask a listing table
   (design 3.5, "use the masked form"); a sparse set (a product reading rows of two distant slots, a frame row reading
   the ancilla of every port) a parity over its offsets, read from a table, so no table spans the hull. *)
(* [sparse]: never the masked form (a slot-major window's outcome, whose bits lie a slot's band apart: its hull
   would be read in one frame update) *)
let parity_of_bits ?(sparse = false) (e : env) ~(at : idx -> idx -> band) (bits : int list) (dst : band) : prog =
  match odd_bits bits with
  | [] -> refuse "%s: a window parity reads no bit" e.unit_name
  | lo :: _ as bits ->
      let hi = List.fold_left max lo bits in
      let n = hi - lo + 1 and m = List.length bits in
      if n = m then Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ at (Lit lo) (Lit n) ], dst, Lit n))
      else if n <= 4 * m + 64 && not sparse then begin
        let mask = Array.make n 0 in
        List.iter (fun k -> mask.(k - lo) <- 1) bits;
        let name = content_table "surgeryMask" mask in
        let v = fresh e "rv_parity" in
        Op (Parity (v, Lit n, Arr (name, Var v), [ at (fold (Add (Lit lo, Var v))) (Lit 1) ], dst, Lit n))
      end else begin
        let name = content_table "surgeryOffs" (Array.of_list (List.map (fun k -> k - lo) bits)) in
        let v = fresh e "rv_parity" in
        Op (Parity (v, Lit m, Lit 1, [ at (fold (Add (Lit lo, Arr (name, Var v)))) (Lit 1) ], dst, Lit m))
      end

(* A window frame row's frames: under a guard on the row's record, one call per logical of the unconditional
   logical-frame helper (frame_helper with no reads), whose alternatives hold the code's logical rows once per code
   and letter.  Written site by site, one LP24 window's rows were 4.7M frame sites. *)
let window_frame_calls (e : env) (cond : band) (tgt : Qec_ast.ltarget) : prog =
  Guard ([ cond ], seq_all (List.map (fun (f : Qec_ast.lfactor) ->
      check_family e f;
      let port = is_port f in
      let code = factor_code e f in
      let name = frame_name ?tag:(code_tag code) f.Qec_ast.lkind ~port [] in
      need_helper (lazy (frame_helper code f.Qec_ast.lkind ~port [])) name;
      Call (name, [ fold f.Qec_ast.logical; block_base e f ])) tgt))

(* The rows a product's outcome reads, multiplied: the declared product on the bound blocks, sign
   included, with no ancilla or bridge support.  Re-derived from the rows this lowering emits and the
   statement's targets (the certificate checks the part's algebra; this checks the lowering's indices). *)
(* a logical's row product on its code, per (code, letter, logical): a window's products name the same few *)
let logical_products : (string * Qppm_ast.pkind * int, Surgery_algebra.ps) Hashtbl.t = Hashtbl.create 64

(* [slot_of_block]: the window's slot of each bound block, built once per window (window_slot_of_block) *)
let window_slot_of_block (w : window) : (string * string, int) Hashtbl.t =
  let t = Hashtbl.create (2 * Array.length w.w_slots) in
  Array.iteri (fun i (x : window_slot) ->
      Hashtbl.replace t (x.ws_factor.Qec_ast.lfam, pp (fold x.ws_factor.Qec_ast.patch)) i) w.w_slots;
  t

let check_window_product (e : env) (wname : string) (w : window) (slot_of_block : (string * string, int) Hashtbl.t)
    (j : int) (target : Qec_ast.ltarget) (bits : int list) =
  (* Pauli strings kept sparse (qubit key -> (x, z), phase i^e), multiplied site by site as
     Surgery_algebra.add_letter does: the cost is the rows read, not the window's qubits.  A key is an int: data
     qubit q of slot sl is sl * 2^32 + q, part ancilla a is 2^60 + a, bridge site b is 2^61 + b. *)
  let product () : (int, bool * bool) Hashtbl.t * int ref = (Hashtbl.create 64, ref 0) in
  let data_key sl q = (sl lsl 32) lor q and support = 1 lsl 60 in
  let mul_site (tbl, e4) key (l : Code.pauli) =
    let x, z = Option.value ~default:(false, false) (Hashtbl.find_opt tbl key) in
    let x', z', de = match l with
      | Code.PX -> (not x, z, if z then 2 else 0)
      | Code.PZ -> (x, not z, 0)
      | Code.PY -> (not x, not z, 1 + (if z then 2 else 0)) in
    e4 := (!e4 + de) land 3;
    if x' || z' then Hashtbl.replace tbl key (x', z') else Hashtbl.remove tbl key in
  let got = product () in
  let nslots = Array.length w.w_slots in
  let slot_of_row k =
    let lo = ref 0 and hi = ref (nslots - 1) in
    while !lo < !hi do
      let mid = (!lo + !hi + 1) / 2 in
      if w.w_slots.(mid).ws_roff <= k then lo := mid else hi := mid - 1
    done; !lo in
  List.iter (fun k ->
      if k < 0 || k >= w.w_rows then
        refuse "%s: window `%s`: product %d reads row %d of a round of %d rows (a lowering index error)" e.unit_name wname j k w.w_rows;
      let sl = slot_of_row k in
      let x = w.w_slots.(sl) in
      let h = slot_row x (k - x.ws_roff) in
      let key i =
        if i < x.ws_n then data_key sl i
        else if i < x.ws_n + x.ws_part.Qec_ast.pancilla then support lor (x.ws_aoff + i - x.ws_n)
        else (2 * support) lor x.ws_bsites.(i - x.ws_n - x.ws_part.Qec_ast.pancilla) in
      List.iter (fun (i, l) -> mul_site got (key i) l) h.Code.sites;
      if h.Code.negative then (snd got) := (!(snd got) + 2) land 3) bits;
  let want = product () in
  List.iter (fun (f : Qec_ast.lfactor) ->
      let sl = match Hashtbl.find_opt slot_of_block (f.Qec_ast.lfam, pp (fold f.Qec_ast.patch)) with
        | Some i -> i | None -> refuse "%s: window `%s`: product %d names a block no slot binds" e.unit_name wname j in
      let l = match fold f.Qec_ast.logical with Lit l -> l | _ -> refuse "%s: window `%s`: a symbolic logical index" e.unit_name wname in
      let x = w.w_slots.(sl) in
      let code = factor_code e x.ws_factor in
      let one = match Hashtbl.find_opt logical_products (code.Code.name, f.Qec_ast.lkind, l) with
        | Some o -> o
        | None ->
            let o = Surgery_algebra.product_of_rows x.ws_n code [ (f.Qec_ast.lkind, l) ] in
            Hashtbl.replace logical_products (code.Code.name, f.Qec_ast.lkind, l) o; o in
      (* want := want * one: the phase of `one`, then its letters site by site (X before Z at a
         qubit: i^e X^x Z^z) *)
      (snd want) := (!(snd want) + one.Surgery_algebra.e) land 3;
      for q = 0 to x.ws_n - 1 do
        let gx = Surgery_algebra.get one.Surgery_algebra.x q and gz = Surgery_algebra.get one.Surgery_algebra.z q in
        if gx || gz then begin
          let key = data_key sl q in
          if gx then mul_site want key Code.PX;
          if gz then mul_site want key Code.PZ
        end
      done) target;
  Hashtbl.iter (fun key _ -> if key >= support then
      refuse "%s: window `%s`: the rows product %d reads leave ancilla or bridge support (a lowering index error)" e.unit_name wname j)
    (fst got);
  let same = !(snd got) = !(snd want) && Hashtbl.length (fst got) = Hashtbl.length (fst want)
             && Hashtbl.fold (fun k v ok -> ok && Hashtbl.find_opt (fst want) k = Some v) (fst got) true in
  if not same then
    refuse "%s: window `%s`: the rows product %d reads do not multiply to its declared product (a lowering index error)" e.unit_name wname j

let decode_window ?(joint_split = false) (e : env) (rounds : idx) (wname : string) (w : window) : prog =
  if w.w_graph <> None && not joint_split then
    refuse "%s: graph window `%s` requires adjacent syndrome decode, outcome decode and split" e.unit_name wname;
  let r, s = Option.get w.w_syn in
  if not (lit_eq r rounds) then refuse "%s: window `%s` is decoded over %s rounds, extracted over %s" e.unit_name wname (pp rounds) (pp r);
  if w.w_decoded then refuse "%s: window `%s` decoded twice" e.unit_name wname;
  w.w_decoded <- true;
  let last = fold (Mul (Sub (r, Lit 1), Lit w.w_rows)) in
  let slot_major = slot_major_windows (Array.length w.w_slots) r in
  let rl = match fold r with Lit n -> n | _ -> 0 in
  let slot_rows (x : window_slot) = Array.length x.ws_base + Array.length x.ws_news in
  let slot_of_block = window_slot_of_block w in
  let targets = Array.of_list w.w_targets in
  let outcome (j, l) =
    let bits = List.concat_map (fun (sl, g) ->
        if sl < 0 || sl >= Array.length w.w_slots then refuse "%s: window `%s`: product %d names slot %d" e.unit_name wname j sl;
        let x = w.w_slots.(sl) in
        match List.find_map (function Qec_ast.PrGives (g', neg, _, ns, bs) when g' = g -> Some (neg, ns, bs) | _ -> None) x.ws_part.Qec_ast.prows with
        | None -> refuse "%s: window `%s`: product %d names gives[%d] of part `%s`, which has none" e.unit_name wname j g x.ws_part.Qec_ast.pname
        | Some (true, _, _) ->
            refuse "%s: window `%s`: product %d uses a signed gives row; a constant flip of a record has no .sysprog form yet" e.unit_name wname j
        | Some (false, ns, bs) -> List.map (fun b -> x.ws_roff + b) bs @ List.map (fun i -> x.ws_roff + x.ws_checks + i) ns) l in
    (* a row named twice cancels *)
    let bits = odd_bits bits in
    if bits = [] then refuse "%s: window `%s`: product %d reads no row" e.unit_name wname j;
    if j < 0 || j >= Array.length targets then refuse "%s: window `%s`: product %d has no target" e.unit_name wname j;
    check_window_product e wname w slot_of_block j targets.(j) bits;
    if not slot_major then
      parity_of_bits e ~at:(fun k len -> BQ (Syn, fold (Add (s.Qec_ast.lo, Add (last, k))), len)) bits
        (BQ (Rec, fold (Add (w.w_out.Qec_ast.lo, Lit j)), Lit 1))
    else
      (* row k of the last round, in the slot-major band: its slot's start, the slot's earlier rounds, its
         index in the slot *)
      let at_last k =
        let x = List.find (fun (x : window_slot) -> x.ws_roff <= k && k < x.ws_roff + slot_rows x) (Array.to_list w.w_slots) in
        x.ws_roff * rl + (rl - 1) * slot_rows x + (k - x.ws_roff) in
      parity_of_bits ~sparse:true e ~at:(fun k len -> BQ (Syn, fold (Add (s.Qec_ast.lo, k)), len)) (List.map at_last bits)
        (BQ (Rec, fold (Add (w.w_out.Qec_ast.lo, Lit j)), Lit 1)) in
  let products = List.filter_map (function Qec_ast.SrProduct (j, l) -> Some (j, l) | _ -> None) w.w_sys.Qec_ast.srows in
  let decodes =
    if joint_split then []
    else if not slot_major then [ Op (Decode (rounds, [ BQ (Syn, s.Qec_ast.lo, width_of s) ], None)) ]
    else Array.to_list (Array.map (fun (x : window_slot) ->
        Op (Decode (rounds, [ BQ (Syn, fold (Add (s.Qec_ast.lo, Lit (x.ws_roff * rl))), Lit (rl * slot_rows x)) ], None))) w.w_slots) in
  seq_all (decodes @ List.map outcome products)

let split_window ?graph_outcome (e : env) (wname : string) (b : Qec_ast.band) : prog =
  let w = find_window e wname in
  if w.w_syn = None then refuse "%s: window `%s` is split before its extraction" e.unit_name wname;
  if not w.w_decoded then refuse "%s: window `%s`: its syndrome band is not decoded before its split" e.unit_name wname;
  Hashtbl.remove windows (e.unit_name, wname);
  require_width "surgery readout band" b (Lit w.w_anc);
  let bit k = BQ (Rec, fold (Add (b.Qec_ast.lo, Lit k)), Lit 1) in
  let at k len = BQ (Rec, fold (Add (b.Qec_ast.lo, k)), len) in
  (* every ancilla qubit of the band, in order: one loop (a window of 1,456 ports reads 275k qubits) *)
  let reads = if w.w_anc <= 2 then List.init w.w_anc (fun k -> Op (Meas (Sys_ast.BZ, QG (w.w_group, fold (Add (w.w_off, Lit k))), bit k)))
    else let v = fresh e "rv_read" in
      [ For (v, Lit 0, Lit w.w_anc, Op (Meas (Sys_ast.BZ, QG (w.w_group, fold (Add (w.w_off, Var v))),
                                             BQ (Rec, fold (Add (b.Qec_ast.lo, Var v)), Lit 1)))) ] in
  let decode = Op (Decode (Lit 1, [ BQ (Rec, b.Qec_ast.lo, Lit w.w_anc) ], None)) in
  (* Graph recovery restores the parent code and the complete target-centralizer state.
     It replaces, rather than follows, the declared logical `by` corrections.  Each edge's
     physical Pauli is conditioned on its own decoded Z readout; no guessed decoder value. *)
  match w.w_graph with
  | Some g ->
      let x = w.w_slots.(0) in
      let rounds, syndrome = Option.get w.w_syn in
      let outcomes = match graph_outcome with
        | Some p -> p
        | None -> refuse "%s: graph window `%s` has no adjacent joint-decode bundle" e.unit_name wname in
      (* The adjacent source decode/decode/split bundle observes no outcome between its
         statements.  One joint decoder consumes the history and edge readouts, then the
         logical parity and its decode become visible before physical recovery. *)
      let joint_decode = Op (Decode (rounds,
          [ BQ (Syn, syndrome.Qec_ast.lo, width_of syndrome); BQ (Rec, b.Qec_ast.lo, Lit w.w_anc) ], None)) in
      let recovery = Array.to_list (Array.mapi (fun edge (row : Code.oper) ->
          let sites = List.map (fun (q, p) -> (block_qubit e x.ws_factor q, paxis_of p)) row.Code.sites in
          if sites = [] then Skip else Op (Frame ([ bit (x.ws_aoff + edge) ], sites)))
          g.Qec_surgery_certificate.gd_recovery) in
      seq_all (reads @ [ joint_decode; outcomes ] @ recovery)
  | None ->
  (* one frame row: the parity of its readout bits, then its logical rows' frame on that record *)
  let frame_row (factors : Qec_ast.lfactor list) (bits : int list) =
    let bits = odd_bits bits in
    if bits = [] || factors = [] then Skip else
    let r = fresh e "sby" in
    seq_all [ IDef (r, Lit 1, Rec)
            ; parity_of_bits e ~at bits (BI (r, Lit 0, Lit 1))
            ; window_frame_calls e (BI (r, Lit 0, Lit 1)) factors ] in
  let logical (x : window_slot) (l, i) = { x.ws_factor with Qec_ast.logical = Lit i; lkind = l } in
  let by_rows (x : window_slot) =
    List.filter_map (function Qec_ast.PrBy (ops, ks) -> Some (ops, ks) | _ -> None) x.ws_part.Qec_ast.prows in
  (* b - a when it is a literal: equal linear terms (Sysc_lin.exact), the constants' difference *)
  let step a b =
    let ta, ca = Sysc_lin.exact (fold a) and tb, cb = Sysc_lin.exact (fold b) in
    if List.sort compare ta = List.sort compare tb then Some (cb - ca) else None in
  (* A run of consecutive slots of one part, its block and part ancilla advancing by one literal step each: the
     part's frame rows as one loop over the run, the records in one band of the run's length (a window of 1,456
     port slots with 127 rows each wrote 185k frame rows, each resolving its port block). *)
  let run_frames (x0 : window_slot) (len : int) (dp : int) (da : int) =
    List.concat_map (fun (ops, ks) ->
        let bits = odd_bits (List.map (fun k -> x0.ws_aoff + k) ks) in
        if bits = [] || ops = [] then [] else begin
          let r = fresh e "sby" and v = fresh e "rv_slot" in
          let outer = e.loops in
          e.loops <- (v, Lit 0, Lit len) :: outer;
          let body = Fun.protect ~finally:(fun () -> e.loops <- outer) (fun () ->
              let at' k len = at (fold (Add (k, Mul (Lit da, Var v)))) len in
              let factors = List.map (fun (l, i) ->
                  { x0.ws_factor with Qec_ast.patch = fold (Add (x0.ws_factor.Qec_ast.patch, Mul (Lit dp, Var v)))
                                    ; logical = Lit i; lkind = l }) ops in
              seq_all [ parity_of_bits e ~at:at' bits (BI (r, Var v, Lit 1)); window_frame_calls e (BI (r, Var v, Lit 1)) factors ]) in
          [ IDef (r, Lit len, Rec); For (v, Lit 0, Lit len, body) ]
        end) (by_rows x0) in
  let slots = Array.to_list w.w_slots in
  let rec runs acc = function
    | [] -> List.rev acc
    | (x0 : window_slot) :: rest ->
        let same (x : window_slot) = x.ws_part.Qec_ast.pname = x0.ws_part.Qec_ast.pname
                                     && x.ws_factor.Qec_ast.lfam = x0.ws_factor.Qec_ast.lfam in
        let rec extend len (prev : window_slot) d = function
          | (x : window_slot) :: more when same x ->
              (match step prev.ws_factor.Qec_ast.patch x.ws_factor.Qec_ast.patch, x.ws_aoff - prev.ws_aoff with
               | Some dp, da when (match d with Some d -> d = (dp, da) | None -> true) -> extend (len + 1) x (Some (dp, da)) more
               | _ -> (len, d))
          | _ -> (len, d) in
        let len, d = extend 1 x0 None rest in
        let frames = match d with
          | Some (dp, da) when len >= 3 -> run_frames x0 len dp da
          | _ -> List.concat_map (fun x -> List.map (fun (ops, ks) ->
              frame_row (List.map (logical x) ops) (List.map (fun k -> x.ws_aoff + k) ks)) (by_rows x))
              (List.filteri (fun i _ -> i < len) (x0 :: rest)) in
        runs (List.rev_append frames acc) (List.filteri (fun i _ -> i >= len - 1) rest) in
  let slot_frames = Sysc_ir.timed_hook ("window split slots " ^ wname) (fun () -> runs [] slots) in
  let slot sl = if sl < 0 || sl >= Array.length w.w_slots then refuse "%s: window `%s`: a frame row names slot %d" e.unit_name wname sl
    else w.w_slots.(sl) in
  let system_frames = Sysc_ir.timed_hook ("window split system " ^ wname) (fun () -> List.filter_map (function
      | Qec_ast.SrBy (ops, ks) ->
          Some (frame_row (List.map (fun (sl, l, i) -> logical (slot sl) (l, i)) ops)
                  (List.map (function Qec_ast.SbAnc (sl, k) -> (slot sl).ws_aoff + k | Qec_ast.SbBridge bb -> w.w_parts + bb) ks))
      | _ -> None) w.w_sys.Qec_ast.srows) in
  seq_all (reads @ [ decode ] @ slot_frames @ system_frames)

let expand_stmt (e : env) (s : Qec_ast.stmt) : prog =
  match s with
  | Qec_ast.Alloc (Qec_ast.APhys, b) ->
      let w = width_of b and g = fresh e "a" in
      e.anc <- (key "ancilla" b.lo, (g, Lit 0, w)) :: e.anc;
      Def (g, w, GPhys)
  | Qec_ast.Alloc (Qec_ast.ALogical, b) ->
      let w = width_of b and g = fresh e "p" and n = n_of e in
      (match fold w with
       | Lit k -> for j = 0 to k - 1 do
           e.port <- (key "LogicalAncilla" (fold (Add (b.lo, Lit j))), (g, Lit (j * n))) :: e.port done;
           e.port_bands <- (fold b.lo, k, g) :: e.port_bands
       | _ -> e.port <- (key "LogicalAncilla" b.lo, (g, Lit 0)) :: e.port; e.port_bands <- (fold b.lo, -1, g) :: e.port_bands);
      port_groups := (e.unit_name, g) :: !port_groups;
      Def (g, fold (Mul (w, Lit n)), GPhys)
  | Qec_ast.PrepPlus b ->
      let g, off = anc_group e b in
      let v = fresh e "rv_plus" in
      For (v, Lit 0, width_of b, Op (G1 ("H", QG (g, fold (Add (off, Var v))))))
  | Qec_ast.MergeOp (tgt, Some m) -> expand_merge e tgt m
  | Qec_ast.MergeOp (_, None) -> refuse "merge requires an explicit canonical-product descriptor"
  | Qec_ast.Extract (rounds, site) -> expand_extract e rounds site
  | Qec_ast.Split site -> expand_split e site
  | Qec_ast.Decode (_, None) -> refuse "decode requires an explicit record band"
  | Qec_ast.Decode (rounds, Some (Qec_ast.CSyn, b)) when window_of_syndrome e b <> None ->
      let n, w = Option.get (window_of_syndrome e b) in
      Sysc_ir.timed_hook ("window decode " ^ n) (fun () -> census ("decode " ^ n) (decode_window e rounds n w))
  | Qec_ast.Decode (rounds, Some (reg, b)) ->
      let k = match reg with Qec_ast.CSyn -> Syn | Qec_ast.CRec -> Rec in
      (* `cell-decode`: the jobs of the band's extraction, slot by slot and cell by cell *)
      let by_cells = if not (!cell_decode && !parallel_decode) || k <> Syn then None else
        match Hashtbl.find_opt decode_plans (e.unit_name, pp (fold b.Qec_ast.lo)), fold rounds with
        | Some (required, slots), Lit r
          when r >= 1 && r <= 256 && lit_eq (width_of b) required
               && List.for_all (fun s -> fold s.ds_first = Lit 1) slots
               && List.exists (fun s -> match s.ds_cell with Some c -> c < s.ds_per | None -> false) slots ->
            Some (seq_all (List.filter_map (fun s ->
              let base = fold (Add (b.Qec_ast.lo, s.ds_slice)) in
              match s.ds_cell with
              | _ when s.ds_per = 0 -> None
              | Some c when c < s.ds_per ->
                  let v = fresh e "rv_cell" in
                  Some (For (v, Lit 0, Lit (s.ds_per / c),
                    Op (Decode (rounds, List.init r (fun rr ->
                      BQ (Syn, fold (Add (Add (base, Lit (rr * s.ds_per)), Mul (Var v, Lit c))), Lit c)),
                      Some s.ds_round))))
              | _ -> Some (Op (Decode (rounds, [ BQ (Syn, base, Lit (r * s.ds_per)) ], Some s.ds_round)))) slots))
        | _ -> None in
      (match by_cells with Some jobs -> jobs | None ->
      match fold (width_of b) with
       | Lit 0 -> Skip
       | w ->
           (* a block's checks per round: the file's code, or in a multi-family file the common
              count of the band's extraction (none: the band is not cut) *)
           let per = match e.families with
             | None -> Some (per_round e)
             | Some _ -> Hashtbl.find_opt uniform_syndrome (e.unit_name, pp (fold b.lo)) in
           let slot = match per with Some p -> fold (Mul (rounds, Lit p)) | None -> Lit 0 in
           (* k whole slots: the width's linear form, every coefficient a multiple of the slot *)
           let blocks = match slot with
             | Lit s when s > 0 ->
                 let rec lin = function
                   | Lit n -> if n mod s = 0 then Some (Lit (n / s)) else None
                   | Add (a, b) -> (match lin a, lin b with Some x, Some y -> Some (fold (Add (x, y))) | _ -> None)
                   | Mul (Lit c, x) | Mul (x, Lit c) when c mod s = 0 -> Some (fold (Mul (Lit (c / s), x)))
                   | Mul (Lit c, x) | Mul (x, Lit c) ->
                       (match lin x with Some y when c > 0 -> Some (fold (Mul (Lit c, y))) | _ -> None)
                   | _ -> None in
                 lin (fold w)
             | _ -> None in
           match blocks with
           | Some blocks when !parallel_decode && k = Syn && blocks <> Lit 1 -> begin
             let v = fresh e "rv_dec" in
             if !independent_decodes then (Hashtbl.replace independent_binders v (); Hashtbl.replace decode_binders v ());
             For (v, Lit 0, blocks,
               Op (Decode (rounds, [ BQ (k, fold (Add (b.lo, Mul (Var v, slot))), slot) ], None)))
           end
           | _ -> Op (Decode (rounds, [ BQ (k, b.lo, w) ], None)))
  | Qec_ast.Magic (k, count, dst) -> expand_magic e k count dst
  | Qec_ast.PrepState (st, dst) -> expand_prepare e st dst
  | Qec_ast.Frame tgt -> frame_ops e [] tgt
  | Qec_ast.CondFrame (sels, tgt) -> frame_ops e (sel_bands e sels) tgt
  | Qec_ast.MeasLogical (f, b) -> expand_measure e f b
  | Qec_ast.Transversal { tgate; tblocks } -> expand_transversal e tgate tblocks
  | Qec_ast.ParityRec (v, n, mask, sels, dst) ->
      let fv = fresh e "rv_parity" in
      let bands = List.map (band_rename e v fv) (sel_bands e sels) in
      let mask = rename_binder e v mask fv in
      let width b = match Gexpr.extremes ~v:fv ~lo:(Lit 0) ~hi:n (band_len b) with
        | Some (_, w) -> w | None -> band_len b in
      (* a literal count: the bits read, trip by trip (a bound over the binder can exceed the
         read hull, which the VM refuses) *)
      let exact = match fold n with
        | Lit k when k <= 4096 ->
            let per t = List.map (fun b -> fold (subst_idx [ (fv, Lit t) ] (band_len b))) bands in
            let all = List.concat (List.init k per) in
            if List.for_all (function Lit _ -> true | _ -> false) all
            then Some (Lit (List.fold_left (fun a x -> match x with Lit y -> a + y | _ -> a) 0 all)) else None
        | _ -> None in
      let bits = match exact with
        | Some b -> b
        | None -> List.fold_left (fun a b -> fold (Add (a, Mul (n, width b)))) (Lit 0) bands in
      Op (Parity (fv, n, mask, bands, BQ (Rec, dst.lo, Lit 1), bits))
  | Qec_ast.StoreSrc (r, i, sel) ->
      let band = sel_band e sel in
      (match band with BS _ -> refuse "a source record store reads a measured band" | _ -> ());
      Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ band ], BS (r, i), band_len band))
  | Qec_ast.PpmRot { rneg; raxis; rexp; rmagic; rrounds; _ } ->
      expand_rotation e ~neg:rneg ~axis:raxis ~exp:rexp ~magic:rmagic ~rounds:rrounds
  | Qec_ast.Surgery { sys; wname; products; blocks; pfam; bfam; sanc; sout; _ } ->
      (* families expanded to the literal lists (Qec_ast.surgery_products / surgery_blocks) *)
      Sysc_ir.timed_hook ("window open " ^ wname) (fun () -> census ("open " ^ wname) @@
          open_window e ~sys ~wname ~products:(Qec_ast.surgery_products ~products ~pfam)
            ~blocks:(Qec_ast.surgery_blocks ~blocks ~bfam) ~sanc ~sout)
  | Qec_ast.ExtractSurgery (w, rounds, u, s) ->
      Sysc_ir.timed_hook ("window extract " ^ w) (fun () -> census ("extract " ^ w) (extract_window e w rounds u s))
  | Qec_ast.SplitSurgery (_, _, w, b) -> Sysc_ir.timed_hook ("window split " ^ w) (fun () -> census ("split " ^ w) (split_window e w b))
  | Qec_ast.MergeBatch (ts, Some m) -> seq_all (expand_batch e ts m)
  | Qec_ast.MergeBatch (_, None) -> refuse "a mergebatch requires an explicit descriptor"
  | Qec_ast.CondMerge _ -> refuse "legacy condmerge has no explicit resource descriptor"
  | Qec_ast.Request _ -> refuse "legacy region request has no physical operand binding"
  | Qec_ast.Release -> refuse "legacy release has no named ownership boundary"

type snapshot =
  { s_anc : (string * (string * idx * idx)) list
  ; s_port : (string * (string * idx)) list
  ; s_port_bands : (idx * int * string) list
  ; s_seam : seam option }

let snapshot e = { s_anc = e.anc; s_port = e.port; s_port_bands = e.port_bands; s_seam = e.seam }

(* A loop trip or a guard body may not export its groups; a seam changed inside
   it is unknown afterwards. *)
let restore e s =
  e.anc <- s.s_anc; e.port <- s.s_port; e.port_bands <- s.s_port_bands;
  if e.seam != s.s_seam then e.seam <- None

(* `magic_in |K> -> LogicalAncilla[lo, hi)` (prefetch-magic, owner decision 2026-10-07; syntax and
   admission, `Qec_magic_in`): the callee's clause blocks hold a state its caller
   delivered.  In the .qec they are the callee's own frame blocks; here every `alloc
   LogicalAncilla` is a fresh group of its own unit, so the clause blocks are the CALLER's group:
   - the callee gets one address formal per clause, `rv_magicin<i>`, appended to its formals; its
     clause blocks are the absolute ancilla qubits QP(rv_magicin<i> + j*n + q) (the pseudo-group
     `@rv_magicin<i>` while the body expands, rewritten at the end of the unit);
   - a call appends, per clause, the address of the caller's group holding
     LogicalAncilla[base + lo] (base = the call's `rv_logicalancillabase` argument), every block of
     the band checked to lie contiguously in that group.  The address names the group's base
     variable, so P4 keeps the caller's group live across the call and releases it after
     (`Sysc_syscall.groups_used` reads call arguments). *)
let magic_inputs : (string, (Qec_ast.magic_kind * Qec_ast.band) list) Hashtbl.t = Hashtbl.create 8
let magic_in_formal (i : int) = "rv_magicin" ^ string_of_int i
let magic_in_group (i : int) = "@" ^ magic_in_formal i
let is_magic_in_group (g : string) = String.length g > 1 && g.[0] = '@'

(* QG("@rv_magicin<i>", o) -> QP(rv_magicin<i> + o), everywhere in a unit body *)
let rec rewrite_magic_in (p : prog) : prog =
  let q = function
    | QG (g, o) when is_magic_in_group g -> QP (fold (Add (Var (String.sub g 1 (String.length g - 1)), o)))
    | x -> x in
  let op = function
    | G1 (g, x) -> G1 (g, q x)
    | G2 (g, x, y) -> G2 (g, q x, q y)
    | Meas (bs, x, r) -> Meas (bs, q x, r)
    | Frame (bs, sites) -> Frame (bs, List.map (fun (x, a) -> (q x, a)) sites)
    | Magic (k, out, work) -> Magic (k, List.map q out, List.map q work)
    | Rotate (neg, ex, mg, r, bits, sites) -> Rotate (neg, ex, mg, r, bits, List.map (fun (x, a) -> (q x, a)) sites)
    | Route qs -> Route (List.map q qs)
    | Premise (n, qs, bs) -> Premise (n, List.map q qs, bs)
    | o -> o in
  match p with
  | Op o -> Op (op o)
  | Seq _ -> seq_all (List.map rewrite_magic_in (items p))
  | For (v, lo, hi, b) -> For (v, lo, hi, rewrite_magic_in b)
  | Guard (bs, b) -> Guard (bs, rewrite_magic_in b)
  | GuardNot (bs, b) -> GuardNot (bs, rewrite_magic_in b)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, b) -> (j, rewrite_magic_in b)) arms)
  | Skip | Call _ | Def _ | IDef _ -> p

(* the callee's clause blocks: ports of the pseudo-groups *)
let enter_magic_inputs (e : env) (name : string) : unit =
  match Hashtbl.find_opt magic_inputs name with
  | None -> ()
  | Some clauses ->
      let n = n_of e in
      List.iteri (fun i ((_ : Qec_ast.magic_kind), (b : Qec_ast.band)) ->
        match fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) with
        | Lit w -> for j = 0 to w - 1 do
            e.port <- (key "LogicalAncilla" (fold (Add (b.Qec_ast.lo, Lit j))), (magic_in_group i, Lit (j * n))) :: e.port
          done
        | w -> refuse "%s: a `magic_in` band of symbolic width %s" name (pp w)) clauses

(* the address arguments of a call of a gadget with clauses *)
let magic_in_args (e : env) (name : string) (bindings : (string * idx) list) : idx list =
  match Hashtbl.find_opt magic_inputs name with
  | None -> []
  | Some clauses ->
      let base = match List.assoc_opt Qec_ast.lanc_base_formal bindings with
        | Some b -> b
        | None -> refuse "call `%s`: no `%s` argument for its `magic_in`" name Qec_ast.lanc_base_formal in
      let n = n_of e in
      List.mapi (fun i ((_ : Qec_ast.magic_kind), (b : Qec_ast.band)) ->
        let w = match fold (Sub (b.Qec_ast.hi, b.Qec_ast.lo)) with
          | Lit w -> w
          | w -> refuse "call `%s`: a `magic_in` band of symbolic width %s" name (pp w) in
        let first = fold (Add (base, b.Qec_ast.lo)) in
        let g, off = port_of e first in
        for j = 1 to w - 1 do
          let g', off' = port_of e (fold (Add (first, Lit j))) in
          if g' <> g || not (Sysc_lin.equal off' (fold (Add (off, Lit (j * n))))) then
            refuse "call `%s`: `magic_in` clause %d: LogicalAncilla[%s] does not continue LogicalAncilla[%s] in one group"
              name i (pp (fold (Add (first, Lit j)))) (pp first)
        done;
        if is_magic_in_group g then fold (Add (Var (String.sub g 1 (String.length g - 1)), off))
        else fold (Add (Var (base_var g), off))) clauses

let expand_call (e : env) (name : string) (args : idx list) : prog =
  let formals = match List.assoc_opt name e.qec_gadgets with
    | Some f -> f | None -> refuse "call to undeclared gadget `%s`" name in
  let bindings = match Qec_call_arguments.project_identity formals args with
    | Ok b -> b | Error m -> refuse "call `%s`: %s" name m in
  Call (name, List.map (fun (f, a) ->
    if f = Qec_ast.syn_base_formal then fold (Add (qframe e Syn, a))
    else if f = Qec_ast.rec_base_formal then fold (Add (qframe e Rec, a))
    else a) bindings @ magic_in_args e name bindings)

(* Native surgery readouts serialize finite dispatch using existing zero/one-trip
   loops. Recover that dispatch only for a complete, ordered residue partition
   whose arms close their windows and do not read their dummy loop binders.
   Cases already gives P5 one shared maximum-width workspace and C5 structural
   exclusivity; neither the physical protocol nor the allocation checker changes. *)
let surgery_residue_dispatch (e : env) items =
  let open Qec_ast in
  let arm v body =
    let statements=Qec_magic_in.flatten body in
    let unused=List.for_all (function
      | Stmt s -> not (List.exists (Gexpr.mentions v) (Qec_scalar_scope.statement s))
      | _ -> false) statements in
    if not unused then None else
    match statements with
    | Stmt(Alloc(APhys,anc)) :: Stmt(Surgery s) :: Stmt(Alloc(APhys,checks)) ::
      Stmt(ExtractSurgery(name,rounds,using,syn)) ::
      Stmt(Decode(rs,Some(CSyn,syndrome))) :: Stmt(Decode(rc,Some(CRec,out))) ::
      Stmt(SplitSurgery(products,pfam,split,_)) :: tail
      when s.pfam=None && s.bfam=None && s.sanc=anc && using=checks &&
        name=s.wname && split=name && products=s.products && pfam=None &&
        syndrome=syn && out=s.sout && fold rs=fold rounds && fold rc=fold rounds ->
        let returned=match tail with
          | [] | [Stmt(StoreSrc _)] -> true
          | [Stmt(StoreSrc(r,i,_));Stmt(CondFrame([SelSrc(r',i')],_))] -> r=r' && i=i'
          | _ -> false in
        (match s.products,s.blocks with
         | [[f]],[(family,patch)] when returned && f.lsel=None &&
              family=f.lfam && patch=f.patch -> Some(f,s.wname)
         | _ -> None)
    | _ -> None in
  match items with
  | ForRange(_,Lit 0,hi,_) :: _ ->
      (match fold hi with
       | Sub(Lit 1,(Mod(_,Lit k) as selector)) when k>1 ->
           let rec collect j first names acc rest =
             if j=k then Some(selector,List.rev acc,rest) else
             match rest with
             | ForRange(v,Lit 0,hi,body)::rest
               when not(Gexpr.mentions v selector) &&
                 fold hi=fold(idx_equal selector (Lit j)) ->
                 (match arm v body with
                  | Some(f,name) when not(List.mem name names) &&
                      fold f.logical=Lit j && (factor_code e f).Code.k=k &&
                      (match first with None -> true | Some first ->
                        f.lfam=first.lfam && f.patch=first.patch && f.lkind=first.lkind) ->
                      collect (j+1) (Some f) (name::names) ((j,body)::acc) rest
                  | _ -> None)
             | _ -> None in
           collect 0 None [] [] items
       | _ -> None)
  | _ -> None

(* `merge-prep`: whether the next surgery after these statements merges the block at [b]; only the
   helpers of that merge may lie between. *)
let rec merged_next (b : Qec_ast.band) : Qec_ast.prog list -> bool = function
  | Qec_ast.Stmt (Qec_ast.Alloc _ | Qec_ast.PrepPlus _) :: rest -> merged_next b rest
  | Qec_ast.Stmt (Qec_ast.MergeOp (tgt, Some _)) :: _ ->
      List.exists (fun (f : Qec_ast.lfactor) -> is_port f && lit_eq f.Qec_ast.patch b.Qec_ast.lo) tgt
  | Qec_ast.Stmt (Qec_ast.MergeBatch (ts, Some _)) :: _ ->
      List.exists (fun (f : Qec_ast.lfactor) -> is_port f && lit_eq f.Qec_ast.patch b.Qec_ast.lo) (List.concat ts)
  | _ -> false

(* The premise layer (docs/design/PREMISE_LAYER.md), `premise=NAME`: the constructions the paper relies on and
   does not demonstrate, each lowered to one operation priced by the machine file's `spec premise.NAME`.  The
   kinds a premise may name, and what each replaces:
   - `bridged_measure`: a merge of factors on two or more blocks with its extraction, decodes and split
     (Pinnacle F19, any-support measurement across bridged blocks in one cycle);
   - `in_block_measure`: a surgery on one block with its extraction, decodes and split (Pinnacle F18, the in-block
     gadget system measuring any logical Pauli of the block in a cycle);
   - `one_round_prep`: a |0> or |+> preparation of a fresh block, or of an existing one (a reset), whose
     re-encoding becomes one SE round (Zhou2025 F18, resting on correlated decoding).
   The outcome decode of a measurement stays ours; the premise writes the records the construction wrote. *)
let premise_kinds = [ "bridged_measure"; "in_block_measure"; "one_round_prep"; "pipelined_round"; "expected_fixup" ]
(* `pipelined_round`'s round: one SE round, over the whole block (no member range, no phase) *)
let one_plain_round (rounds : idx) (st : Qec_ast.extract_site) =
  lit_eq rounds (Lit 1) && st.Qec_ast.erange = None && st.Qec_ast.ephase = None
let premises : string list ref = ref []
let premise_on (k : string) = List.mem k !premises
(* `premise=NAME@CODE`: the kind lowers only a construction whose blocks are all of code CODE *)
let premise_codes : (string * string) list ref = ref []
let premise_code_ok (k : string) (codes : Code.block list) =
  match List.assoc_opt k !premise_codes with
  | None -> true
  | Some c -> List.for_all (fun (b : Code.block) -> b.Code.name = c) codes
let premise_counts : (string, int) Hashtbl.t = Hashtbl.create 4
(* What a premise replaced, by unit, for L2's demand census (Sysc_listing): `merge:NAME` (its extraction),
   `syndrome:LO` (the syndrome decode it swallowed), `prep:LO` (a fresh block's preparation), `prep:FAMILY:PATCH`
   (an existing block's) *)
let premised : (string * string, unit) Hashtbl.t = Hashtbl.create 16
let premise_noted (k : string) = Hashtbl.replace premise_counts k (1 + Option.value ~default:0 (Hashtbl.find_opt premise_counts k))
(* The qubits of the blocks the factors name, each block whole, in order: the caller passes one factor a block. *)
let premise_blocks (e : env) (fs : Qec_ast.lfactor list) : qubit list =
  List.concat_map (fun (f : Qec_ast.lfactor) -> List.init (factor_code e f).Code.n (fun i -> block_qubit e f i)) fs
(* The blocks a merge's factors name, decided as the merge's own lowering decides them (Qec_ast.distinct_block_slots:
   a factor's block counts on its first occurrence, `first` 1 or 0 or an index expression of the call's values):
   the factors surely first, and at most one whose block may or may not be an earlier factor's, with the 0/1
   expression that says which.  None: two or more such factors, which this lowering leaves to ours. *)
let premise_slots (tgt : Qec_ast.ltarget) : (Qec_ast.lfactor list * (Qec_ast.lfactor * idx) option) option =
  let slots, _ = Qec_ast.distinct_block_slots tgt in
  let sure = List.filter_map (fun (f, first, _) -> if fold first = Lit 1 then Some f else None) slots in
  match List.filter (fun (_, first, _) -> match fold first with Lit (0 | 1) -> false | _ -> true) slots with
  | [] -> Some (sure, None)
  | [ (f, first, _) ] -> Some (sure, Some (f, fold first))
  | _ -> None
let qband (b : Qec_ast.band) : band = BQ (Rec, fold b.Qec_ast.lo, width_of b)

(* `expected_fixup` (Jacinto2026's fix-ups after a CCZ injection): a guard whose body corrects by surgery (it
   merges), its merge's name keying it for L2 *)
let rec first_merge_name : Qec_ast.prog -> string option = function
  | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some m)) -> Some m.Qec_ast.mname
  | Qec_ast.Seq (a, b) -> (match first_merge_name a with Some n -> Some n | None -> first_merge_name b)
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> first_merge_name b
  | _ -> None
let rec merge_factors : Qec_ast.prog -> Qec_ast.lfactor list = function
  | Qec_ast.Stmt (Qec_ast.MergeOp (tgt, Some _)) -> tgt
  | Qec_ast.Seq (a, b) -> merge_factors a @ merge_factors b
  | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> merge_factors b
  | _ -> []
let fixup_guard : Qec_ast.prog -> bool = function
  | Qec_ast.Guard (sels, b) ->
      sels <> [] && List.for_all (function Qec_ast.SelNot _ -> false | _ -> true) sels && first_merge_name b <> None
  | _ -> false
(* the run of such guards at the head of [items], and what follows it *)
let rec fixup_run (items : Qec_ast.prog list) : Qec_ast.prog list * Qec_ast.prog list =
  match items with
  | g :: rest when fixup_guard g -> let run, after = fixup_run rest in (g :: run, after)
  | rest -> ([], rest)

(* `premise=NAME:GADGET`, the `call` kind: each call of GADGET, or of a copy of it (a unit named GADGET or
   GADGET__…), becomes one `premise name=NAME` priced by `spec premise.NAME` (an operation the paper prices as a
   whole: Gidney2025's addition, lookup and phaseup times).  The operation holds every data qubit the callee's
   body touches, its callees' included, so nothing can use them while it runs; it writes, at its end, every
   record band of the c register the callee writes (a superset of those read outside it).  The callee's own
   ancillas, factory states and syndrome decodes are what it replaces: its workspace is the declared one.  Each
   address is taken over the callee's loops as a hull, which needs it affine in the loop indices, with literal
   loop bounds once the call's values are in: otherwise the call is refused, naming the address. *)
let premise_calls : (string * string) list ref = ref []
let premise_call_for (callee : string) : string option =
  List.find_map (fun (name, g) ->
      let n = String.length g in
      if callee = g || (String.length callee > n + 2 && String.sub callee 0 (n + 2) = g ^ "__") then Some name else None)
    !premise_calls

(* the expression split into its part without a literal term (and that part's signature, which keys it) and that
   term *)
let split_const (e : idx) : idx * string * int =
  let s, c = Sysc_lin.split (Sysc_lin.simplify e) in
  (Sysc_lin.simplify (Sub (e, Lit c)), s, c)

(* whether [e] grows ([up]) or shrinks (not [up]) with each of [vars] (an address, a loop bound): sums,
   products by a factor free of them, a truncated difference (the subtrahend the other way), a floor quotient
   by a divisor free of them; terms free of them either way *)
let rec monotone_in ?(up = true) (vars : string list) (e : idx) : bool =
  let free x = not (List.exists (fun v -> Gexpr.mentions v x) vars) in
  free e || match e with
  | Var _ -> up
  | Add (a, b) -> monotone_in ~up vars a && monotone_in ~up vars b
  | Mul (a, b) -> (free a && monotone_in ~up vars b) || (free b && monotone_in ~up vars a)
  | Sub (a, b) -> monotone_in ~up vars a && monotone_in ~up:(not up) vars b
  | Div (a, b) -> free b && monotone_in ~up vars a
  | Pow (Lit b, x) when b >= 1 -> monotone_in ~up vars x
  | _ -> false

(* [high] - [low] as a number, when the two differ by a constant once every truncated difference is taken as a
   true one: monus is 1-Lipschitz, so that span bounds the true one, and the hull starting at the true [low] covers
   every value (multi-family data addresses `(rv_database + k - 1280)*625`) *)
let span (high : idx) (low : idx) : int option =
  let module M = Map.Make (String) in
  let rec lin (e : idx) : int M.t * int = match fold e with
    | Lit c -> (M.empty, c)
    | Var v -> (M.singleton v 1, 0)
    | Add (a, b) -> let (x, c) = lin a and (y, d) = lin b in (M.union (fun _ p q -> Some (p + q)) x y, c + d)
    | Sub (a, b) -> let (x, c) = lin a and (y, d) = lin b in (M.union (fun _ p q -> Some (p + q)) x (M.map (fun k -> - k) y), c - d)
    | Mul (Lit k, x) | Mul (x, Lit k) -> let (y, c) = lin x in (M.map (fun j -> k * j) y, k * c)
    | x -> (M.singleton ("(" ^ pp x ^ ")") 1, 0) in
  let (x, c) = lin high and (y, d) = lin low in
  let clean m = M.filter (fun _ k -> k <> 0) m in
  match Sysc_lin.simplify (Sub (high, low)) with
  | Lit w -> Some w
  | _ -> if M.equal ( = ) (clean x) (clean y) && c >= d then Some (c - d) else None

(* [e] with every read of a listing table (`Sys_ast.listing_tables`, `rvCatLayers`) at a literal index as its value *)
let rec tables_in (e : idx) : idx =
  let r = tables_in in
  match e with
  | Lit _ | Var _ -> e
  | Add (a, b) -> Add (r a, r b) | Sub (a, b) -> Sub (r a, r b) | Mul (a, b) -> Mul (r a, r b)
  | Pow (a, b) -> Pow (r a, r b) | Div (a, b) -> Div (r a, r b) | Mod (a, b) -> Mod (r a, r b)
  | Arr (n, i) ->
      let i = fold (r i) in
      (match i, Hashtbl.find_opt Sys_ast.listing_tables n with
       | Lit k, Some tbl when k >= 0 && k < Array.length tbl -> Lit tbl.(k)
       | _ -> Arr (n, i))
  | TableMax (n, b) -> TableMax (n, r b)
  | IfLt (a, b, c, d) -> IfLt (r a, r b, r c, r d)
  | RecBand _ | Sum _ -> e

(* a literal bound of [e] from its shape alone (a truncated difference is at most its minuend, a remainder below
   its divisor), whatever its variables: a presence loop's `1 - (…)` or `x % 2` *)
let rec upper_literal (e : idx) : int option =
  match fold e with
  | Lit c -> Some c
  | Sub (a, _) -> upper_literal a
  | Mod (_, Lit m) when m > 0 -> Some (m - 1)
  | Add (a, b) -> (match upper_literal a, upper_literal b with Some x, Some y -> Some (x + y) | _ -> None)
  | Mul (a, b) -> (match upper_literal a, upper_literal b with Some x, Some y -> Some (x * y) | _ -> None)
  | Div (a, Lit d) when d > 0 -> Option.map (fun x -> x / d) (upper_literal a)
  | Arr (n, _) | TableMax (n, _) ->
      (* a listing table's largest entry *)
      Option.map (Array.fold_left max 0) (Hashtbl.find_opt Sys_ast.listing_tables n)
  | _ -> None

let lower_premise_calls ~(code : Code.block) ~(units : unit_ list) : unit_ list =
  if !premise_calls = [] then units else begin
    let by_name = Hashtbl.create 64 in
    List.iter (fun (u : unit_) -> Hashtbl.replace by_name u.uname u) units;
    let lowered = ref [] and fresh = ref 0 in
    (* the hulls of one call: (space, the address without its literal term) -> the least and the largest literal *)
    let note (tbl : (string * string, idx * int * int) Hashtbl.t) space (lo : idx) (width : int) =
      let sym, s, c = split_const lo in
      let key = (space, s) in
      match Hashtbl.find_opt tbl key with
      | Some (s, a, b) -> Hashtbl.replace tbl key (s, min a c, max b (c + width))
      | None -> Hashtbl.replace tbl key (sym, c, c + width) in
    (* the sites and record bands of a call of [u] with [args] (in the caller's names), inside the loops [outer]
       (binder, least start, largest end); the body is walked once, its expressions substituted as they are read *)
    let rec collect ~(depth : int) ~(what : string) ~(outer : (string * idx * idx) list) ~(seen : (string, unit) Hashtbl.t) (u : unit_) (args : idx list)
        (frame : idx) (qs : (string * string, idx * int * int) Hashtbl.t) (bs : (string * string, idx * int * int) Hashtbl.t) : unit =
      if depth > 64 then refuse "premise call `%s`: calls nested deeper than 64" what;
      if List.length args <> List.length u.uformals then refuse "premise call `%s`: `%s` takes %d values, %d given" what u.uname (List.length u.uformals) (List.length args);
      let hull loops (x : idx) : idx * int =
        let x = fold x in
        (* each loop index at the end of its range where the address is least, and where it is most *)
        let ends = List.filter_map (fun (v, lo, hi) ->
            if not (Gexpr.mentions v x) then None else
            let last = fold (Sub (hi, Lit 1)) in
            if monotone_in [ v ] x then Some (v, lo, last)
            else if monotone_in ~up:false [ v ] x then Some (v, last, lo)
            else refuse "premise call `%s`: the address %s in `%s` neither grows nor shrinks with %s" what (pp x) u.uname v) loops in
        let low = fold (subst_env (List.map (fun (v, a, _) -> (v, a)) ends) x)
        and high = fold (subst_env (List.map (fun (v, _, b) -> (v, b)) ends) x) in
        (match span high low with
         | Some w -> (Sysc_lin.simplify low, w)
         | None -> refuse "premise call `%s`: the address %s in `%s` spans %s, not a number" what (pp x) u.uname
                     (pp (Sysc_lin.simplify (Sub (high, low))))) in
      let rec go env loops (p : prog) = let sub x = fold (tables_in (subst_env env x)) in match p with
        | Skip | Def _ | IDef _ -> ()
        | Seq _ -> List.iter (go env loops) (items p)
        | For (v, lo, hi, b) ->
            (* a binder of its own, apart from the loops of the callers around it; its bounds over the loops
               around it, the least start and the largest end, so every trip it may make is covered *)
            incr fresh;
            let v' = Printf.sprintf "%s#%d" v !fresh in
            let lo = sub lo and hi = sub hi in
            let lo', hi' = match fold lo, upper_literal hi with
              (* a loop of at most a few trips by its bound's shape (a presence loop): all of them *)
              | Lit l, Some h when not (List.for_all (fun (x, _, _) -> monotone_in [ x ] hi) loops) -> (Lit l, Lit (max l h))
              | _ ->
                  let least_most (e : idx) (most : bool) =
                    fold (subst_env (List.filter_map (fun (x, l, h) ->
                        if not (Gexpr.mentions x e) then None else
                        let last = fold (Sub (h, Lit 1)) in
                        if monotone_in [ x ] e then Some (x, if most then last else l)
                        else if monotone_in ~up:false [ x ] e then Some (x, if most then l else last)
                        else refuse "premise call `%s`: the loop over %s in `%s` has the bound %s, which neither grows nor shrinks with %s"
                            what v u.uname (pp e) x) loops) e) in
                  (least_most lo false, least_most hi true) in
            (* a bound that is no number at the call (a presence loop on a value of the caller, `1 - (…)`):
               its shape's bound, so every trip it may make is covered *)
            let hi' = match span hi' lo', fold lo', upper_literal hi' with
              | Some _, _, _ -> hi'
              | None, Lit l, Some h -> Lit (max l h)
              | _ -> hi' in
            (match span hi' lo' with
             | Some 0 -> ()
             | Some _ -> go ((v, Var v') :: env) (loops @ [ (v', lo', hi') ]) b
             | None -> refuse "premise call `%s`: the loop over %s in `%s` has %s trips, not a number at the call" what v u.uname
                         (pp (Sysc_lin.simplify (Sub (hi', lo')))))
        | Guard (_, b) | GuardNot (_, b) -> go env loops b
        | Cases (_, arms) -> List.iter (fun (_, b) -> go env loops b) arms
        | Call (n, a) when is_round_helper n ->
            (* a round of a data block (its base the first value): that block's qubits; a port's round is on
               logical ancillas, the callee's own *)
            (match round_helper_info n, List.map sub a with
             | Some { hport = false; _ }, d :: _ ->
                 let lo, w = hull loops d in note qs "data" lo (w + (helper_code code n).Code.n - 1)
             | _ -> ())
        | Call (n, a) ->
            (match Hashtbl.find_opt by_name n with
             | None -> refuse "premise call `%s`: `%s` calls `%s`, which is no unit" what u.uname n
             | Some c ->
                 (* its values may name the loops around it: those loops stay around its body.  A call met again
                    with the same values in the same loops adds nothing *)
                 let a = List.map sub a in
                 let key = String.concat ";" (n :: List.map pp a
                     @ List.concat_map (fun (v, l, h) -> if List.exists (Gexpr.mentions v) a then [ v; pp l; pp h ] else []) loops) in
                 if not (Hashtbl.mem seen key) then begin
                   Hashtbl.replace seen key ();
                   let cframe = match List.find_index (( = ) qec_rec_frame) c.uformals with
                     | Some i -> List.nth a i | None -> Lit 0 in
                   collect ~depth:(depth + 1) ~what ~outer:loops ~seen c a cframe qs bs
                 end)
        | Op o ->
            List.iter (function
              | QD x -> let lo, w = hull loops (sub x) in note qs "data" lo w
              | QG _ | QA _ | QP _ -> ()) (op_qubits o);
            let written = match o with
              | Meas (_, _, r) -> [ r ] | Parity (_, _, _, _, d, _) -> [ d ] | Premise (_, _, w) -> w | _ -> [] in
            List.iter (function
              | BQ (Rec, lo, n) ->
                  let lo, w = hull loops (Add (frame, sub lo)) in
                  (match fold (sub n) with
                   | Lit k when k > 0 -> note bs "c" lo (w + k - 1)
                   | Lit _ -> ()
                   | k -> refuse "premise call `%s`: a record band of `%s` has width %s, not a number" what u.uname (pp k))
              | BQ (Syn, _, _) | BI _ | BS _ | BA _ -> ()) written in
      go (List.combine u.uformals args) outer u.ubody in
    (* the hulls, those whose starts differ by a number (`span`, the truncated differences of a multi-family
       address taken as true ones) joined into one, so that no two ranges of an operation can overlap unseen *)
    let merged (tbl : (string * string, idx * int * int) Hashtbl.t) =
      let entries = List.sort compare (Hashtbl.fold (fun (_, k) (sym, lo, hi) acc -> (k, (sym, lo, hi)) :: acc) tbl [])
                    |> List.map snd in
      let join (groups : (idx * int * int) list) ((sym, lo, hi) : idx * int * int) =
        (* a group: its base, and the least and largest offsets from it *)
        let start = Sysc_lin.simplify (Add (sym, Lit lo)) in
        let rec go = function
          | [] -> [ (start, 0, hi - lo) ]
          | (base, a, b) :: rest ->
              (match span start base, span base start with
               | Some d, _ -> (base, min a d, max b (d + hi - lo)) :: rest
               | None, Some d -> (start, 0, max (hi - lo) (d + b)) :: rest
               | None, None -> (base, a, b) :: go rest) in
        go groups in
      List.map (fun (base, a, b) -> (base, a, b)) (List.fold_left join [] entries) in
    let lower_unit (caller : unit_) : unit_ =
      let frame = if List.mem qec_rec_frame caller.uformals then Var qec_rec_frame else Lit 0 in
      let rec go = function
        | Call (n, args) as p ->
            (match premise_call_for n, Hashtbl.find_opt by_name n with
             | Some name, Some callee ->
                 let what = Printf.sprintf "%s in %s" n caller.uname in
                 let qs = Hashtbl.create 16 and bs = Hashtbl.create 16 in
                 let cframe = match List.find_index (( = ) qec_rec_frame) callee.uformals with
                   | Some i -> List.nth args i | None -> Lit 0 in
                 collect ~depth:0 ~what ~outer:[] ~seen:(Hashtbl.create 64) callee args cframe qs bs;
                 if Hashtbl.length qs = 0 then refuse "premise call `%s`: the callee touches no data qubit, so the operation has no site" what;
                 let sites = List.concat_map (fun (sym, lo, hi) ->
                     List.init (hi - lo + 1) (fun i -> QD (fold (Add (sym, Lit (lo + i)))))) (merged qs) in
                 let bands = List.map (fun (sym, lo, hi) ->
                     BQ (Rec, Sysc_lin.simplify (Sub (Add (sym, Lit lo), frame)), Lit (hi - lo + 1))) (merged bs) in
                 premise_noted name;
                 lowered := name :: !lowered;
                 Printf.eprintf "[sysc] premise %s: call of `%s` in `%s`: %d data qubits held (%s), %d record bands written\n%!"
                   name n caller.uname (List.length sites)
                   (String.concat ", " (List.map (fun (sym, lo, hi) -> Printf.sprintf "data[%s + %d .. %d]" (pp sym) lo hi) (merged qs)))
                   (List.length bands);
                 Hashtbl.replace premised (caller.uname, "call:" ^ n) ();
                 Op (Premise (name, sites, bands))
             | Some _, None -> refuse "premise call: `%s` (called in `%s`) is no unit" n caller.uname
             | None, _ -> p)
        | Seq _ as p -> seq_all (List.map go (items p))
        | For (v, lo, hi, b) -> For (v, lo, hi, go b)
        | Guard (r, b) -> Guard (r, go b)
        | GuardNot (r, b) -> GuardNot (r, go b)
        | Cases (s, arms) -> Cases (s, List.map (fun (j, b) -> (j, go b)) arms)
        | p -> p in
      { caller with ubody = go caller.ubody } in
    (* the units the run reaches from the program, not through a premise: only their calls are lowered; a gadget
       that is itself a premise, or that only a premise's body calls, keeps its body (nothing runs it) *)
    let reached = Hashtbl.create 64 in
    let rec reach (u : unit_) =
      if not (Hashtbl.mem reached u.uname) then begin
        Hashtbl.replace reached u.uname ();
        let rec calls = function
          | Call (n, _) -> if premise_call_for n = None then Option.iter reach (Hashtbl.find_opt by_name n)
          | Seq _ as p -> List.iter calls (items p)
          | For (_, _, _, b) | Guard (_, b) | GuardNot (_, b) -> calls b
          | Cases (_, arms) -> List.iter (fun (_, b) -> calls b) arms
          | _ -> () in
        calls u.ubody
      end in
    List.iter (fun (u : unit_) -> if u.uprogram then reach u) units;
    let out = List.map (fun (u : unit_) -> if Hashtbl.mem reached u.uname then lower_unit u else u) units in
    List.iter (fun (name, g) -> if not (List.mem name !lowered) then
        Printf.eprintf "[sysc] premise %s: no call of `%s` (or a copy) was found\n%!" name g) !premise_calls;
    out
  end

let seam_fused = ref 0
let batch_fused = ref 0
let seam_staggered : (string, unit) Hashtbl.t = Hashtbl.create 8
let rec expand_prog (e : env) : Qec_ast.prog -> prog = function
  | Qec_ast.Skip -> Skip
  | Qec_ast.Stmt (Qec_ast.Extract _ as s) -> expand_stmt e s
  | Qec_ast.Stmt s when e.pending <> [] -> let pre = flush_pending e in seq pre (expand_prog e (Qec_ast.Stmt s))
  | Qec_ast.Stmt s -> expand_stmt e s
  | Qec_ast.Seq _ as p ->
      (* flattened, so that a runtime if/else of two readouts is seen as one pair *)
      let rec go acc items = match surgery_residue_dispatch e items with
        | Some(selector,arms,rest) ->
            let pre=flush_pending e in
            let alternatives=List.map(fun(j,body)->
              let saved=snapshot e in
              let b=Fun.protect ~finally:(fun()->restore e saved)
                (fun()->let b=expand_prog e body in seq b (flush_pending e)) in
              j,b)arms in
            go (Cases(selector,alternatives)::pre::acc) rest
        | None -> match items with
        | (Qec_ast.Stmt (Qec_ast.MergeOp (tgt, Some m)) as s_merge)
          :: (Qec_ast.Stmt (Qec_ast.Extract (_, Some site)) as s_extract)
          :: (Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CSyn, syn))) as s_syn)
          :: (Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CRec, out))) as out_decode)
          :: (Qec_ast.Stmt (Qec_ast.Split (Some ss)) as s_split) :: rest
          when (premise_on "bridged_measure" || premise_on "in_block_measure") && m.Qec_ast.mfan = None
               && site.Qec_ast.eblk.Qec_ast.fam = m.Qec_ast.mname && ss.Qec_ast.sblk = m.Qec_ast.mname
               && lit_eq syn.Qec_ast.lo site.Qec_ast.edst.Qec_ast.lo
               && lit_eq out.Qec_ast.lo m.Qec_ast.mout.Qec_ast.lo && lit_eq out.Qec_ast.hi m.Qec_ast.mout.Qec_ast.hi
               && (match premise_slots tgt with
                   (* lowered when some outcome of the blocks' equality is a premise *)
                   | Some (sure, None) -> (List.length sure >= 2 && premise_on "bridged_measure")
                                          || (List.length sure = 1 && premise_on "in_block_measure")
                   | Some (sure, Some _) -> List.length sure + 1 >= 2 && premise_on "bridged_measure"
                                            || List.length sure = 1 && premise_on "in_block_measure"
                   | None -> false)
               && (let codes = List.map (factor_code e) tgt in
                   premise_code_ok "bridged_measure" codes && premise_code_ok "in_block_measure" codes) ->
            let pre = flush_pending e in
            (* the measurement on these distinct blocks: across two or more blocks the bridged premise, on one block
               the in-block one (a product of two logicals of one block), else, without that premise, ours *)
            let kind_of (fs : Qec_ast.lfactor list) = if List.length fs >= 2 then "bridged_measure" else "in_block_measure" in
            let premise_op (fs : Qec_ast.lfactor list) : prog =
              premise_noted (kind_of fs); Op (Premise (kind_of fs, premise_blocks e fs, [ qband m.Qec_ast.mout ])) in
            let on_blocks (fs : Qec_ast.lfactor list) : prog =
              if premise_on (kind_of fs) then seq (premise_op fs) (expand_prog e out_decode)
              else begin
                let saved = !premises in
                premises := List.filter (fun k -> k <> "bridged_measure" && k <> "in_block_measure") saved;
                Fun.protect ~finally:(fun () -> premises := saved) (fun () ->
                  expand_prog e (Qec_ast.Seq (s_merge, Qec_ast.Seq (s_extract, Qec_ast.Seq (s_syn,
                    Qec_ast.Seq (out_decode, s_split))))))
              end in
            let sure, maybe = Option.get (premise_slots tgt) in
            let body = match maybe with
              | None -> on_blocks sure
              | Some (f, distinct) when premise_on (kind_of (sure @ [ f ])) && premise_on (kind_of sure) ->
                  (* both outcomes premises writing one record: the case picks the blocks, one decode follows it *)
                  seq (Cases (distinct, [ (1, premise_op (sure @ [ f ])); (0, premise_op sure) ])) (expand_prog e out_decode)
              | Some (f, distinct) ->
                  (* the call's values decide whether f's block is another factor's: one arm each *)
                  let arm fs = let saved = snapshot e in
                    Fun.protect ~finally:(fun () -> restore e saved) (fun () -> seq (on_blocks fs) (flush_pending e)) in
                  Cases (distinct, [ (1, arm (sure @ [ f ])); (0, arm sure) ]) in
            Hashtbl.replace premised (e.unit_name, "merge:" ^ m.Qec_ast.mname) ();
            Hashtbl.replace premised (e.unit_name, "syndrome:" ^ pp (fold syn.Qec_ast.lo)) ();
            go (body :: pre :: acc) rest
        | Qec_ast.Stmt (Qec_ast.Surgery s)
          :: Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.APhys, checks))
          :: Qec_ast.Stmt (Qec_ast.ExtractSurgery (name, rounds, using, syn))
          :: Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CSyn, syndrome)))
          :: (Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CRec, out))) as out_decode)
          :: Qec_ast.Stmt (Qec_ast.SplitSurgery (_, _, split, readout)) :: rest
          when premise_on "in_block_measure" && s.pfam = None && s.bfam = None
               && name = s.wname && split = s.wname && List.length s.blocks = 1
               && premise_code_ok "in_block_measure" (List.map (fun (fam, _) -> code_of_family e fam) s.blocks)
               && lit_eq using.Qec_ast.lo checks.Qec_ast.lo && lit_eq syndrome.Qec_ast.lo syn.Qec_ast.lo
               && lit_eq out.Qec_ast.lo s.sout.Qec_ast.lo && lit_eq out.Qec_ast.hi s.sout.Qec_ast.hi ->
            let pre = flush_pending e in
            (* the surgery's one block, through a factor of its family at the block's own patch *)
            let family, patch = List.hd s.blocks in
            let f = match List.find_opt (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lfam = family) (List.concat s.products) with
              | Some f -> { f with Qec_ast.patch = patch }
              | None -> refuse "%s: in_block_measure: surgery `%s` has no factor on its block" e.unit_name s.wname in
            let qs = premise_blocks e [ f ] in
            premise_noted "in_block_measure";
            Hashtbl.replace premised (e.unit_name, "syndrome:" ^ pp (fold syn.Qec_ast.lo)) ();
            let op = Op (Premise ("in_block_measure", qs, [ qband s.sout; qband readout ])) in
            (* the split's readout is decoded, as the split decodes it (split_window): ours, not the premise's *)
            let readout_decode = expand_stmt e (Qec_ast.Decode (rounds, Some (Qec_ast.CRec, readout))) in
            go (readout_decode :: expand_prog e out_decode :: op :: pre :: acc) rest
        | (Qec_ast.Stmt (Qec_ast.Transversal _) as tr) :: Qec_ast.Stmt (Qec_ast.Extract (rounds, Some st)) :: rest
          when premise_on "pipelined_round" && one_plain_round rounds st && e.families = None && e.seam = None
               && premise_code_ok "pipelined_round" [ e.code ] ->
            (* the SE round after a transversal gate (Zhou2025, the round's gates pipelined with the next move):
               the premise on each block's data qubits and its measure qubits, writing nothing, then our readout
               of the measure qubits, writing the round's syndrome bits.  The measure qubits are one group,
               requested before the premise and released after the readout, so they stay held through it; the
               data qubits are free once the premise ends, and the block's next route may run beside the
               readout.  The decode of the band stays ours; the round helpers' workspace band (`using`) is not
               needed. *)
            let pre = flush_pending e in
            let gate = expand_prog e tr in
            (* every block's round of the run after the gate (`transversal CX c t; extract c; extract t`): the claim is
               each block's SE round's *)
            let rec run acc = function
              | Qec_ast.Stmt (Qec_ast.Extract (r, Some st')) :: more when one_plain_round r st' -> run (st' :: acc) more
              | more -> List.rev acc, more in
            let sts, rest = run [ st ] rest in
            let round st =
            let plan = match Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name:None
                ~last_parents:None (Some st) with
              | Ok p -> p | Error m -> refuse "%s: pipelined_round: %s" e.unit_name m in
            let slots, _ = Qec_extraction_targets.slots plan in
            let per = per_round e in
            let one (f, first, prefix) =
              let m = fresh e "rv_pm" in
              premise_noted "pipelined_round";
              when_present e first (seq_all
                ([ Def (m, Lit per, GPhys)
                 ; Op (Premise ("pipelined_round", premise_blocks e [ f ] @ List.init per (fun i -> QG (m, Lit i)), [])) ]
                 @ List.init per (fun i ->
                     Op (Meas (Sys_ast.BZ, QG (m, Lit i),
                               BQ (Syn, fold (Add (st.Qec_ast.edst.Qec_ast.lo, Add (Mul (prefix, Lit per), Lit i))), Lit 1)))))) in
            Hashtbl.replace premised (e.unit_name, "extract:" ^ pp (fold st.Qec_ast.edst.Qec_ast.lo)) ();
            List.map one slots in
            go (seq_all (List.concat_map round sts) :: gate :: pre :: acc) rest
        | (Qec_ast.Guard _ :: _) as here when premise_on "expected_fixup" && List.length (fst (fixup_run here)) >= 2 ->
            (* the record-guarded surgery corrections after a CCZ injection (Jacinto2026): the group is one premise
               on the data blocks its merges name, at the paper's expected cost of the group, after the classical
               read of every record its guards read (it waits for the injection's decode, as the guards did);
               the records the bodies write are written at its end.  Three corrections (a Toffoli's) are
               `spec premise.expected_fixup`, two (a lookup node's AND) `spec premise.expected_fixup2` *)
            let run, rest = fixup_run here in
            let name = match List.length run with
              | 3 -> "expected_fixup" | 2 -> "expected_fixup2"
              | n -> refuse "%s: expected_fixup: a run of %d guarded surgery corrections; the premise prices a group of three (a Toffoli's) or two (a node's AND)" e.unit_name n in
            ignore (Sysc_machine.premise e.machine name);
            let pre = flush_pending e in
            let reads = List.concat_map (function Qec_ast.Guard (sels, _) -> sel_bands e sels | _ -> []) run in
            let data = List.filter (fun (f : Qec_ast.lfactor) -> not (is_port f) && f.Qec_ast.lfam <> "LogicalAncilla")
                (List.concat_map (function Qec_ast.Guard (_, b) -> merge_factors b | _ -> []) run) in
            let blocks = List.sort_uniq compare (List.map (fun (f : Qec_ast.lfactor) -> (f.Qec_ast.lfam, pp (fold f.Qec_ast.patch), f)) data) in
            let blocks = List.fold_left (fun acc (fam, patch, f) ->
                if List.exists (fun (fam', patch', _) -> fam = fam' && patch = patch') acc then acc else (fam, patch, f) :: acc) [] blocks in
            if blocks = [] then refuse "%s: expected_fixup: the guarded corrections merge no data block" e.unit_name;
            (* the records the bodies write: their merges' outcomes and their logical readouts *)
            let rec writes acc = function
              | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some m)) -> qband m.Qec_ast.mout :: acc
              | Qec_ast.Stmt (Qec_ast.MeasLogical (_, b)) -> qband b :: acc
              | Qec_ast.Seq (a, b) -> writes (writes acc a) b
              | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> writes acc b
              | _ -> acc in
            let written = List.rev (List.fold_left (fun acc g -> match g with Qec_ast.Guard (_, b) -> writes acc b | _ -> acc) [] run) in
            List.iter (function Qec_ast.Guard (_, b) ->
                Option.iter (fun n -> Hashtbl.replace premised (e.unit_name, "fixup:" ^ n) ()) (first_merge_name b) | _ -> ()) run;
            premise_noted name;
            let op = Op (Premise (name, premise_blocks e (List.rev_map (fun (_, _, f) -> f) blocks), written)) in
            go (op :: Op (Frame (reads, [])) :: pre :: acc) rest
        | Qec_ast.Stmt (Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), Qec_ast.PFresh b)) :: rest
          when premise_on "one_round_prep" && lit_eq (width_of b) (Lit 1) && premise_code_ok "one_round_prep" [ e.code ] ->
            let pre = flush_pending e in
            let g, off = port_of e b.Qec_ast.lo in
            let n = (e.code).Code.n in
            premise_noted "one_round_prep";
            Hashtbl.replace premised (e.unit_name, "prep:" ^ pp (fold b.Qec_ast.lo)) ();
            let op = Op (Premise ("one_round_prep", List.init n (fun i -> QG (g, fold (Add (off, Lit i)))), [])) in
            go (op :: pre :: acc) rest
        | Qec_ast.Stmt (Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), Qec_ast.PLogical f)) :: rest
          when premise_on "one_round_prep" && premise_code_ok "one_round_prep" [ factor_code e f ] ->
            (* an existing block prepared again (a reset): the re-encoding is the premise's one round *)
            let pre = flush_pending e in
            let qs = premise_blocks e [ f ] in
            premise_noted "one_round_prep";
            Hashtbl.replace premised (e.unit_name, "prep:" ^ f.Qec_ast.lfam ^ ":" ^ pp (fold f.Qec_ast.patch)) ();
            go (Op (Premise ("one_round_prep", qs, [])) :: pre :: acc) rest
        | (Qec_ast.Stmt (Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), Qec_ast.PFresh b)) as prep) :: rest
          when !merge_prep && merged_next b rest ->
            Hashtbl.replace preps_before_merge (e.unit_name, pp (fold b.Qec_ast.lo)) ();
            prep_before_merge := true;
            let p = Fun.protect ~finally:(fun () -> prep_before_merge := false) (fun () -> expand_prog e prep) in
            go (p :: acc) rest
        | (Qec_ast.Stmt (Qec_ast.MeasLogical (f, b)) as read)
          :: (Qec_ast.Stmt (Qec_ast.PrepState (_, Qec_ast.PLogical f')) :: _ as rest)
          when !reset_once && f.Qec_ast.lfam = f'.Qec_ast.lfam && lit_eq f.Qec_ast.patch f'.Qec_ast.patch ->
            Hashtbl.replace reads_before_reset (e.unit_name, pp (fold b.Qec_ast.lo)) ();
            read_before_reset := true;
            let p = Fun.protect ~finally:(fun () -> read_before_reset := false) (fun () -> expand_prog e read) in
            go (p :: acc) rest
        | Qec_ast.Stmt (Qec_ast.Decode (rounds, Some (Qec_ast.CSyn, syn)))
          :: Qec_ast.Stmt (Qec_ast.Decode (_, Some (Qec_ast.CRec, out)) as out_decode)
          :: Qec_ast.Stmt (Qec_ast.SplitSurgery (_, _, split_name, readout)) :: rest
          when (match window_of_syndrome e syn with Some (_, w) -> w.w_graph <> None | None -> false) ->
            let name, w = Option.get (window_of_syndrome e syn) in
            if name <> split_name || not (lit_eq out.Qec_ast.lo w.w_out.Qec_ast.lo)
                || not (lit_eq out.Qec_ast.hi w.w_out.Qec_ast.hi) then
              refuse "%s: graph window `%s` requires its own adjacent outcome decode and split" e.unit_name name;
            let pre = flush_pending e in
            let outcome = decode_window ~joint_split:true e rounds name w in
            let outcome = seq outcome (expand_stmt e out_decode) in
            let body = split_window ~graph_outcome:outcome e name readout in
            go (body :: pre :: acc) rest
        | Qec_ast.Stmt (Qec_ast.MergeBatch (ts, Some m))
          :: (Qec_ast.Stmt (Qec_ast.Extract (_, Some site)) as extract) :: rest
          when site.Qec_ast.eblk.Qec_ast.fam = m.Qec_ast.mname ->
            let pre = flush_pending e in
            let acc = pre :: acc in
            let seams = expand_batch e ts m in
            (* one loop of rounds: the VM reads private blocks of one round as one interval per trip *)
            let major = !round_major in
            round_major := true;
            let extraction = Fun.protect ~finally:(fun () -> round_major := major) (fun () -> expand_prog e extract) in
            (match Sysc_seam_rounds.fuse_batch ~seams ~extraction with
             | Some fused -> incr batch_fused; go (fused :: acc) rest
             | None -> go (extraction :: seq_all seams :: acc) rest)
        | (Qec_ast.Stmt (Qec_ast.MergeOp (_, Some m)) as merge)
          :: (Qec_ast.Stmt (Qec_ast.Extract (_, Some site)) as extract) :: rest
          when !seam_rounds && site.Qec_ast.eblk.Qec_ast.fam = m.Qec_ast.mname ->
            seam_cat := None;
            let pre = flush_pending e in
            let acc = pre :: acc in
            let seam = expand_prog e merge in
            let extraction = expand_prog e extract in
            (match Sysc_seam_rounds.fuse ?cat:!seam_cat ~contacts:(contact_trip e) ~seam ~extraction () with
             | Some fused ->
                 incr seam_fused;
                 (* a staggered loop needs no overlap between its trips: P6 need not look for one *)
                 (match !seam_cat with Some (s, _) -> Hashtbl.replace seam_staggered s () | None -> ());
                 go (fused :: acc) rest
             | None -> go (extraction :: seam :: acc) rest)
        | a :: b :: rest when readout_pair a b <> None ->
            let s, rx, ry = Option.get (readout_pair a b) in
            let pre = flush_pending e in
            go (expand_readout_pair e s rx ry :: pre :: acc) rest
        | x :: rest -> go (expand_prog e x :: acc) rest
        | [] -> seq_all (List.rev acc) in
      go [] (Qec_magic_in.flatten p)
  | Qec_ast.ForRange (v, lo, hi, body) ->
      let pre = flush_pending e in
      let s = snapshot e in
      let outer = e.loops in
      e.loops <- (v, lo, hi) :: outer;
      let b = Fun.protect ~finally:(fun () -> e.loops <- outer) (fun () -> expand_prog e body) in
      let b = seq b (flush_pending e) in
      restore e s;
      seq pre (For (v, lo, hi, b))
  | Qec_ast.Guard (sels, body)
    when List.exists (function Qec_ast.SelNot _ -> true | _ -> false) sels && frames_only body ->
      expand_prog e (positive_frame_guards sels body)
  | Qec_ast.Guard (sels, body) ->
      let pre = flush_pending e in
      (* Negated selectors of any other body: the negated guard (user decision, 2026-10-19),
         inside the guard of the positive ones. *)
      let neg, pos = List.partition_map (function
        | Qec_ast.SelNot (Qec_ast.SelNot _) -> refuse "a doubly negated selector"
        | Qec_ast.SelNot s -> Either.Left s
        | s -> Either.Right s) sels in
      let pos = if neg = [] then sel_bands e pos else List.map (sel_band e) pos
      and neg = List.map (sel_band e) neg in
      let s = snapshot e in
      let b = expand_prog e body in
      let b = seq b (flush_pending e) in
      restore e s;
      (* Each guard after the classical read of its own bands, then the guarded body. *)
      if neg = [] then seq pre (seq (Op (Frame (pos, []))) (Guard (pos, b)))
      else
        let b = seq (Op (Frame (neg, []))) (GuardNot (neg, b)) in
        seq pre (if pos = [] then b else seq (Op (Frame (pos, []))) (Guard (pos, b)))
  | Qec_ast.Call (name, args) -> let pre = flush_pending e in seq pre (expand_call e name args)

(* ---- files ---- *)

let rec names_of_prog acc = function
  | Qec_ast.Skip | Qec_ast.Stmt _ -> acc
  | Qec_ast.Seq (a, b) -> names_of_prog (names_of_prog acc a) b
  | Qec_ast.ForRange (v, _, _, b) -> names_of_prog (v :: acc) b
  | Qec_ast.Guard (_, b) -> names_of_prog acc b
  | Qec_ast.Call (n, _) -> n :: acc

type expanded =
  { units : unit_ list          (* helpers first, then gadgets in declaration order, then program *)
  ; data_blocks : idx }         (* the program's data register, in blocks *)

let expand_file ?families ~(code : Code.block) ~(machine : Sysc_machine.t) ~(data_family : string)
    ~(data_blocks : idx) (f : Qec_ast.qec_file) : expanded =
  (* a multi-code file: its codes name its helpers (P2-sys) *)
  file_codes := (if families = None then [] else f.Qec_ast.codes);
  Hashtbl.reset uniform_syndrome; merge_certs := []; unverified := []; port_groups := []; Hashtbl.reset dispatch_units;
  file_surgery := f.Qec_ast.fsurgery; Hashtbl.reset windows; window_certs := []; Hashtbl.reset window_units; Hashtbl.reset window_calls; Hashtbl.reset deformed_checks; Hashtbl.reset logical_products; Hashtbl.reset table_by_content;
  cadence_certs := [];
  Hashtbl.reset unit_requires;
  List.iter (fun (g : Qec_ast.gadget) ->
    if g.grequires <> [] then Hashtbl.replace unit_requires g.gname g.grequires) f.gadgets;
  Hashtbl.reset magic_inputs;
  List.iter (fun (g : Qec_ast.gadget) ->
    if g.Qec_ast.gmagic_in <> [] then Hashtbl.replace magic_inputs g.gname g.Qec_ast.gmagic_in) f.gadgets;
  walk_requests := [];
  let qec_gadgets = List.map (fun (g : Qec_ast.gadget) -> (g.gname, g.gformals)) f.gadgets in
  let helpers = ref [] in
  let one ~program name formals body =
    let reserved = names_of_prog (List.map (function Qec_ast.FIdx v | Qec_ast.FFam (_, _, v) -> v) formals) body in
    let e = { code; machine; data_family; unit_name = name; program; reserved
            ; formals = Qec_call_arguments.scalar_names formals; counter = 0
            ; anc = []; port = []; port_bands = []; loops = []; seam = None; helpers = []; qec_gadgets; pending = []
            ; data_count = List.find_map (function
                | Qec_ast.FFam (_, c, v) when v = data_family -> Some c | _ -> None) formals
            ; data_base = (if List.mem "rv_database" (Qec_call_arguments.scalar_names formals)
                           then Var "rv_database" else Lit 0)
            ; families
            ; family_counts = (if families = None then [] else List.filter_map (function
                | Qec_ast.FFam (_, c, v) when v <> "LogicalAncilla" -> Some (v, c) | _ -> None) formals) } in
    enter_magic_inputs e name;
    let b = expand_prog e body in
    let b = seq b (flush_pending e) in
    let clauses = match Hashtbl.find_opt magic_inputs name with Some c -> c | None -> [] in
    (* the clause blocks' qubits become absolute, and their base address (passed to the round
       helpers) the address formal *)
    let b = if clauses = [] then b else
      let subs = List.mapi (fun i _ -> (base_var (magic_in_group i), Var (magic_in_formal i))) clauses in
      Sysc_ir.map_idx_prog (fun x -> fold (subst_idx subs x)) (rewrite_magic_in b) in
    List.iter (fun h -> if not (List.mem h !helpers) then helpers := !helpers @ [ h ]) e.helpers;
    { uname = name
    ; uformals = List.map rename_formal (Qec_call_arguments.scalar_names formals)
                 @ List.mapi (fun i _ -> magic_in_formal i) clauses
    ; ubody = b; uprogram = program } in
  let gadgets = List.map (fun (g : Qec_ast.gadget) ->
    if is_round_helper g.gname then refuse "gadget `%s` shadows a compiler round helper" g.gname;
    Sysc_ir.timed_hook ("P2 " ^ g.gname) (fun () -> one ~program:false g.gname g.gformals g.gbody)) f.gadgets in
  let program = one ~program:true "program" f.prog_formals f.body in
  let helper_units = List.map (round_helper_named code) !helpers in
  let dispatch = Hashtbl.fold (fun _ u acc -> u :: acc) dispatch_units []
                 |> List.sort (fun a b -> compare a.uname b.uname) in
  List.iter (fun (g : Qec_ast.gadget) ->
    if is_derived_helper g.gname then refuse "gadget `%s` shadows a compiler helper" g.gname)
    f.gadgets;
  { units = helper_units @ dispatch @ gadgets @ [ program ]; data_blocks }

(* ---- the .qec record extent of each unit, per register ----

   The unit's .qec header does not bound its syndrome register (a program may
   declare `c: 0` and write `syndrome[0,8)`), so the extent is computed from
   every band the unit writes or reads, relative to the unit's own .qec frame.
   A loop takes a binder-free bound of its body's extent; a call contributes its
   frame argument plus the callee's extent at its arguments.

   An extent is kept as the list of candidate ends no other candidate provably
   dominates (Sysc_lin.geq); its value is their maximum, bounded above by their
   sum when more than one remains.

   A self-recursive gadget of rank `r` (every self call passes `r - 1` and runs
   only under the presence `1 - (1 - r)`) is bounded by induction on `r`:
   with M(r) the extent of one level (its own bands and the frame bases it
   passes, self calls contributing nothing further) and M nondecreasing in r,
     E(0) <= M(0),   E(r) <= max(M(r), M(r) + E(r - 1)) <= (r + 1) * M(r).
   M is first bounded by replacing each 0/1 presence under sums and products by 1. *)
let add_end (ends : idx list) (e : idx) : idx list =
  let e = fold e in
  if e = Lit 0 || List.exists (fun x -> Sysc_lin.geq x e) ends then ends
  else e :: List.filter (fun x -> not (Sysc_lin.geq e x)) ends

let ends_bound (ends : idx list) : idx =
  match ends with
  | [] -> Lit 0
  | x :: xs -> fold (List.fold_left (fun a b -> Add (a, b)) x xs)

(* `e` is nondecreasing in `v` at every natural valuation (syntactically). *)
let rec monotone_in ?(pos = true) (v : string) (e : idx) : bool =
  match e with
  | Lit _ -> true
  | Var x -> x <> v || pos
  | _ when not (List.mem v (expr_vars e)) -> true
  | Add (a, b) | Mul (a, b) -> monotone_in ~pos v a && monotone_in ~pos v b
  | Sub (a, b) -> monotone_in ~pos v a && monotone_in ~pos:(not pos) v b
  | Pow (Lit k, b) when k >= 1 -> monotone_in ~pos v b
  | Pow (a, Lit _) -> monotone_in ~pos v a
  | Div (a, Lit k) when k > 0 -> monotone_in ~pos v a
  | _ -> false

let qec_extents (f : Qec_ast.qec_file) : (string * (idx * idx)) list =
  let tbl = Hashtbl.create 16 in
  let active = Hashtbl.create 16 in
  let find name = match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) f.Qec_ast.gadgets with
    | Some g -> g | None -> refuse "call to undeclared gadget `%s`" name in
  let stmt_ends (s : Qec_ast.stmt) : (ckind * idx) list =
    let b k (x : Qec_ast.band) = [ (k, x.Qec_ast.hi) ] in
    let sels ss = List.concat_map (function
      | Qec_ast.SelBits (Qec_ast.CSyn, x, _) | Qec_ast.SelNot (Qec_ast.SelBits (Qec_ast.CSyn, x, _)) -> b Syn x
      | Qec_ast.SelBits (Qec_ast.CRec, x, _) | Qec_ast.SelNot (Qec_ast.SelBits (Qec_ast.CRec, x, _)) -> b Rec x
      | _ -> []) ss in
    match s with
    | Qec_ast.MergeOp (_, Some m) | Qec_ast.MergeBatch (_, Some m) -> b Rec m.Qec_ast.mout
    | Qec_ast.Extract (_, Some st) -> b Syn st.Qec_ast.edst
    | Qec_ast.MeasLogical (_, x) -> b Rec x
    | Qec_ast.ParityRec (v, n, _, ss, x) ->
        (* a family's band ends are taken at their largest over the binder's range *)
        let over (k, e) =
          if not (List.mem v (expr_vars e)) then (k, e)
          else match Gexpr.extremes ~v ~lo:(Lit 0) ~hi:n e with
            | Some (_, h) -> (k, fold h)
            | None -> refuse "a record parity family's band end `%s` has no bound over `%s`" (pp e) v in
        b Rec x @ List.map over (sels ss)
    | Qec_ast.Decode (_, Some (Qec_ast.CSyn, x)) -> b Syn x
    | Qec_ast.Decode (_, Some (Qec_ast.CRec, x)) -> b Rec x
    | Qec_ast.CondFrame (ss, _) | Qec_ast.CondMerge (ss, _, _) -> sels ss
    | Qec_ast.StoreSrc (_, _, sel) -> sels [ sel ]
    | Qec_ast.Surgery { sout; _ } -> b Rec sout
    | Qec_ast.ExtractSurgery (_, _, _, s) -> b Syn s
    | Qec_ast.SplitSurgery (_, _, _, x) -> b Rec x
    | _ -> [] in
  (* self: the gadget being solved and its self calls; guards: the enclosing presences *)
  let rec walk ~self ~(guards : idx list) (p : Qec_ast.prog) : idx list * idx list =
    let join (a1, a2) (b1, b2) = List.fold_left add_end a1 b1, List.fold_left add_end a2 b2 in
    match p with
    | Qec_ast.Skip -> [], []
    | Qec_ast.Stmt s ->
        List.fold_left (fun (sy, rc) (k, e) -> match k with
          | Syn -> add_end sy e, rc | Rec -> sy, add_end rc e) ([], []) (stmt_ends s)
    | Qec_ast.Seq (a, b) -> join (walk ~self ~guards a) (walk ~self ~guards b)
    | Qec_ast.Guard (ss, body) ->
        join (walk ~self ~guards (Qec_ast.Stmt (Qec_ast.CondFrame (ss, [])))) (walk ~self ~guards body)
    | Qec_ast.ForRange (v, lo, hi, body) ->
        let guards = if fold lo = Lit 0 then fold hi :: guards else guards in
        let b1, b2 = walk ~self ~guards body in
        let over e = if not (List.mem v (expr_vars e)) then e else
          match Gexpr.bound_over ~v ~lo ~hi e with
          | Some x when not (List.mem v (expr_vars x)) -> fold x
          | _ -> refuse "loop `%s`: record extent `%s` has no binder-free bound" v (pp e) in
        List.fold_left add_end [] (List.map over b1), List.fold_left add_end [] (List.map over b2)
    | Qec_ast.Call (name, args) ->
        let g = find name in
        let bindings = match Qec_call_arguments.project_identity g.Qec_ast.gformals args with
          | Ok b -> b | Error m -> refuse "call `%s`: %s" name m in
        let frame formal = match List.assoc_opt formal bindings with Some a -> a | None -> Lit 0 in
        let cs, cr = match self with
          | Some (me, calls) when me = name ->
              (* a self call: its bindings and guards are kept for the induction *)
              calls := (bindings, guards) :: !calls;
              Lit 0, Lit 0
          | _ ->
              if Hashtbl.mem active name then
                refuse "gadget `%s`: mutual recursion has no record-extent bound" name;
              unit_extent g in
        let inst e = fold (subst_idx bindings e) in
        [ fold (Add (frame Qec_ast.syn_base_formal, inst cs)) ], [ fold (Add (frame Qec_ast.rec_base_formal, inst cr)) ]
  and unit_extent (g : Qec_ast.gadget) : idx * idx =
    match Hashtbl.find_opt tbl g.Qec_ast.gname with
    | Some x -> x
    | None ->
        Hashtbl.replace active g.Qec_ast.gname ();
        let calls = ref [] in
        let m1, m2 = walk ~self:(Some (g.Qec_ast.gname, calls)) ~guards:[] g.Qec_ast.gbody in
        let m1 = ends_bound m1 and m2 = ends_bound m2 in
        let x = match !calls with
          | [] -> m1, m2
          | calls ->
              (* Every 0/1 presence in a monotone position (the rank's guard, a
                 block-aliasing indicator) bounded by 1: M' >= M, and the induction
                 below holds for M'. *)
              let m1 = fold (bound_all_presence m1) and m2 = fold (bound_all_presence m2) in
              (* the rank: a formal every self call passes as `r - 1`, under the presence of r *)
              let presence r = fold (Sub (Lit 1, Sub (Lit 1, Var r))) in
              let decrements r (bindings, guards) =
                (match List.assoc_opt r bindings with
                 | Some a -> fold a = fold (Sub (Var r, Lit 1))
                 | None -> false)
                && List.exists (fun h -> h = presence r) guards in
              let rank = match List.find_opt (fun (r, _) -> List.for_all (decrements r) calls)
                                 (fst (List.hd calls)) with
                | Some (r, _) -> r
                | None -> refuse "gadget `%s`: a self call does not pass a guarded `rank - 1`; \
                                  its record extent has no bound" g.Qec_ast.gname in
              if not (monotone_in rank m1 && monotone_in rank m2) then
                refuse "gadget `%s`: its per-level record extent (%s; %s) is not nondecreasing in `%s`"
                  g.Qec_ast.gname (pp m1) (pp m2) rank;
              (* M(r - 1) is read at the self call's arguments: every other
                 parameter of M must be passed unchanged. *)
              List.iter (fun v ->
                if v <> rank then
                  List.iter (fun (bindings, _) -> match List.assoc_opt v bindings with
                    | Some a when fold a <> Var v ->
                        refuse "gadget `%s`: a self call changes `%s`, on which its per-level \
                                record extent depends" g.Qec_ast.gname v
                    | _ -> ()) calls) (expr_vars m1 @ expr_vars m2);
              let levels = Add (Var rank, Lit 1) in
              fold (Mul (levels, m1)), fold (Mul (levels, m2)) in
        Hashtbl.remove active g.Qec_ast.gname;
        Hashtbl.replace tbl g.Qec_ast.gname x; x in
  let gadgets = List.map (fun g -> (g.Qec_ast.gname, unit_extent g)) f.Qec_ast.gadgets in
  let p1, p2 = walk ~self:None ~guards:[] f.Qec_ast.body in
  gadgets @ [ ("program", (ends_bound p1, ends_bound p2)) ]

(* The word walk of each synthesized rotation's sign and shape: for each position of the word
   of depth `e`, its item in order.  Tables (listing data): the words' codes, each depth's
   first position and length; depth tables cover 65536 depths (empty past the certified words,
   as the policy truncates).  Each position gets fresh record groups sized for the widest item;
   ancillas are placed by P5 per trip, as for any loop. *)
let synth_depths = 65536

let walk_units (f : Qec_ast.qec_file) : unit_ list =
  if !walk_requests = [] then [] else
  let extents = qec_extents f in
  List.map (fun (name, neg, kinds, fam) ->
    let shape = Rotation_synthesis.shape kinds in
    let codes = Rotation_synthesis.codes neg in
    let item code =
      let n = match fam with
        | None -> Rotation_synthesis.item_name shape code
        | Some fam -> Rotation_synthesis.family_item_name shape code fam in
      match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = n) f.Qec_ast.gadgets with
      | Some g -> g | None -> refuse "synthesized rotation `%s`: the .qec has no item gadget `%s`" name n in
    let items = List.map (fun c -> (c, item c)) codes in
    (* An item's extent may test whether two wires share a block (the number of parents an
       extraction counts); a position reserves the larger case (each 0/1 presence bounded by 1). *)
    let lit what (e : idx) = match fold (bound_all_presence (fold e)) with
      | Lit k -> k | e -> refuse "synthesized rotation `%s`: %s `%s` is not literal" name what (pp e) in
    let s = List.fold_left (fun a (_, (g : Qec_ast.gadget)) ->
      max a (lit "item syndrome extent" (fst (List.assoc g.Qec_ast.gname extents)))) 0 items
    and r = List.fold_left (fun a (_, (g : Qec_ast.gadget)) ->
      max a (lit "item record extent" (snd (List.assoc g.Qec_ast.gname extents)))) 0 items in
    let words = Array.init (Rotation_synthesis.max_depth + 1) (fun d -> Rotation_synthesis.word d neg) in
    let longest = Array.fold_left (fun a w -> max a (Array.length w)) 1 words in
    let starts = Array.make (Rotation_synthesis.max_depth + 1) 0 in
    Array.iteri (fun d _ -> if d > 0 then starts.(d) <- starts.(d - 1) + Array.length words.(d - 1)) words;
    let flat = Array.concat (Array.to_list words) in
    let pad a = Array.append a (Array.make longest 0) in
    let depth g = Array.init synth_depths (fun d -> if d <= Rotation_synthesis.max_depth then g d else 0) in
    let table what = "synth" ^ what ^ (if neg then "n" else "p") ^ shape in
    let t_code = table "Code" and t_start = table "Start" and t_len = table "Len" in
    Sys_ast.register_table t_code (pad flat);
    Sys_ast.register_table t_start (depth (fun d -> starts.(d)));
    Sys_ast.register_table t_len (depth (fun d -> Array.length words.(d)));
    let wires = List.mapi (fun k _ -> Printf.sprintf "w%d" k) kinds in
    let db = Qec_ast.data_base_formal in
    List.iter (fun (_, (g : Qec_ast.gadget)) ->
      if g.Qec_ast.gmagic_in <> [] then
        refuse "synthesized rotation item `%s` declares `magic_in`: the word walk delivers no state"
          g.Qec_ast.gname) items;
    let args (g : Qec_ast.gadget) = List.map (fun fm ->
      if List.mem fm wires || fm = db then Var fm
      else if fm = Qec_ast.anc_base_formal || fm = Qec_ast.lanc_base_formal then Lit 0
      else if fm = Qec_ast.syn_base_formal then Var (base_var "wsyn")
      else if fm = Qec_ast.rec_base_formal then Var (base_var "wrec")
      else refuse "synthesized rotation item `%s`: unexpected formal `%s`" g.Qec_ast.gname fm)
      (Qec_call_arguments.scalar_names g.Qec_ast.gformals) in
    let pos = Add (Arr (t_start, Var "e"), Var "rv_word") in
    let arms = List.map (fun (c, (g : Qec_ast.gadget)) -> (c, Call (g.Qec_ast.gname, args g))) items in
    let body = For ("rv_word", Lit 0, Arr (t_len, Var "e"),
      seq_all [ (if s > 0 then IDef ("wsyn", Lit s, Syn) else Skip)
              ; (if r > 0 then IDef ("wrec", Lit r, Rec) else Skip)
              ; Cases (Arr (t_code, pos), arms) ]) in
    { uname = name; uformals = [ "e" ] @ wires @ [ db ]; ubody = body; uprogram = false })
    (List.rev !walk_requests)

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_shared calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  premises := [];
  premise_codes := [];
  premise_calls := [];
  Hashtbl.reset premise_counts;
  Hashtbl.reset premised;
  batch_fused := 0;
  transversal_layers_ref := false;
  read_before_reset := false;
  prep_before_merge := false;
  file_codes := [];
  merge_certs := [];
  Hashtbl.reset unit_requires;
  Hashtbl.reset dispatch_units;
  port_groups := [];
  unverified := [];
  Hashtbl.reset helper_blocks;
  Hashtbl.reset shared_ops;
  fan_cap := 256;
  fan_ladders := false;
  fan_literals := false;
  Hashtbl.reset fan_widths;
  code_rows := [];
  colour_rounds := false;
  route_rounds := false;
  round_major := false;
  parallel_decode := false;
  independent_decodes := false;
  Hashtbl.reset decode_binders;
  cell_decode := false;
  Hashtbl.reset decode_plans;
  Hashtbl.reset cell_memo;
  Hashtbl.reset uniform_syndrome;
  Hashtbl.reset family_binders;
  cat_checks := false;
  Hashtbl.reset independent_binders;
  family_conditions := [];
  families_proved := 0;
  literal_members := false;
  contact_rounds := false;
  Hashtbl.reset contact_variants;
  layered_rounds := false;
  reset_once := false;
  Hashtbl.reset reads_before_reset;
  merge_prep := false;
  seam_layer := false;
  seam_rounds := false;
  seam_fused := 0;
  Hashtbl.reset seam_staggered;
  seam_cat := None;
  Hashtbl.reset preps_before_merge;
  clone_requires := false;
  transversal_layers := false;
  route_capacity := max_int;
  heavy_route := false;
  local_rounds := false;
  routed_helpers := [];
  local_rounds_code := None;
  Hashtbl.reset helper_spans;
  cadence_certs := [];
  complementary_readouts := 0;
  walk_requests := [];
  file_surgery := [];
  layered_windows := false;
  Hashtbl.reset windows;
  window_certs := [];
  Hashtbl.reset window_units;
  Hashtbl.reset window_calls;
  Hashtbl.reset deformed_checks;
  mask_tables := 0;
  Hashtbl.reset table_by_content;
  Hashtbl.reset logical_products;
  Hashtbl.reset magic_inputs
