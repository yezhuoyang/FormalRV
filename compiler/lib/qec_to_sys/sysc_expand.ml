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
(* the layer that lays a block over a logical row whose index is not a number in its unit *)
let cover_prefix = "coverLayer"
let is_dispatch_helper n = has_prefix ladder_prefix n || has_prefix frame_prefix n || has_prefix fan_prefix n
                           || has_prefix cover_prefix n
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
  ; mc_sim : (Qec_ast.fan * prog) option
                            (* `cat-labels`: the family C2 simulates and the statements emitted for it: the merge's
                               own, or for a family of more cat qubits than `labelled_sim_cells` the same emission
                               at its first members (the whole emission is then read gate by gate, not simulated) *)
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
(* The qubits of one block of a port group whose code is not the file's (`alloc LogicalAncilla@CODE`),
   by the group's name. *)
let port_group_n : (string, int) Hashtbl.t = Hashtbl.create 8
(* (unit, group, statement) of every block a statement lays over logical rows (`transversal CX F[e] X[..]`
   and its family form): the group that holds the block, none when the block is not one of `LogicalAncilla`.
   Read by `cover-overlap` (Sysc_cover_overlap). *)
let cover_groups : (string * string option * string) list ref = ref []
let unverified : string list ref = ref []

(* A round unit of a lattice merge (`lattice-surgery`, Sysc_expand.expand_lattice_merge): its name, rows a
   round, the rows of the product among them, and its bridge sites as offsets from its segment's first
   ancilla qubit (the strip's first, on a strip). *)
type ltemplate = { tunit : string; trows : int; tprod : int list; tbridges : int list
                  ; tbands : (string * int) list }
    (* the bands its rows are written to, in row order: [cbase] alone, or a block's own checks at `cbase`
       (declared) and its faces at `cbase2` (invented), or a pair's: A's own at `cbase`, B's at `cbaseB`,
       both blocks' faces at `cbase2` *)

(* where band [f] of [tp] starts among its rows, and how many rows it has (0: none) *)
let band_at (tp : ltemplate) (f : string) : int * int =
  let rec go k = function
    | [] -> (k, 0)
    | (g, c) :: rest -> if g = f then (k, c) else go (k + c) rest in
  go 0 tp.tbands

(* a family member's round units: its own checks (a loop over the members in order, as the declared band
   lays their slots out); when it is read, its faces with the bus and its segment's faces; when it is not,
   its near edge and its segment's faces *)
type lmember = { m_own : ltemplate; m_read : ltemplate; m_unread : ltemplate }

(* a fixed block's round units: its own checks (into the declared band), its faces with the ancilla and, on
   a bus, its segment's faces (into an invented band) *)
type lrole = LOwn of int | LFaces of int

(* An open merge measured by lattice surgery: the construction (Seam_surgery, a representative one for a
   family), the fixed factors (block b is factor b), the round units, the strip or bus, and, once
   extracted, the invented syndrome band its rounds write. *)
type lattice =
  { lt : Seam_surgery.t
  ; lfixed : Qec_ast.lfactor array
  ; lfan : Qec_ast.fan option                       (* a family: its members are the bus's later segments *)
  ; lturned : bool array                            (* a fixed factor of the other letter: H on every qubit around the merge *)
  ; lgroup : string                                 (* the strip or bus *)
  ; lsize : idx                                     (* its qubits *)
  ; lsegq : int                                     (* a bus segment's qubits (0: a strip) *)
  ; lunits : (lrole * ltemplate Lazy.t) list        (* the fixed blocks' units, registered when called *)
  ; lmerged : ltemplate Lazy.t option array         (* a fixed block's own checks and faces in one unit (used
                                                       when its slot is surely present) *)
  ; lpair : ltemplate Lazy.t option                 (* a strip's two blocks, their own checks and faces in one
                                                       unit (used when both slots are surely present) *)
  ; lmember : lmember option
  ; ltail : ltemplate option
  ; lout : Qec_ast.band                             (* the merge's outcome band: two bits a round *)
  ; mutable lsyn : (string * idx * Qec_ast.band) option    (* invented band, rounds, the declared band *)
  ; mutable ldecodes : prog list
  ; lfold : band list                               (* held frames' conditions that flip its product *)
  ; mutable lraw : (string * idx) option }          (* with [lfold]: the band of the rounds' raw products *)
    (* the merge's decodes, held from its extraction to its split, which emits them after its readout: a
       decode is classical, so the strip is read right after the last merged round, not a decoder latency
       later (a loop of decodes is a barrier of P6) *)

type seam =
  { helper : qubit
  ; parity : band
  ; target : Qec_ast.ltarget
  ; mname : string option
  ; fan : Qec_ast.fan option    (* a merge's parametric family: its extraction covers every member *)
  ; more_helpers : qubit list   (* a `mergebatch`'s helpers after the first: the split reads each *)
  ; lattice : lattice option }

(* `defer-frames`: a logical frame update held instead of written at its place (see [release_held]): its
   condition (one record band), its logicals, and how it is written *)
type held = { hcond : band; htgt : Qec_ast.ltarget; hemit : Qec_ast.ltarget -> prog }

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
  ; mutable held : held list           (* `defer-frames`: frame updates held, in their order *)
  ; qec_gadgets : (string * Qec_ast.formal list) list
  ; data_count : idx option            (* the blocks of the unit's data register *)
  ; data_base : idx                    (* the patch index of its first block *)
  ; families : Qec_families.t option   (* a multi-code file: its typed families (P2-sys) *)
  ; family_counts : (string * idx) list }  (* multi-code: each data family's blocks in this unit *)

let flush_pending (e : env) : prog =
  let p = seq_all e.pending in
  e.pending <- []; p

(* `defer-frames` (owner decision 2026-11-04). A Pauli frame is classical: in every paper's model a later
   physical operation does not wait for it (only a non-Clifford correction waits for the decoder). Written
   at its place, a frame update on a block waits for its condition's decode, and the next operation on the
   block waits for it (a lattice split's byproduct held the next merge on its block a decoder latency).
   So a frame update with a one-band condition is held. A later lattice merge whose product it
   anticommutes with has its outcome corrected by the condition (applying P and then measuring Q is
   measuring Q, flipping the outcome, then applying P), and a destructive readout it commutes with ends it
   with the block. Every other statement that may involve its blocks, the end of a loop or guard body and
   the end of the unit write the held frames first, as without the option. *)
let defer_frames = ref false

(* write the held frames, in their order, except those [keep] holds *)
let release_held ?(keep = fun (_ : held) -> false) (e : env) : prog =
  let out, stay = List.partition (fun h -> not (keep h)) e.held in
  e.held <- stay;
  seq_all (List.map (fun h -> h.hemit h.htgt) out)

(* two logicals: the same one, two that commute as operators on distinct logicals, or not known (indices
   that may coincide) *)
type logical_rel = LSame | LApart | LUnknown
let logical_rel ?(block_only = false) (a : Qec_ast.lfactor) (b : Qec_ast.lfactor) : logical_rel =
  if a.Qec_ast.lsel <> None || b.Qec_ast.lsel <> None then LUnknown
  else if not (String.equal a.Qec_ast.lfam b.Qec_ast.lfam) then LApart
  else
    let pa = fold a.Qec_ast.patch and pb = fold b.Qec_ast.patch in
    let la = fold a.Qec_ast.logical and lb = fold b.Qec_ast.logical in
    if pa = pb && (block_only || la = lb) then LSame
    else match pa, pb, la, lb with
      | Lit x, Lit y, _, _ when x <> y -> LApart
      | _, _, Lit x, Lit y when x <> y && pa = pb -> LApart
      | _ -> LUnknown

(* how a held frame meets a measured product: it flips the outcome (an odd number of its logicals
   anticommute with the product's), passes, or may share a block that is not known *)
let meets (h : held) (product : Qec_ast.ltarget) : [ `Flip | `Pass | `Unknown ] =
  let unknown = ref false and odd = ref false in
  List.iter (fun (a : Qec_ast.lfactor) -> List.iter (fun (b : Qec_ast.lfactor) ->
      match logical_rel a b with
      | LUnknown -> unknown := true
      | LSame -> if a.Qec_ast.lkind <> b.Qec_ast.lkind then odd := not !odd
      | LApart -> ()) product) h.htgt;
  if !unknown then `Unknown else if !odd then `Flip else `Pass

let fresh (e : env) (stem : string) : string =
  let rec go () =
    e.counter <- e.counter + 1;
    let n = Printf.sprintf "%s%d" stem e.counter in
    if List.mem n e.reserved then go () else n in
  go ()

let n_of (e : env) = e.code.Code.n
(* The code of a factor's block: the file's one code, or (multi-code) its family's; a
   LogicalAncilla factor is a block of the encoded-ancilla code `e.code`, a `LogicalAncilla@CODE`
   factor one of the declared code CODE. *)
let code_of_family (e : env) (fam : string) : Code.block =
  match e.families, Qec_ast.lanc_code fam with
  | None, Some code when code <> e.code.Code.name ->
      refuse "%s: blocks of `%s` need a file of several codes; this file has the one code `%s`"
        e.unit_name fam e.code.Code.name
  | None, _ -> e.code
  | Some fs, _ ->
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
  let n_of e g = match Hashtbl.find_opt port_group_n g with Some n -> n | None -> n_of e in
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
            then Some (g, fold (Mul (Sub (patch, lo), Lit (n_of e g)))) else None) e.port_bands in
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
               else (g, fold (Mul (Sub (patch, lo), Lit (n_of e g)))))
      | _ -> no ()
      with Exit -> Option.get (in_symbolic ())

let is_port (f : Qec_ast.lfactor) = Qec_ast.is_lanc f.Qec_ast.lfam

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

type read_kind = RSyn | RRec | RSrc of Qppm_ast.creg | RSynW of int | RRecW of int

(* `frame-widths` (off unless named): a read band whose width is a number at the call is read by the helper of that
   width, `logicalFrame<K>_c<w>(sel, dbase, r0)`, without the formal `n0`.  The update's classical traffic is then a
   number, and so are the classical services of every unit that calls the helper; with the width a formal they are
   symbolic, a unit of symbolic services is reserved at the machine's capacity, and no call of it is packed
   (Sysc_schedule.pack: "contract above capacity"), so a gadget that updates a frame through the helper is a
   barrier of its caller. *)
let frame_widths = ref false
let read_kind_name = function
  | RSyn -> "s" | RRec -> "c"
  | RSynW n -> "s" ^ string_of_int n | RRecW n -> "c" ^ string_of_int n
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
    match k with RSyn -> BQ (Syn, r, n) | RRec -> BQ (Rec, r, n) | RSrc c -> BS (c, r)
               | RSynW w -> BQ (Syn, r, Lit w) | RRecW w -> BQ (Rec, r, Lit w)) shape in
  let formals = List.concat (List.mapi (fun i k ->
    let r = "r" ^ string_of_int i in match k with RSrc _ | RSynW _ | RRecW _ -> [ r ] | _ -> [ r; "n" ^ string_of_int i ]) shape) in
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
(* `cat-labels` (with `cat-checks` and `seam-layer`): a family merge over a literal range whose members are literal
   blocks and labels once the index is written out, several of them logicals of one block (a code with k > 1),
   goes through the cat as a family of distinct blocks does: a cat qubit for every site of every member, so a
   round's contact with the data is not one member after another on the check qubit.  The members of one label
   whose index and block move by constant steps are one loop: its trips act on different blocks and different cat
   qubits, the same row in each.  The loops of different labels act on the same blocks, and P6 orders them.
   Cain-Xu's table write on [[468, 36, 20]]: X on an ancilla and on the set bits of a 2,048-bit word, 59 blocks
   of 36 labels; one `fanLadderX` call a bit on the check qubit took 452.6 ms a round. *)
let cat_labels = ref false
(* the cat qubits of the members up to which C2 simulates a labelled family at its own size
   (FORMALRV_LABELLED_SIM_CELLS) *)
let labelled_sim_cells () = match Option.bind (Sys.getenv_opt "FORMALRV_LABELLED_SIM_CELLS") int_of_string_opt with
  | Some n when n >= 1 -> n | _ -> 1600
(* SYSC_LABELLED_PLANT: a planted fault in a labelled family's own emission, for the controls of
   test/cat_labels.ml: 1 drops one contact of its last run, 2 puts its last run on the blocks after its own *)
let labelled_plant () = match Sys.getenv_opt "SYSC_LABELLED_PLANT" with Some "1" -> 1 | Some "2" -> 2 | _ -> 0
(* the members as (index, block, label), in index order: each a literal and no (block, label) twice; else None *)
let labelled_members (fn : Qec_ast.fan) : (int * int * int) list option =
  match fold fn.Qec_ast.flo, fold fn.Qec_ast.fhi with
  | Lit lo, Lit hi when hi > lo && hi - lo <= max_enumerated_members ->
      let at v x = fold (subst_idx [ (fn.Qec_ast.fbinder, Lit v) ] x) in
      let seen = Hashtbl.create 64 in
      (try
         Some (List.init (hi - lo) (fun i ->
           let v = lo + i in
           match at v fn.Qec_ast.ffactor.Qec_ast.patch, at v fn.Qec_ast.ffactor.Qec_ast.logical with
           | Lit b, Lit j when not (Hashtbl.mem seen (b, j)) -> Hashtbl.replace seen (b, j) (); (v, b, j)
           | _ -> raise Exit))
       with Exit | Gexpr.Refused _ -> None)
  | _ -> None
(* the members of each label as runs (label, first index, index step, first block, block step > 0, count):
   member t of a run has index v0 + dv t and block b0 + db t.  A run is read from its least block upwards, so
   the data and the cat qubits of its trips rise with t and only the index may fall. *)
let label_runs (members : (int * int * int) list) : (int * int * int * int * int * int) list =
  let labels = List.sort_uniq compare (List.map (fun (_, _, j) -> j) members) in
  List.concat_map (fun j ->
    let ms = List.sort (fun (_, a) (_, b) -> compare a b)
        (List.filter_map (fun (v, b, l) -> if l = j then Some (v, b) else None) members) in
    let rec go acc cur = function
      | [] -> List.rev (match cur with None -> acc | Some r -> r :: acc)
      | (v, b) :: rest ->
          (match cur with
           | None -> go acc (Some (j, v, 0, b, 0, 1)) rest
           | Some (_, v0, _, b0, _, 1) -> go acc (Some (j, v0, v - v0, b0, b - b0, 2)) rest
           | Some (_, v0, dv, b0, db, n) when v = v0 + dv * n && b = b0 + db * n -> go acc (Some (j, v0, dv, b0, db, n + 1)) rest
           | Some r -> go (r :: acc) (Some (j, v, 0, b, 0, 1)) rest) in
    go [] None ms) labels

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

(* One planar patch: w * w = n, every check of every phase a face of it. *)
let planar_patch (c : Code.block) : bool =
  let n = c.Code.n in
  let w = int_of_float (Float.round (sqrt (float_of_int n))) in
  w >= 1 && w * w = n && Code.faces_of_tiles ~n ~w c.Code.stabs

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
  List.exists (fun w -> Code.faces_of_tiles ~n ~w checks) (widths 1 [])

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

(* Hook-safe ladders (owner decision 2026-11-04; docs/design/STIM_LER_EXPORT.md, "Hook order").  A
   fault on a check's ancilla between two of its gates spreads the check's Pauli onto the data
   qubits the ladder has still to reach (a hook).  After two gates of a weight-4 face that is a
   pair of data qubits, and when the pair lies along a logical of the same Pauli, hooks build that
   logical from half as many faults: the d = 27 rounds compiled in declared order measured 14
   against Z̄ (Stim's shortest graph-like error), their Z checks laddering one row's two sites
   last while Z̄ runs along a row.  A face's ladder therefore takes last two sites that lie across
   its Pauli's logical: one column when that logical runs along a row of the tile, one row when it
   runs along a column (the N and Z orders of a surface patch).
   Read from the declaration alone, as `Code.faces_of_tiles` reads tiles: the tile width is one whose
   faces the checks are, and the direction is where the code's declared logicals of the check's
   Pauli meet a tile, in two or more sites of one row or of one column.  A check that is not a
   weight-4 face, has mixed letters or a sign, or whose Pauli's logicals run in no single
   direction keeps its declared order.  The gates of one check commute, so the order changes no
   measured operator: C2 and L1 compare each check's simulated outcome and are unchanged. *)

(* [checks] in hook-safe ladder order, each with whether its order was set here *)
let hook_safe (code : Code.block) (checks : Code.oper list) : (Code.oper * bool) list =
  match Code.face_width code.Code.n checks with
  | None -> List.map (fun h -> (h, false)) checks
  | Some w ->
      let dir = function
        | Code.PX -> Code.logical_direction code ~w Code.PX
        | Code.PZ -> Code.logical_direction code ~w Code.PZ
        | _ -> None in
      let dx = dir Code.PX and dz = dir Code.PZ in
      List.map (fun (h : Code.oper) ->
        let d = match Code.uniform_kind h with Some Code.PX -> dx | Some Code.PZ -> dz | _ -> None in
        match d, Code.uniform_kind h with
        | Some d, Some p when (not h.Code.negative) && List.length h.Code.sites = 4 ->
            let supp = List.sort compare (Code.support h) in
            let base = List.hd supp / (w * w) * (w * w) in
            let r x = (x - base) / w and c x = (x - base) mod w in
            (* first the two sites of one column (logical along a row) or of one row *)
            let key x = if d = `Row then (c x, r x) else (r x, c x) in
            let ordered = List.sort (fun a b -> compare (key a) (key b)) supp in
            ({ h with Code.sites = List.map (fun i -> (i, p)) ordered }, true)
        | _ -> (h, false)) checks

(* [split j]: the number of leading gates of check j's ladder that run before the rest (its
   hook-safe first pair), or None when its gates may run in any order; either part of a split
   ladder may go first, and the one that finishes sooner does.  The constraint costs steps: a
   round is its checks one after another, so on a data qubit the gates of one Pauli wait for the
   other's, and with every ladder split one step more (GE2021's machine, d = 27: 1,125 ns instead
   of 1,075 ns; d = 5 unchanged, d = 7 25 ns).  Neither a uniform choice per Pauli (the textbook
   schedules) nor reordering the last checks first removed it; the textbook four-step round
   interleaves X and Z checks in no order of the checks, which C2 and L1 refuse. *)
let layer_ladders ?(split : int -> int option = fun _ -> None) (stabs : Code.oper array) (orders : int list list)
    (ladder : int -> (int * char * prog) list) : int list * (int * int * prog) list =
  let run order =
    let occupied = Hashtbl.create 4096 and last = Hashtbl.create 4096 in
    let placed = ref [] and depth = ref 0 in
    List.iter (fun j ->
      let lb (q, c, _) = List.fold_left (fun m c' ->
        if c' = c then m else max m (Option.value ~default:0 (Hashtbl.find_opt last (q, c')))) 0 [ 'X'; 'Y'; 'Z' ] in
      let all = ladder j in
      (* the steps a group order gets: each group after the one before, each gate at the least step
         its data qubit and the check's ancilla have free (the gates of one check have distinct data
         qubits, so only the ancilla's steps are tracked here) *)
      let steps groups =
        let taken = Hashtbl.create 8 in
        List.rev (snd (List.fold_left (fun (floor, acc) group ->
          let gates = List.stable_sort (fun a b -> compare (lb a) (lb b)) group in
          List.fold_left (fun (top, acc) ((q, _, _) as g) ->
            let rec free t = if Hashtbl.mem taken t || Hashtbl.mem occupied (q, t) then free (t + 1) else t in
            let t = free (max (lb g) floor + 1) in
            Hashtbl.replace taken t ();
            (max top t, (t, g) :: acc)) (floor, acc) gates) (0, []) groups)) in
      let finish l = List.fold_left (fun m (t, _) -> max m t) 0 l in
      (* a hook-safe ladder keeps its two pairs apart; either pair may go first *)
      let chosen = match split j with
        | Some k ->
            let a = List.filteri (fun i _ -> i < k) all and b = List.filteri (fun i _ -> i >= k) all in
            let first = steps [ a; b ] and second = steps [ b; a ] in
            if finish second < finish first then second else first
        | None -> steps [ all ] in
      List.iter (fun (t, (q, c, op)) ->
        Hashtbl.replace occupied (q, t) ();
        Hashtbl.replace last (q, c) (max t (Option.value ~default:0 (Hashtbl.find_opt last (q, c))));
        depth := max !depth t;
        placed := (t, j, op) :: !placed) chosen) order;
    (!depth, List.rev !placed) in
  let best = ref None in
  List.iter (fun order ->
    let d, placed = run order in
    match !best with
    | Some (d', _, _) when d' <= d -> ()
    | _ -> best := Some (d, order, placed)) orders;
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
  let safe = Array.of_list (hook_safe code checks) in
  let stabs = Array.map fst safe in
  let split j = if snd safe.(j) then Some 2 else None in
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
      let horder, placed = layer_ladders ~split stabs candidates ladder in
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
      let order, placed = layer_ladders ~split stabs candidates ladder in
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

(* `extractors`: the three statements of a family merge measured by its code's canonical extractor (the section
   "the canonical extractor" below sets them): the merge, when the option takes it; its extraction; its split *)
let extractor_merge : (env -> Qec_ast.ltarget -> Qec_ast.merged_blk -> prog option) ref = ref (fun _ _ _ -> None)
let extractor_extract : (env -> idx -> Qec_ast.extract_site -> prog option) ref = ref (fun _ _ _ -> None)
let extractor_split : (env -> string option -> prog) ref = ref (fun _ _ -> Skip)

let expand_merge (e : env) (tgt : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : prog =
  if tgt = [] then refuse "canonical surgery requires a nonempty Pauli product";
  match !extractor_merge e tgt m with
  | Some p -> p
  | None ->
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
                 ; target = tgt; mname = Some m.mname; fan = m.Qec_ast.mfan; more_helpers = []; lattice = None };
  (* cat checks: a family merge whose fixed factors name literal representatives *)
  let cat = match m.Qec_ast.mfan with
    | Some fn when !cat_checks && List.for_all (fun (_, _, sym) -> sym = None) reps
                   && (let _, j, _ = member fn fn.Qec_ast.flo in j <> None) && members_injective ~unit_name:e.unit_name fn -> Some fn
    | _ -> None in
  (* `cat-labels`: a family the cat above does not take, its members literal blocks and labels *)
  let labelled = match m.Qec_ast.mfan with
    | Some fn when !cat_labels && !cat_checks && !seam_layer && cat = None && e.families = None
                   && not (is_port fn.Qec_ast.ffactor)
                   (* members selected by source cells (`mask=input`): each runs under its guard *)
                   && fn.Qec_ast.finput && fn.Qec_ast.frec = None
                   && List.for_all (fun (_, _, sym) -> sym = None) reps ->
        Option.map (fun ms -> (fn, label_runs ms)) (labelled_members fn)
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
  let labelled_weight (fn : Qec_ast.fan) runs =
    let code = factor_code e fn.Qec_ast.ffactor in
    List.fold_left (fun w (j, _, _, _, _, _) ->
      max w (List.length (factor_row code fn.Qec_ast.ffactor.Qec_ast.lkind j).Code.sites)) 1 runs in
  (* `cat-labels`: the rounds of a family of labelled members, `first` counting the members before a run *)
  let labelled_loop ?(plant = 0) (fn : Qec_ast.fan) runs : prog * prog =
    (* a member's cat qubits: as many as the heaviest row among the labels has sites *)
    let ms = labelled_weight fn runs in
    let count = List.fold_left (fun c (_, _, _, _, _, n) -> c + n) 0 runs in
    let mm = max 1 nfixed + count * ms in
    let run kq first (j, v0, dv, b0, db, n) =
      let t = fresh e "rv_fan" in
      let lin c d = if n = 1 then Lit c else if d >= 0 then fold (Add (Lit c, Mul (Lit d, Var t)))
        else fold (Sub (Lit c, Mul (Lit (- d), Var t))) in
      let planted = first + n = count in
      let f = { fn.Qec_ast.ffactor with Qec_ast.patch = lin (if plant = 2 && planted then b0 + 1 else b0) db; logical = Lit j } in
      let gates, negative = spread_gates f j in
      let gates = if plant = 1 && planted then List.tl gates else gates in
      let from i = fold (Add (Lit (max 0 (nfixed - 1) + first * ms + i),
                              if n = 1 then Lit 0 else Mul (Lit ms, Var t))) in
      let body = member_present e fn (lin v0 dv)
          (seq_all (List.mapi (fun i (g, q) -> Op (G2 (g, kq (from i), q))) gates
                    @ (if negative && gates <> [] then [ Op (G1 ("Z", kq (from 0))) ] else []))) in
      if n = 1 then body else begin
        (* the trips of a run are on different blocks *)
        Hashtbl.replace family_binders t ();
        For (t, Lit 0, Lit n, body)
      end in
    cat_loop ~m:(Lit mm) ~layers:(Lit (ceil_log2 mm)) spread_root
      (fun kq ->
         let _, loops = List.fold_left (fun (first, acc) ((_, _, _, _, _, n) as r) ->
             (first + n, run kq first r :: acc)) (0, []) runs in
         seq (spread_fixed kq) (seq_all (List.rev loops))) in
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
    | None, _ when labelled <> None -> let fn, runs = Option.get labelled in labelled_loop ~plant:(labelled_plant ()) fn runs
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
    let cert_loop = match (if labelled <> None then m.Qec_ast.mfan else cat), rep_member with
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
    (* `cat-labels`: what C2 simulates of the family *)
    let sim = match labelled with
      | None -> None
      | Some (fn, runs) ->
          let count = List.fold_left (fun c (_, _, _, _, _, n) -> c + n) 0 runs in
          let cap = max 4 (labelled_sim_cells () / labelled_weight fn runs) in
          if count <= cap then Some (fn, seq loop tail) else
          (match fold fn.Qec_ast.flo with
           | Lit lo ->
               let first = { fn with Qec_ast.fhi = Lit (lo + cap) } in
               Option.map (fun ms -> let a, b = labelled_loop first (label_runs ms) in (first, seq a b)) (labelled_members first)
           | _ -> None) in
    let all = List.map (fun (f, j, _) -> (f, j)) reps @ rep_member in
    merge_certs := { mc_unit = e.unit_name; mc_rounds = r; mc_loop = cert_loop; mc_helper = helper
                   ; mc_factors = List.map (fun (f, j) -> (f.Qec_ast.patch, f, j)) all
                   ; mc_sites = List.map (fun (f, j) -> factor_sites e f j) all
                   ; mc_parity = (s, m.mout.lo); mc_commuting = m.mcommuting
                   ; mc_emitted = seq loop tail; mc_fan = m.Qec_ast.mfan; mc_sim = sim; mc_fixed = List.length reps
                   ; mc_dispatched = dispatched || rep_member <> []
                   ; mc_parametric = (dispatched && not separable) || rep_member <> []
                   ; mc_multi = (if e.families = None then None else
                       Some { mcodes = List.map (fun (f, _) -> factor_code e f) all
                            ; mbases = List.map (fun (f, _) ->
                                if is_port f then Lit 0 else family_address e f) all })
                   ; mc_build = String.concat "" (List.map (fun ((_, _, sym) as rp) ->
                         if sym <> None then "s" else if fanned rp then "t" else "l") reps)
                       ^ (match cat, fixed_cat with
                          | None, _ when labelled <> None -> "+cat+labels"
                          | None, None -> "" | _ -> "+cat") } :: !merge_certs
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
     + floor((a - b)/k) + 1 for a >= b; a < b is covered by the first).  A width that folded to a
     literal (a copy of the gadget with the family's size pinned): PHI = y/k + c, and
     x1 <= y + (c - 1) k gives pmax <= y/k + (c - 1) = PHI - 1 (floor(a/k) <= floor(b/k)
     + ceil((a - b)/k) for a >= b) *)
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
        && (match xs with
            | [ x ] -> geq (Add (y, x)) x1
            | [] -> geq (Add (y, Lit ((c - 1) * k))) x1
            | _ -> false)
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
  match !extractor_extract e rounds st with
  | Some p -> p
  | None ->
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
  seq (seq_all (List.concat_map (fun helper ->
      let r = fresh e "o" in
      [ IDef (r, Lit 1, Rec); Op (Meas (Sys_ast.BZ, helper, BI (r, Lit 0, Lit 1))) ]) (s.helper :: s.more_helpers)))
    (!extractor_split e s.mname)

(* A destructive logical readout measures the whole block (owner decision 2026-11-04;
   docs/design/STIM_LER_EXPORT.md, "What to simulate").  The logical's support goes to the declared
   band, as before, and every other qubit of the block, in the same basis, to an invented band.
   Reading the support alone left a readout error on one of its d qubits invisible: the d outcomes
   decide the logical, and nothing else of the block was measured to check them (GE2021's merge CNOT
   reads its logical ancilla's Z this way: circuit distance 1).  With every qubit read, the parities of
   the checks of the readout's type are rebuilt from the data and compared with the last round.
   Each run of consecutive qubits is one loop, not one measurement per qubit: the same operations,
   bits and order, but a block of hundreds of qubits read inside a loop body would otherwise push
   that body past the pipeliner's item cap (Sysc_schedule.pipeline), and its trips stop overlapping. *)
let rest_of_block (e : env) (f : Qec_ast.lfactor) (code : Code.block) (basis : Sys_ast.basis) (supp : int list) : prog list =
  let others = List.filter (fun q -> not (List.mem q supp)) (List.init code.Code.n Fun.id) in
  (* (first qubit, its position among the others, length), in order *)
  let runs = List.rev (snd (List.fold_left (fun (i, acc) q -> match acc with
      | (q0, i0, len) :: rest when q = q0 + len -> (i + 1, (q0, i0, len + 1) :: rest)
      | _ -> (i + 1, (q, i, 1) :: acc)) (0, []) others)) in
  if others = [] then []
  else
    let r = fresh e "o" in
    IDef (r, Lit (List.length others), Rec)
    :: List.map (fun (q0, i0, len) ->
        if len = 1 then Op (Meas (basis, block_qubit e f q0, BI (r, Lit i0, Lit 1)))
        else
          let v = fresh e "rv_rest" in
          For (v, Lit 0, Lit len,
               Op (Meas (basis, block_qubit_at e f (Add (Lit q0, Var v)), BI (r, fold (Add (Lit i0, Var v)), Lit 1)))))
      runs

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
  seq_all (reads @ rest_of_block e f code basis supp @ tail)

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
  (* every qubit of the block turns with the readout's basis, as every qubit is read *)
  let flip = if basis_a = basis_b then Skip
    else Guard ([ sel_band e s ], seq_all (List.init e.code.Code.n (fun q -> Op (G1 ("H", block_qubit e fa q))))) in
  let reads f supp (b : Qec_ast.band) =
    List.mapi (fun i q -> Op (Meas (basis_b, block_qubit e f q, BQ (Rec, fold (Add (b.lo, Lit i)), Lit 1)))) supp in
  let decode (b : Qec_ast.band) = Op (Decode (Lit 1, [ BQ (Rec, b.lo, width_of b) ], None)) in
  seq_all ([ Op (Frame ([ sel_band e s ], [])); flip ] @ reads fa sa ba @ reads fb sb bb
           @ rest_of_block e fa e.code basis_b union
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
(* `coverLayer<K>__<Code>(sel, cw, dbase)`: alternative j lays the block at `cw` over row K[j] of
   the block at `dbase`: with q_0 < q_1 < .. the row's sites, one CNOT between covering qubit
   `cw + i` and `dbase + q_i`, the cover the control for K = X and the target for K = Z.  The
   formals follow the fan helper's: `cw` is the covering block's base, a band of
   `fan_widths` qubits (the heaviest row's) to the header and contract derivations. *)
let cover_name ?tag kind = cover_prefix ^ kind_name kind ^ tag_suffix tag
let cover_sites (code : Code.block) (kind : Qppm_ast.pkind) (j : int) : int list =
  List.sort compare (Code.support (factor_row code kind j))
let cover_helper (code : Code.block) (kind : Qppm_ast.pkind) : unit_ =
  { uname = cover_name ?tag:(code_tag code) kind
  ; uformals = [ "sel"; "cw"; "dbase" ]
  ; ubody = Cases (Var "sel", List.init code.Code.k (fun j ->
      (j, seq_all (List.mapi (fun i q ->
           let c = QP (fold (Add (Var "cw", Lit i))) and d = helper_block ~port:false q in
           if kind = Qppm_ast.X then shared_g2 "CNOT" c d else shared_g2 "CNOT" d c) (cover_sites code kind j)))))
  ; uprogram = false }

(* the group of a covering block and its statement, for `cover-overlap` ([cover_groups]) *)
let note_cover (e : env) (cover : Qec_ast.lfactor) (s : Qec_ast.stmt) : unit =
  let group = if is_port cover then Some (fst (port_of e cover.Qec_ast.patch)) else None in
  cover_groups := (e.unit_name, group, String.concat " " (Qec_print.stmt_lines e.data_family s)) :: !cover_groups

(* `transversal CX F[e] X[G[b][j]] ..` and `transversal CX Z[G[b][j]] .. F[e]`
   (docs/design/COVER_ACCESS_PROPOSAL.md): the certified pairs of `Sysc_transversal.realise_cover`,
   one CNOT a pair, the cover the control for X rows and the target for Z rows.  The pairs touch
   distinct qubits, so the layer is one moment; P4 puts its route before it.  One row whose index
   is not a number in this unit calls the row's alternative of `coverLayer<K>`, every alternative
   certified for the cover's code. *)
let expand_cover (e : env) (gate : string) (cover : Qec_ast.lfactor) (letter : Qppm_ast.pkind)
    (rows : Qec_ast.ltarget) : prog =
  if gate <> "CX" then refuse "a block and logical rows take `transversal CX`, not `transversal %s`" gate;
  let first = List.hd rows in
  if List.exists (fun (r : Qec_ast.lfactor) ->
      r.Qec_ast.lfam <> first.Qec_ast.lfam || not (lit_eq r.Qec_ast.patch first.Qec_ast.patch)) rows then
    refuse "%s: the logical rows a block is laid over lie on one block" e.unit_name;
  if List.exists (fun (r : Qec_ast.lfactor) -> r.Qec_ast.lsel <> None) rows then
    refuse "%s: a block laid over record-selected rows is not lowered yet" e.unit_name;
  if cover.Qec_ast.lfam = first.Qec_ast.lfam && lit_eq cover.Qec_ast.patch first.Qec_ast.patch then
    refuse "%s: a block cannot be laid over its own rows" e.unit_name;
  let pauli = match letter with Qppm_ast.X -> Code.PX | _ -> Code.PZ in
  let ccode = factor_code e cover and dcode = factor_code e first in
  note_cover e cover (Qec_ast.Transversal { tgate = gate; tblocks = Qec_ast.cover_operands cover letter rows });
  match rows, List.map (fun (r : Qec_ast.lfactor) -> fold r.Qec_ast.logical) rows with
  | [ row ], [ label ] when (match label with Lit _ -> false | _ -> true) ->
      if is_port row then refuse "%s: a block laid over a row of an encoded ancilla block, the row %s not a number here"
          e.unit_name (pp label);
      (* every alternative is certified for this cover's code, and is the helper's arm *)
      for j = 0 to dcode.Code.k - 1 do
        match Sysc_transversal.realise_cover ccode dcode pauli [ j ] with
        | Error m -> refuse "%s: row %d: %s" e.unit_name j m
        | Ok pairs ->
            if pairs <> List.mapi (fun i q -> (i, q)) (cover_sites dcode letter j) then
              refuse "%s: row %d: the certified pairs are not the row's sites in order" e.unit_name j
      done;
      let name = cover_name ?tag:(code_tag dcode) letter in
      need_helper (lazy (cover_helper dcode letter)) name;
      let width = Option.value ~default:0 (Sysc_transversal.heaviest_row dcode pauli) in
      Hashtbl.replace fan_widths name width;
      Call (name, [ label; block_base e cover; block_base e row ])
  | _, labels ->
      let labels = List.map (function
          | Lit l -> l
          | x -> refuse "%s: a block laid over several rows, the row %s not a number here, is not lowered"
                   e.unit_name (pp x)) labels in
      match Sysc_transversal.realise_cover ccode dcode pauli labels with
      | Error m -> refuse "%s: %s" e.unit_name m
      | Ok pairs ->
          seq_all (List.map (fun (i, site) ->
              let c = block_qubit e cover i and d = block_qubit e first site in
              if letter = Qppm_ast.X then Op (G2 ("CNOT", c, d)) else Op (G2 ("CNOT", d, c))) pairs)

(* `transversal CX F[e] PROD v from lo to hi if mask . X[G[b][j]]` (COVER_ACCESS_PROPOSAL, D): the
   block F[e] laid over the union of the family's rows, the pairs those of
   `Sysc_transversal.realise_cover_union` (covering qubit i with the i-th qubit of the union, every
   row certified through its own pairs).  The CNOT of a pair runs when an odd number of the rows
   with mask 1 hold its data qubit: a `case` on the parity of those rows' masks, its one arm the
   gate.  The pairs touch distinct qubits; a `case` is a barrier of the scheduler unless
   `pack-loops` and `case-windows` place it as an item, and the layer is then one moment. *)
let expand_cover_fan (e : env) (gate : string) (cover : Qec_ast.lfactor) (fn : Qec_ast.fan) : prog =
  if gate <> "CX" then refuse "a block and a family of logical rows take `transversal CX`, not `transversal %s`" gate;
  let first, labels = match Qec_ast.fan_rows fn with
    | Some rows -> rows
    | None -> refuse "%s: a block is laid over a family of X rows of one block, its bounds, its block and every row \
                      numbers here and no row twice, under a parameter mask" e.unit_name in
  if is_port first then refuse "%s: a block laid over a family of rows of an encoded ancilla block" e.unit_name;
  if cover.Qec_ast.lfam = first.Qec_ast.lfam && lit_eq cover.Qec_ast.patch first.Qec_ast.patch then
    refuse "%s: a block cannot be laid over its own rows" e.unit_name;
  let ccode = factor_code e cover and dcode = factor_code e first in
  note_cover e cover (Qec_ast.TransversalFan { ugate = gate; ucover = cover; ufan = fn });
  match Sysc_transversal.realise_cover_union ccode dcode Code.PX labels with
  | Error m -> refuse "%s: transversal CX between a block of `%s` and a family of logical X rows of `%s`: %s"
                 e.unit_name ccode.Code.name dcode.Code.name m
  | Ok pairs ->
      let lo = match fold fn.Qec_ast.flo with Lit lo -> lo | _ -> 0 in
      (* the masks of the rows that hold each data qubit of the union *)
      let holders : (int, idx list) Hashtbl.t = Hashtbl.create 256 in
      List.iteri (fun k label ->
          let mask = fold (subst_idx [ (fn.Qec_ast.fbinder, Lit (lo + k)) ] fn.Qec_ast.fmask) in
          List.iter (fun q -> Hashtbl.replace holders q (mask :: Option.value ~default:[] (Hashtbl.find_opt holders q)))
            (cover_sites dcode Qppm_ast.X label)) labels;
      seq_all (List.map (fun (i, q) ->
          let present = match List.rev (Option.value ~default:[] (Hashtbl.find_opt holders q)) with
            | [] -> Lit 0
            | [ m ] -> m
            | m :: ms -> Mod (List.fold_left (fun a b -> Add (a, b)) m ms, Lit 2) in
          let gate = Op (G2 ("CNOT", block_qubit e cover i, block_qubit e first q)) in
          match fold present with
          | Lit 0 -> Skip
          | Lit 1 -> gate
          | p -> Cases (p, [ (1, gate) ])) pairs)

let expand_transversal (e : env) (gate : string) (blocks : Qec_ast.ltarget) : prog =
  match Qec_ast.transversal_form blocks with
  | Qec_ast.TCover { cover; letter; rows } -> expand_cover e gate cover letter rows
  | Qec_ast.TBlocks _ ->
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
  (* a fresh block of the file's code, or of a declared one (`LogicalAncilla@CODE`) *)
  let typed = match dst with Qec_ast.PFreshOf (code, _) -> Some (code_of_family e (Qec_ast.lanc_of code)) | _ -> None in
  let code = Option.value typed ~default:e.code in
  let n = code.Code.n in
  match dst with
  | Qec_ast.PFresh b | Qec_ast.PFreshOf (_, b) ->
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
       | Qec_ast.PSYPlus when typed <> None ->
           refuse "|Y+> is delivered on a block of the file's code, not of `LogicalAncilla@%s`" code.Code.name
       | Qec_ast.PSYPlus -> request_state e 3 ~out_q:n g (fun i -> fold (Add (off, Lit i)))
       | _ when !prep_before_merge -> layer
       | _ -> seq layer (reencode ?code:typed e ~port:true base))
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
        let width len = if !frame_widths then (match fold len with Lit w -> Some w | _ -> None) else None in
        let shape = List.map (function
          | BQ (Syn, _, len) -> (match width len with Some w -> RSynW w | None -> RSyn)
          | BQ (Rec, _, len) -> (match width len with Some w -> RRecW w | None -> RRec)
          | BS (r, _) -> RSrc r
          | b -> refuse "a frame with a symbolic logical index reads %s, which has no helper form"
                   (band_pretty b)) reads in
        let args = List.concat_map (function
          | BQ (k, lo, len) when width len <> None -> [ fold (Add (qframe e k, lo)) ]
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
  ; ws_masks : idx array               (* a window of products under selectors: per bridge site, the record of
                                          the product whose two factors that bridge joins (its address, or the
                                          index of its cell of the source register); else empty *)
  ; ws_source : Qppm_ast.creg option   (* the source register the selectors are cells of; None: record bits *)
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
(* a round unit of products under selectors: its rows whose gates are each under a record, with that record.
   C2 checks the rows with every such row measured, with none, and at four draws
   (Sysc_templates.check_masked_window) *)
let window_unit_guards : (string, (int * band) list) Hashtbl.t = Hashtbl.create 4
(* the record bands a round unit names through its formals (an extractor's vertex and flux rows' outcomes at
   `xbase` and its guards' cells at `gbase`; the records `gq<j>` of a window's products under selectors), for
   its extent (Sysc.compile) *)
let extractor_unit_records : (string, (string * int) list) Hashtbl.t = Hashtbl.create 4

(* Form B' (design 3.5, revision 3): one round unit per slot SHAPE, shared by every slot and window
   of that shape: the part, whether its block is an encoded ancilla (port), and the pattern of its
   bridge sites (which new checks carry which local bridge id).  Formals: `dbase` its block,
   `pbase` its part ancilla, `cbase` its rows' outcomes (absolute syndrome), `wtop` the end of the
   window band, `bq<j>` bridge site j.  A unit is checked once (row commutation, C2), however many
   slots call it. *)
type window_unit =
  { wu_rows : int; wu_n : int; wu_pancilla : int; wu_bridges : int; wu_port : bool
  ; wu_bqbase : int array option             (* a slot of a thickened window (hundreds of bridge qubits): its
                                                bridge sites are named by one formal `bqbase` and these offsets
                                                (increasing from 0), not by a formal per site *)
  ; mutable wu_more : int                    (* a lattice unit's qubits in its homes after the first (a pair's
                                                second block): in its footprint, not in the facts on `dbase` *)
  ; mutable wu_bands : (string * int) list   (* a lattice unit's bands in row order (its own checks at
                                                `cbase`, faces at `cbase2`; a pair's B at `cbaseB`); []:
                                                every row at `cbase` *)
  ; mutable wu_facts : (string * string * idx) list
  ; mutable wu_optional : (string * string * idx) list }
    (* frame facts `a >= b + k` P6 and C6 read (Sysc_schedule.frame_facts), each proved at every
       call after P5 (Sysc.compile): the frame above the window band (and above a port block), the
       part ancilla and the bridge sites inside the band; a port block and the band in the order
       every call places them.  [wu_optional]: facts kept only where every call establishes them
       (otherwise left out: slower, never unsound) *)
let window_units : (string, window_unit) Hashtbl.t = Hashtbl.create 4
let window_unit_qubits n = match Hashtbl.find_opt window_units n with
  | Some u -> Some (u.wu_n + u.wu_more + u.wu_pancilla + u.wu_bridges + u.wu_rows) | None -> None
let is_window_unit n = Hashtbl.mem window_units n
let bq_formal j = "bq" ^ string_of_int j
let gq_formal j = "gq" ^ string_of_int j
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
let register_window_unit ?bqbase (e : env) wname (part : Qec_ast.surgery_part)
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
             { wu_rows = nrows; wu_n = n; wu_more = 0; wu_pancilla = part.Qec_ast.pancilla; wu_bridges = nb; wu_port = port; wu_bqbase = bqbase; wu_bands = []
             ; wu_facts = []; wu_optional = [] })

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
  let template = match products with (f :: _) :: _ -> { f with Qec_ast.lsel = None } | _ -> refuse "%s: window `%s` measures no product" e.unit_name wname in
  (* Products under selectors (`Z[..]^c[..]`, one record bit on every factor of a product): the product is
     measured when its record is 1 and left out when it is 0.  Left out, the new checks at the information
     vertices of its factors are not measured (Qec_surgery_certificate A-T7): in the round units their gates
     run under the record.  Such a vertex is the one a bridge of the product joins, so a unit takes one record
     per bridge site.  Every product of the window is then under a selector, and the window is unthickened. *)
  let selector (t : Qec_ast.ltarget) = match t with
    | { Qec_ast.lsel = Some sel; _ } :: rest ->
        if List.exists (fun (g : Qec_ast.lfactor) -> g.Qec_ast.lsel <> Some sel) rest then
          refuse "%s: window `%s`: a product with factors under different selectors" e.unit_name wname;
        (match sel with
         | Qec_ast.SelBits (Qec_ast.CRec, b, _) when lit_eq (width_of b) (Lit 1) -> Some (`Rec (fold (Add (qframe e Rec, b.Qec_ast.lo))))
         | Qec_ast.SelSrc (r, i) -> Some (`Src (r, fold i))
         | _ -> refuse "%s: window `%s`: a product's selector is not one record bit or one cell of the source register" e.unit_name wname)
    | t -> if List.exists (fun (g : Qec_ast.lfactor) -> g.Qec_ast.lsel <> None) t then
          refuse "%s: window `%s`: a product with factors under different selectors" e.unit_name wname;
        None in
  let selectors = List.map selector products in
  let masked = List.exists Option.is_some selectors in
  if masked && List.exists Option.is_none selectors then
    refuse "%s: window `%s`: products under selectors beside products under none" e.unit_name wname;
  (* the selectors of a window are all record bits, or all cells of one source register: a round unit's formal
     `gq<j>` is then a record's address (unit `.._m`) or a cell's index (unit `.._ms<register>`) *)
  let source = List.find_map (function Some (`Src (r, _)) -> Some r | _ -> None) selectors in
  if masked && List.exists (function Some (`Rec _) -> source <> None | Some (`Src (r, _)) -> Some r <> source | None -> false) selectors then
    refuse "%s: window `%s`: products under record bits beside products under source cells" e.unit_name wname;
  let selectors = List.map (Option.map (function `Rec a -> a | `Src (_, i) -> i)) selectors in
  let mark = match source with
    | _ when not masked -> ""
    | None -> "_m"
    | Some r -> "_ms" ^ Qppm_ast.creg_pretty r in
  if masked && List.exists (function Qec_ast.SrFlux _ -> true | _ -> false) s.Qec_ast.srows then
    refuse "%s: window `%s`: products under selectors in a thickened window" e.unit_name wname;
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
      (* a system with flux rows (a thickened window): the slot's bridges in increasing order, so that a slot
         whose bridges are one run of the window's takes them by one base *)
      let thick = List.exists (function Qec_ast.SrFlux _ -> true | _ -> false) s.Qec_ast.srows in
      if thick then begin
        let mine = Hashtbl.create 64 in
        List.iter (function
            | Qec_ast.SrBridge (b, l) -> if List.exists (fun (sl', _) -> sl' = sl) l then Hashtbl.replace mine b ()
            | Qec_ast.SrFlux (o, _, bs) when o = sl -> List.iter (fun b -> Hashtbl.replace mine b ()) bs
            | _ -> ()) s.Qec_ast.srows;
        bsites := List.mapi (fun j b -> (b, j)) (List.sort compare (Hashtbl.fold (fun b () acc -> b :: acc) mine []))
      end;
      let local_tbl = Hashtbl.create 64 in
      List.iter (fun (b, j) -> Hashtbl.replace local_tbl b j) !bsites;
      let local b = match Hashtbl.find_opt local_tbl b with
        | Some j -> j | None -> let j = List.length !bsites in bsites := !bsites @ [ (b, j) ]; Hashtbl.replace local_tbl b j; j in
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
      (* the part's flux rows (Z on part ancilla alone), after its new checks: indices of new checks are kept;
         then the system's flux rows of this slot (Z on its part ancilla and on bridge qubits) *)
      let sys_flux = List.filter_map (function
          | Qec_ast.SrFlux (o, ancs, bs) when o = sl ->
              Some { Code.negative = false
                   ; sites = sorted (List.map (fun k -> (anc k, Code.PZ)) ancs @ List.map (fun b -> (bsite (local b), Code.PZ)) bs) }
          | _ -> None) s.Qec_ast.srows in
      let news = news @ List.filter_map (function
          | Qec_ast.PrFlux ks -> Some { Code.negative = false; sites = sorted (List.map (fun k -> (anc k, Code.PZ)) ks) }
          | _ -> None) part.Qec_ast.prows @ sys_flux in
      (* the slot's rows are the shared base then its news; no copy of the base per slot (a window of 4,440 LP24
         slots held 17M copied rows) *)
      let nrows = Array.length base + List.length news in
      let port = is_port f in
      let shape = String.concat "" (List.filter_map (fun (i, js) ->
          if js = [] then None else Some (Printf.sprintf "_n%db%s" i (String.concat "b" (List.map string_of_int js)))) pattern) in
      (* with system flux rows the unit's rows depend on them too, and a thickened slot's bridge pattern is long:
         the shape is named by a digest of the pattern and of those rows in the slot's local bridge ids *)
      let shape = if sys_flux = [] then shape
        else "_s" ^ String.sub (Digest.to_hex (Digest.string (shape ^ "|" ^ String.concat ";" (List.map (fun (h : Code.oper) ->
            String.concat "," (List.map (fun (q, _) -> string_of_int q) h.Code.sites)) sys_flux)
            ^ "|" ^ (match !bsites with [] -> "" | (b0, _) :: _ -> String.concat "," (List.map (fun (b, _) -> string_of_int (b - b0)) !bsites))))) 0 12 in
      let unit = Printf.sprintf "surgeryRound_%s%s%s%s" part.Qec_ast.pname (if port then "_port" else "") shape mark in
      let nb = List.length !bsites in
      (* the record of each bridge site: the selector of the product with a factor on this block whose
         information qubit (where the declared X and Z rows of its label meet) is the data site of the new
         check that holds the bridge site *)
      let masks = if not masked then [||] else begin
          let info l =
            let xs = Code.support (List.nth code.Code.log_x l) in
            match List.filter (fun q -> List.mem q xs) (Code.support (List.nth code.Code.log_z l)) with
            | [ q ] -> q
            | _ -> refuse "%s: window `%s`: the declared X and Z rows of label %d of `%s` do not meet on one qubit" e.unit_name wname l code.Code.name in
          let of_site = Hashtbl.create 64 in
          List.iter2 (fun (t : Qec_ast.ltarget) sel ->
              List.iter (fun (g : Qec_ast.lfactor) ->
                  if g.Qec_ast.lfam = fam && lit_eq g.Qec_ast.patch blk then
                    match fold g.Qec_ast.logical with
                    | Lit l -> Hashtbl.replace of_site (info l) (Option.get sel)
                    | _ -> refuse "%s: window `%s`: a symbolic label under a selector" e.unit_name wname) t) products selectors;
          let m = Array.make nb None in
          List.iter2 (fun (_, site, _) (_, js) ->
              List.iter (fun j ->
                  match Option.bind site (fun (_, q) -> Hashtbl.find_opt of_site q) with
                  | Some r -> m.(j) <- Some r
                  | None -> refuse "%s: window `%s`: a bridge site on a new check that is no information vertex of a product" e.unit_name wname) js)
            (List.filter_map (function Qec_ast.PrNew (neg, site, ancs) -> Some (neg, site, ancs) | _ -> None) part.Qec_ast.prows) pattern;
          Array.map (function Some r -> r | None -> refuse "%s: window `%s`: a bridge site of no new check" e.unit_name wname) m
        end in
      let bqbase = if thick && nb > 0 then (let b0 = fst (List.hd !bsites) in Some (Array.of_list (List.map (fun (b, _) -> b - b0) !bsites))) else None in
      register_window_unit ?bqbase e wname part ~n ~base ~news:(Array.of_list news) ~unit ~nb ~port;
      let x = { ws_part = part; ws_factor = f; ws_n = n; ws_checks = List.length code.Code.stabs
              ; ws_aoff = !aoff; ws_roff = !roff; ws_bsites = Array.of_list (List.map fst !bsites); ws_masks = masks; ws_source = source; ws_unit = unit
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
          else (match u.wu_bqbase with
              | Some off -> QP (fold (Add (Var "bqbase", Lit off.(i - sl.ws_n - u.wu_pancilla))))
              | None -> QP (Var (bq_formal (i - sl.ws_n - u.wu_pancilla)))) in
        let wk = "sw" in
        let rows = List.mapi (fun j (h : Code.oper) ->
            let chunk = check_circuit ~anc:(QG (wk, Lit j)) ~dq:qubit ~out:(BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1)) h in
            (chunk, QG (wk, Lit j), List.map (fun (i, p) -> (qubit i, p)) h.Code.sites, h.Code.negative)) (slot_rows_list sl) in
        (* products under selectors: a new check that holds bridge site j is the information vertex of a factor
           of the product that bridge joins, and each of its gates runs under that product's record `gq<j>` *)
        let masked = Array.length sl.ws_masks > 0 in
        let nbase = Array.length sl.ws_base in
        let guard_of j =
          if not masked || j < nbase then None
          else List.find_map (fun (i, _) ->
              if i >= sl.ws_n + u.wu_pancilla then
                (let g = Var (gq_formal (i - sl.ws_n - u.wu_pancilla)) in
                 Some (match sl.ws_source with Some r -> BS (r, g) | None -> BQ (Rec, g, Lit 1)))
              else None)
              (slot_row sl j).Code.sites in
        let guards = List.filter_map (fun j -> Option.map (fun g -> (j, g)) (guard_of j)) (List.init u.wu_rows Fun.id) in
        if masked && not !layered_windows then refuse "%s: window `%s`: products under selectors need `layered-windows`" e.unit_name wname;
        if guards <> [] then Hashtbl.replace window_unit_guards sl.ws_unit guards;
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
          (* A row under a record: its check qubit is the control of every gate of its ladder (`check_parts`:
             a row with an X or a Y on a site, as a new check with its ancilla is), prepared by one H.  That H
             alone is under the record: without it the check qubit stays |0>, every gate it controls is the
             identity, and its readout is a bit of no row.  The ladders stay in the round's one run. *)
          let prep j = let p, l, _ = parts.(j) in
            match List.assoc_opt j guards, p with
            | None, _ -> p
            | Some g, (Op (G1 ("H", a)) as h) :: rest
              when List.for_all (function Op (G2 (("CNOT" | "CY" | "CZ"), c, _)) -> c = a | _ -> false) l ->
                Guard ([ g ], h) :: rest
            | Some _, _ -> refuse "%s: window `%s`: row %d under a record is not a check qubit in |+> that controls its ladder" e.unit_name wname j in
          let order, placed = layer_ladders hs candidates ladder in
          List.concat_map prep order
          @ List.map (fun (_, _, op) -> op) placed
          @ List.concat_map (fun j -> let _, _, m = parts.(j) in m) order in
        let bqs = if u.wu_bqbase <> None then [ "bqbase" ] else List.init u.wu_bridges bq_formal in
        let gqs = if masked then List.init u.wu_bridges gq_formal else [] in
        if masked && sl.ws_source = None then Hashtbl.replace extractor_unit_records sl.ws_unit (List.map (fun g -> (g, 1)) gqs);
        let bqspan = match u.wu_bqbase with Some off -> off.(Array.length off - 1) + 1 | None -> 0 in
        (* the facts every call must establish inside the band (proved after P5); the frame's facts
           and a port block's order against the band are added there (Sysc.compile) *)
        u.wu_facts <- ("wtop", "pbase", Lit u.wu_pancilla)
                      :: (if u.wu_bqbase <> None then [ ("wtop", "bqbase", Lit bqspan); ("bqbase", "pbase", Lit u.wu_pancilla) ]
                          else List.concat_map (fun q -> [ ("wtop", q, Lit 1); (q, "pbase", Lit u.wu_pancilla) ]) bqs);
        Hashtbl.replace dispatch_units sl.ws_unit
          { uname = sl.ws_unit
          ; uformals = [ "dbase"; "pbase"; "cbase"; "wtop" ] @ bqs @ gqs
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
    @ (if (Hashtbl.find window_units sl.ws_unit).wu_bqbase <> None then [ fold (Add (band, Lit (w.w_parts + sl.ws_bsites.(0)))) ]
       else Array.to_list (Array.map (fun b -> fold (Add (band, Lit (w.w_parts + b)))) sl.ws_bsites))
    @ Array.to_list sl.ws_masks in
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
        (* a record a unit's gates are under is read, not written: no step is asked of it *)
        let cover = u.wu_n :: u.wu_pancilla :: u.wu_rows :: 0
                    :: (match u.wu_bqbase with Some off -> [ off.(Array.length off - 1) + 1 ] | None -> List.init u.wu_bridges (fun _ -> u.wu_bridges))
                    @ List.map (fun _ -> 0) (Array.to_list sl.ws_masks) in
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

(* ---- lattice surgery (`lattice-surgery`; owner decisions 2026-11-04) ----

   A canonical merge of logicals 0 of planar blocks of one code, X or Z, is measured by lattice surgery
   (Seam_surgery, built from the declarations and certified: the rows commute, they measure the product
   and nothing else, the merged code keeps the other logicals, the byproducts are right).  The `.qec` is
   unchanged; this is its lowering.
   - One block or two: the seam strip.  Two of different letters: B is turned by H on every qubit around
     the merge, its code then the Hadamard view of A's (Seam_surgery.hadamard), so the product is of one
     letter.
   - Three or more, or a family (a fan): the bus, w rows deep along every block, one segment a block; a
     factor of the other letter is turned as above; a family's members are the segments after the fixed
     factors', each read or not as its mask says (member_present, member_absent): a member not read is left
     alone, and the bus keeps its own near edge along it.  As in the canonical extraction, a member's slots
     are decoded whether or not it is read (L3's masked slots: decoded, never written); the product reads
     only the slots written.  A mask read at run time (`mask=input`), or explicit maintenance (which would
     maintain the members read with their undeformed checks), keeps the canonical product.  A family is built with [fan_members]
     representative members and certified with every pattern of them read or not; its units are the same
     for every member.
   The ladder or cat of the canonical product spreads one fault along the logical (Stim: circuit distance
   1); these checks are low weight and measured every round (distance d, docs/design/STIM_LER_EXPORT.md,
   "Lattice surgery").
   The rows go to round units as a surgery window's (C2 checks each row's circuit as a window row's,
   Sysc_templates.check_window): each block's own checks (deformed where they meet the ancilla) and its
   faces with the ancilla; on a bus, each segment's faces, the faces past the last segment and a member's
   near edge when it is not read, a bus segment being the block of its units.  The strip or bus qubits a
   unit reaches outside its block are its bridge sites.  For a Z product the ancilla is Hadamard-rotated
   into the windows' convention: prepared |0>, its letters exchanged, read in Z.
   - The merge prepares the ancilla and turns the blocks of the other letter.
   - The extraction runs the merged rounds: the blocks' own rows into the declared syndrome band,
     slot-major as the canonical extraction lays it out (a member's in its slot), the other units' rows
     into an invented band; each round writes its product's parity to the outcome band's even bit and the
     helper's X (|+>: 0) to its odd bit, so the last two bits read the product, as the canonical merge's
     do.
   - The split reads the ancilla in Z, decodes it, reads the helper in Z as the canonical split does, turns
     the blocks back and applies each byproduct (a block's logical of the product's letter: its factor's
     own letter once turned back) on the parity of its line; a member's line is the first block's riser,
     the run along the bus to its segment (a prefix of segment parities) and its own riser. *)
let lattice_surgery = ref false
let lattice_memo : (string, (Seam_surgery.t * Seam_surgery.t option) option) Hashtbl.t = Hashtbl.create 4
(* the round units that measure blocks' own checks (deformed where they meet the ancilla), with whether
   each block is an encoded ancilla: L2 counts a call as a round of each *)
let lattice_block_units : (string, bool list) Hashtbl.t = Hashtbl.create 4
(* every lattice round unit: one layered round, routed as one (P4, `route-rounds`) *)
let lattice_units : (string, unit) Hashtbl.t = Hashtbl.create 4
let is_lattice_unit n = Hashtbl.mem lattice_units n

(* the representative members a family's bus is built and certified with *)
let fan_members = 3

let lattice_factor_ok (f : Qec_ast.lfactor) =
  (f.Qec_ast.lkind = Qppm_ast.X || f.Qec_ast.lkind = Qppm_ast.Z) && fold f.Qec_ast.logical = Lit 0 && f.Qec_ast.lsel = None

(* A member absent from a family merge: the complement of member_present. *)
let member_absent (e : env) (fn : Qec_ast.fan) (at : idx) (body : prog) : prog =
  if fn.Qec_ast.finput then
    match fn.Qec_ast.fsrc with
    | None -> refuse "%s: a `mask=input` family names no source cell" e.unit_name
    | Some base ->
        if body = Skip then Skip
        else GuardNot ([ BS (Qppm_ast.C, fold (Add (base, Sub (at, fn.Qec_ast.flo)))) ], body)
  else when_present e (fold (Sub (Lit 1, subst_idx [ (fn.Qec_ast.fbinder, at) ] fn.Qec_ast.fmask))) body

(* The construction of a merge, when lattice surgery measures it: the construction (a family's with its
   representative members), the same with no member read (a family's near edges), and which fixed factors
   are turned *)
let lattice_of (e : env) (tgt : Qec_ast.ltarget) (m : Qec_ast.merged_blk) =
  if not !lattice_surgery || e.families <> None || tgt = [] then None else
  let fan = m.Qec_ast.mfan in
  let factors = tgt @ (match fan with Some fn -> [ fn.Qec_ast.ffactor ] | None -> []) in
  (* a family whose mask is read at run time keeps the canonical product, and so does one under explicit
     maintenance (it would maintain the members it reads with their undeformed checks) *)
  if not (List.for_all lattice_factor_ok factors)
     || (match fan with Some fn -> fn.Qec_ast.finput || !explicit_maintenance | None -> false) then None else
  let codes = List.map (factor_code e) factors in
  let c0 = List.hd codes in
  (* one code; distinct blocks as far as their patches tell *)
  let keys = List.map (fun f -> (is_port f, pp (fold f.Qec_ast.patch))) tgt in
  if List.exists (fun (c : Code.block) -> c.Code.name <> c0.Code.name) codes
     || List.length (List.sort_uniq compare keys) <> List.length keys then None
  else
    let nfix = List.length tgt in
    let count l = List.length (List.filter (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lkind = l) tgt) in
    (* the product's letter: the members', else the more common one, else the first factor's *)
    let letter = match fan with
      | Some fn -> fn.Qec_ast.ffactor.Qec_ast.lkind
      | None ->
          if count Qppm_ast.X > count Qppm_ast.Z then Qppm_ast.X
          else if count Qppm_ast.Z > count Qppm_ast.X then Qppm_ast.Z else (List.hd tgt).Qec_ast.lkind in
    let turned = Array.of_list (List.map (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lkind <> letter) tgt) in
    let l = if letter = Qppm_ast.Z then Code.PZ else Code.PX in
    let view i = if i < nfix && turned.(i) then Seam_surgery.hadamard c0 else c0 in
    let key = Printf.sprintf "%s/%s/%s/%s" c0.Code.name (Code.pauli_pretty l)
        (String.concat "" (Array.to_list (Array.map (fun b -> if b then "H" else "-") turned)))
        (if fan = None then "" else "fan") in
    let built = match Hashtbl.find_opt lattice_memo key with
      | Some x -> x
      | None ->
          let x = try
              Some (match fan with
                | None when nfix <= 2 ->
                    let t = if nfix = 1 then Seam_surgery.build c0 l else Seam_surgery.build ~b:(view 1) c0 l in
                    Seam_surgery.certify t; (t, None)
                | None -> let t = Seam_surgery.bus (Array.init nfix view) l in Seam_surgery.certify t; (t, None)
                | Some _ ->
                    let k = nfix + fan_members in
                    let codes = Array.init k view in
                    let pattern mask = Seam_surgery.bus codes l
                        ~coupled:(Array.init k (fun i -> i < nfix || mask land (1 lsl (i - nfix)) <> 0)) in
                    for mask = 0 to (1 lsl fan_members) - 1 do Seam_surgery.certify (pattern mask) done;
                    (pattern ((1 lsl fan_members) - 1), Some (pattern 0)))
            with Seam_surgery.Refused _ -> None in
          Hashtbl.replace lattice_memo key x; x in
    Option.map (fun (t, edge) -> (t, edge, turned)) built

(* The round unit of [rows] of [t] (each with whether the product reads it): its block is [home] (merged
   indices in local order), the ancilla qubits it reaches outside them its bridges ([bridges]: the strip's,
   every one), offsets from [seg_first]; registered once by name, as a surgery window's round unit (C2
   checks its rows) *)
let lattice_template (e : env) ~(wname : string) (t : Seam_surgery.t) ~(name : string -> string)
    ~(homes : (int array * bool) list) ~(own : bool) ~(part : int * int) ~(seg_first : int)
    ?(split : int option) ?(bands : (string * int) list option) (rows : (Code.oper * bool) list) : ltemplate =
  let ab = Seam_surgery.anc_base t in
  let o = Seam_surgery.other t.Seam_surgery.letter in
  let prod = List.map snd rows and rows = List.map fst rows in
  let homes = List.filter (fun (h, _) -> h <> [||]) homes in
  let port = match homes with (_, p) :: _ -> p | [] -> false in
  let starts = List.rev (snd (List.fold_left (fun (k, acc) (h, _) -> (k + Array.length h, k :: acc)) (0, []) homes)) in
  let n = List.fold_left (fun k (h, _) -> k + Array.length h) 0 homes and p0, pc = part in
  let n0 = match homes with (h, _) :: _ -> Array.length h | [] -> 0 in
  let local = Hashtbl.create 64 in
  List.iter2 (fun (h, _) s -> Array.iteri (fun j q -> Hashtbl.replace local q (s + j)) h) homes starts;
  for a = 0 to pc - 1 do Hashtbl.replace local (p0 + a) (n + a) done;
  let outside = List.sort_uniq compare (List.concat_map (fun (h : Code.oper) ->
      List.filter (fun q -> not (Hashtbl.mem local q)) (List.map fst h.Code.sites)) rows) in
  if List.exists (fun q -> q < ab) outside then refuse "%s: a lattice round unit reaches another block's data" e.unit_name;
  List.iteri (fun j q -> Hashtbl.replace local q (n + pc + j)) outside;
  let rs = Array.of_list (List.map (fun (h : Code.oper) ->
      { h with Code.sites = List.map (fun (q, p) ->
            (Hashtbl.find local q, if q >= ab && o = Code.PX then Seam_surgery.swap p else p)) h.Code.sites }) rows) in
  let nb = List.length outside and nr = Array.length rs in
  let tprod = List.filter_map (fun (k, p) -> if p then Some k else None) (List.mapi (fun k p -> (k, p)) prod) in
  let row_text (h : Code.oper) =
    String.concat "" (List.map (fun (q, p) -> Printf.sprintf "%s%d" (Code.pauli_pretty p) q) h.Code.sites) in
  let bands = match bands, split with
    | Some b, _ -> b
    | None, Some k -> [ ("cbase", k); ("cbase2", nr - k) ]
    | None, None -> [ ("cbase", nr) ] in
  let shape = match homes, bands with
    | ([] | [ _ ]), [ _ ] -> Printf.sprintf "%d/%d/%d/%b/-" n pc nb port
    | ([] | [ _ ]), [ (_, k); _ ] -> Printf.sprintf "%d/%d/%d/%b/%d" n pc nb port k
    | _ -> Printf.sprintf "%s/%d/%d/%s" (String.concat "," (List.map (fun (h, p) -> Printf.sprintf "%d%b" (Array.length h) p) homes))
             pc nb (String.concat "," (List.map (fun (f, k) -> Printf.sprintf "%s%d" f k) bands)) in
  let unit = name (String.sub (Digest.to_hex (Digest.string (String.concat "|"
      (shape :: List.map row_text (Array.to_list rs))))) 0 8) in
  if not (Hashtbl.mem dispatch_units unit) then begin
    let code = t.Seam_surgery.codes.(0) in
    let wpart = { Qec_ast.pname = unit; pcode = code.Code.name; psites = 0; pancilla = pc; pcokernel = 0; prows = []
                ; pfamily = None } in
    register_window_unit e wname wpart ~n:n0 ~base:rs ~news:[||] ~unit ~nb ~port;
    (* the VM reserves every home's qubits: a pair unit's second block counts in its `qubits` *)
    (match Hashtbl.find_opt window_units unit with Some u -> u.wu_more <- n - n0 | None -> ());
    (* the block at dbase (a pair's second at dbase2), the strip or the unit's bus segment as its part
       ancilla at pbase, the qubits it reaches beyond them as bridges *)
    let qubit i =
      if i < n then begin
        let k = List.length (List.filter (fun s -> s <= i) starts) - 1 in
        let a = fold (Add (Var (if k = 0 then "dbase" else "dbase2"), Lit (i - List.nth starts k))) in
        if snd (List.nth homes k) then QP a else QD a
      end
      else if i < n + pc then QP (fold (Add (Var "pbase", Lit (i - n))))
      else QP (Var (bq_formal (i - n - pc))) in
    let wk = "sw" in
    (* a unit of a block's own checks and its faces writes the first to `cbase` (the declared band) and
       the rest to `cbase2` (an invented band); a pair writes B's own checks to `cbaseB` between them *)
    let band_of j =
      let rec go k = function
        | [] -> refuse "%s: a lattice unit row past its bands" unit
        | (f, c) :: rest -> if j < k + c then (f, j - k) else go (k + c) rest in
      go 0 bands in
    let out j = let f, off = band_of j in BQ (Syn, fold (Add (Var f, Lit off)), Lit 1) in
    let crows = List.mapi (fun j (h : Code.oper) ->
        (check_circuit ~anc:(QG (wk, Lit j)) ~dq:qubit ~out:(out j) h,
         QG (wk, Lit j), List.map (fun (q, p) -> (qubit q, p)) h.Code.sites, h.Code.negative)) (Array.to_list rs) in
    window_certs := { wc_unit = unit; wc_name = wname; wc_rows = crows; wc_layered = true } :: !window_certs;
    (* one layered round, as the round helper's and `layered-windows`': the preparations, the ladders by
       step (a row of three or four keeps its last pair together, the hook it was ordered for), the
       measurements *)
    let parts = Array.mapi (fun j h -> check_parts ~anc:(QG (wk, Lit j)) ~dq:qubit ~out:(out j) h) rs in
    let index = Hashtbl.create 1024 in
    for i = 0 to n + pc + nb - 1 do Hashtbl.replace index (qubit i) i done;
    let site q = match Hashtbl.find_opt index q with
      | Some i -> i | None -> refuse "%s: a lattice round ladder names %s, outside its unit" unit (qubit_pretty q) in
    let ladder j = let _, l, _ = parts.(j) in List.map (fun op -> match op with
      | Op (G2 (g, a, b)) when a = QG (wk, Lit j) -> (site b, (match g with "CNOT" -> 'X' | "CY" -> 'Y' | _ -> 'Z'), op)
      | Op (G2 (_, a, _)) -> (site a, 'Z', op)
      | _ -> refuse "%s: a lattice round ladder holds a non-gate operation" unit) l in
    let last_pair j = let k = List.length rs.(j).Code.sites in if k >= 3 then Some (k - 2) else None in
    let support_key j = match Code.support rs.(j) with [] -> 0 | l -> List.fold_left min max_int l in
    let by f = List.stable_sort (fun a b -> compare (f a) (f b)) (List.init nr Fun.id) in
    let candidates = [ List.init nr Fun.id; List.rev (List.init nr Fun.id); by support_key; by (fun j -> - support_key j);
                       by (fun j -> (Code.uniform_kind rs.(j) = Some Code.PZ, support_key j));
                       by (fun j -> (Code.uniform_kind rs.(j) = Some Code.PX, support_key j)) ] in
    let order, placed = layer_ladders ~split:last_pair rs candidates ladder in
    (* the measurements band by band, the block's own rows first: where no call shows the invented band
       above the declared one (the optional fact), P6 keeps the bands apart in time but still runs each
       band's measurements together *)
    let by_band = List.map (fun (f, _) -> List.filter (fun j -> fst (band_of j) = f) order) bands in
    let body = List.concat_map (fun j -> let p, _, _ = parts.(j) in p) order
               @ List.map (fun (_, _, op) -> op) placed
               @ List.concat_map (fun j -> let _, _, m = parts.(j) in m) (List.concat by_band) in
    let bqs = List.init nb bq_formal in
    (* the frame facts every call establishes, which let P6 tell the unit's qubits apart: the part ancilla
       and the bridges inside the strip or bus, a bridge before the part ancilla (a previous bus column)
       below it and one after it above it, and the bridges in increasing order (without them two bridges,
       or a bridge and a part-ancilla qubit, might be one qubit, and P6 ran their gates one at a time) *)
    let rels = List.map (fun q -> q - ab - seg_first) outside in
    (match Hashtbl.find_opt window_units unit with
     | Some u -> u.wu_bands <- (match bands with [ _ ] -> [] | b -> b);
                 (* the invented band above the declared ones (and a pair's B above A's): without it P6
                    cannot tell a write of one from one of another and runs the measurements one at a
                    time.  Inside a gadget only `frame-order` shows it (the bands are at the invented and
                    the `.qec` frame), so it is optional.  A pair's second block, an encoded ancilla:
                    the frame above it, and its order against the strip where every call agrees *)
                 let declared = List.filter (fun (f, _) -> f <> "cbase2") bands in
                 let second = match homes with [ _; (h, true) ] -> Some (Array.length h) | _ -> None in
                 u.wu_optional <- (if List.mem_assoc "cbase2" bands then List.map (fun (f, k) -> ("cbase2", f, Lit k)) declared else [])
                                  @ (match declared with [ (_, ka); ("cbaseB", _) ] -> [ ("cbaseB", "cbase", Lit ka) ] | _ -> [])
                                  @ (match second with
                                     | Some n2 -> ("dbase2", "wtop", Lit 0) :: ("pbase", "dbase2", Lit n2)
                                                  :: List.map (fun q -> (q, "dbase2", Lit n2)) bqs
                                     | None -> []);
                 u.wu_facts <- (match second with Some n2 -> [ ("rv_anc", "dbase2", Lit n2) ] | None -> [])
                               @ ("wtop", "pbase", Lit pc)
                               :: List.concat (List.mapi (fun j (q, rel) ->
                                   ("wtop", q, Lit 1)
                                   :: (if rel < 0 then [ ("pbase", q, Lit 1) ] else [ (q, "pbase", Lit pc) ])
                                   @ (if j = 0 then [] else [ (q, bq_formal (j - 1), Lit 1) ])) (List.combine bqs rels))
     | None -> ());
    Hashtbl.replace dispatch_units unit
      { uname = unit; uformals = [ "dbase"; "pbase"; "cbase"; "wtop" ] @ List.map fst (List.tl bands)
                                 @ (if List.length homes > 1 then [ "dbase2" ] else []) @ bqs
      ; ubody = seq_all (Def (wk, Lit nr, GPhys) :: body); uprogram = false };
    Hashtbl.replace lattice_units unit ();
    if own then Hashtbl.replace lattice_block_units unit (List.map snd homes)
  end;
  { tunit = unit; trows = nr; tprod; tbridges = List.map (fun q -> q - ab - seg_first) outside; tbands = bands }

(* a call of a lattice round unit on segment [seg] (the strip: 0), whose first qubit is its part ancilla *)
let lattice_call ?(more : idx list = []) ?(dbase2 : idx option) (l : lattice) (tp : ltemplate) ~(dbase : idx) ~(seg : idx) ~(cbase : idx) : prog =
  let g = Var (base_var l.lgroup) in
  let first = fold (Add (g, Mul (seg, Lit l.lsegq))) in
  (* a bridge before the segment (its previous column) is below the segment's first qubit *)
  let at r = if r >= 0 then fold (Add (first, Lit r)) else fold (Sub (first, Lit (- r))) in
  if List.length more <> List.length tp.tbands - 1 then invalid_arg "lattice_call: a unit's bands";
  Call (tp.tunit, [ dbase; first; cbase; fold (Add (g, l.lsize)) ] @ more
                  @ (match dbase2 with Some d -> [ d ] | None -> []) @ List.map at tp.tbridges)

(* H on every qubit of the turned fixed factors *)
let lattice_turn (e : env) (l : lattice) : prog list =
  let n = l.lt.Seam_surgery.codes.(0).Code.n in
  List.concat (List.mapi (fun b f -> if l.lturned.(b) then List.init n (fun q -> Op (G1 ("H", block_qubit e f q))) else [])
                 (Array.to_list l.lfixed))

let expand_lattice_merge ?(folds : band list = []) (e : env) (t : Seam_surgery.t) (edge : Seam_surgery.t option) (turned : bool array)
    (tgt : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : prog =
  let r = rounds_of e in
  require_width "canonical surgery ancilla" m.manc (Lit 1);
  require_width "canonical surgery outcomes" m.mout (Lit (2 * r));
  let gh, oh = anc_group e m.manc in
  let fixed = Array.of_list tgt in
  let nfix = Array.length fixed in
  let code = t.Seam_surgery.codes.(0) in
  let n = code.Code.n and w = t.Seam_surgery.w in
  let ab = Seam_surgery.anc_base t in
  let wname = fresh e "seam" in
  (* the rows of [parts], part by part, each with whether the product reads it *)
  let rows_of (t : Seam_surgery.t) parts = List.concat_map (fun p ->
      List.filter_map (fun i -> if t.Seam_surgery.part.(i) = p then Some (t.Seam_surgery.rows.(i), List.mem i t.Seam_surgery.product) else None)
        (List.init (Array.length t.Seam_surgery.rows) Fun.id)) parts in
  let block_home b = Array.init n (fun q -> (b * n) + q) in
  let letter = Code.pauli_pretty t.Seam_surgery.letter in
  let units, merged, pair, member, tail, size, segq = match t.Seam_surgery.bus with
    | None ->
        (* the strip, the part ancilla of every unit; units named by their shape *)
        let shape = (if nfix = 1 then "1" else if turned.(1) then "2H" else "2") ^ letter in
        let tp b p role tag =
          let port = is_port fixed.(b) in
          match rows_of t [ p ] with
          | [] -> None
          | rows ->
              Some (role, lazy (lattice_template e ~wname t ~homes:[ (block_home b, port) ] ~own:(p = Seam_surgery.Own b)
                                  ~part:(ab, w) ~seg_first:0 rows
                                  ~name:(fun _ -> Printf.sprintf "seamRound_%s_%s%s_%s" code.Code.name shape (if port then "_port" else "") tag))) in
        let units = List.filter_map Fun.id
            ([ tp 0 (Seam_surgery.Own 0) (LOwn 0) "A" ] @ (if nfix = 2 then [ tp 1 (Seam_surgery.Own 1) (LOwn 1) "B" ] else [])
             @ [ tp 0 (Seam_surgery.Face 0) (LFaces 0) "Anew" ] @ (if nfix = 2 then [ tp 1 (Seam_surgery.Face 1) (LFaces 1) "Bnew" ] else [])) in
        (* a block's own checks and its faces in one unit: one call a block a round where the block's slot is
           surely present *)
        let merged = Array.init nfix (fun b ->
            let own = rows_of t [ Seam_surgery.Own b ] and faces = rows_of t [ Seam_surgery.Face b ] in
            if own = [] || faces = [] then None
            else
              let port = is_port fixed.(b) in
              Some (lazy (lattice_template e ~wname t ~homes:[ (block_home b, port) ] ~own:true ~part:(ab, w) ~seg_first:0
                            ~split:(List.length own) (own @ faces)
                            ~name:(fun _ -> Printf.sprintf "seamRound_%s_%s%s_%s" code.Code.name shape (if port then "_port" else "")
                                              (if b = 0 then "Ablock" else "Bblock"))))) in
        (* both blocks' own checks and faces in one unit: one call a round, layered as one round of the
           merged patch, where both slots are surely present (the blocks' units run one after another
           otherwise: they share the strip) *)
        let pair =
          if nfix <> 2 then None else
          let own b = rows_of t [ Seam_surgery.Own b ] and faces b = rows_of t [ Seam_surgery.Face b ] in
          if own 0 = [] || own 1 = [] then None
          else
            let ports = (is_port fixed.(0), is_port fixed.(1)) in
            Some (lazy (lattice_template e ~wname t ~homes:[ (block_home 0, fst ports); (block_home 1, snd ports) ] ~own:true
                          ~part:(ab, w) ~seg_first:0
                          ~bands:[ ("cbase", List.length (own 0)); ("cbaseB", List.length (own 1));
                                   ("cbase2", List.length (faces 0) + List.length (faces 1)) ]
                          (own 0 @ own 1 @ faces 0 @ faces 1)
                          ~name:(fun _ -> Printf.sprintf "seamRound_%s_%s_pair%s%s" code.Code.name shape
                                            (if fst ports then "_portA" else "") (if snd ports then "_portB" else "")))) in
        (units, merged, pair, None, None, Lit w, 0)
    | Some bus ->
        let segq = bus.Seam_surgery.depth * (bus.Seam_surgery.gap + w) and tailq = bus.Seam_surgery.depth * bus.Seam_surgery.gap in
        let segs = bus.Seam_surgery.segs in
        let unit ?split (t : Seam_surgery.t) ~seg ~home ~port ~own ~part parts tag =
          match rows_of t parts with
          | [] -> None
          | rows ->
              Some (lattice_template e ~wname t ~homes:[ (home, port) ] ~own ~part ~seg_first:(seg * segq) ?split rows
                      ~name:(fun digest -> Printf.sprintf "busRound_%s_%s_%s%s_%s" code.Code.name letter tag
                                (if port && home <> [||] then "_port" else "") digest)) in
        let seg_part b = (ab + (b * segq), segq) in
        (* a block's own checks (the declared band), and its faces with the bus and its segment's faces (the
           invented band); the last fixed block of a bus that is not a family's takes the faces past the last
           segment too *)
        let block_units (t : Seam_surgery.t) b ~port ~last =
          let get = function Some x -> x | None -> refuse "%s: a lattice block without rows" e.unit_name in
          [ (LOwn b, lazy (get (unit t ~seg:b ~home:(block_home b) ~port ~own:true ~part:(seg_part b) [ Seam_surgery.Own b ] "own")))
          ; (LFaces b, lazy (get (unit t ~seg:b ~home:(block_home b) ~port ~own:false
                                    ~part:(if last then (ab + (b * segq), segq + tailq) else seg_part b)
                                    ([ Seam_surgery.Face b; Seam_surgery.Seg b ] @ (if last then [ Seam_surgery.Tail ] else [])) "faces"))) ] in
        let family = m.Qec_ast.mfan <> None in
        let units = List.concat (List.init nfix (fun b ->
            block_units t b ~port:(is_port fixed.(b)) ~last:(not family && b = nfix - 1))) in
        let own_count b = List.length (rows_of t [ Seam_surgery.Own b ]) in
        (* a block's own checks, its faces and its segment's in one unit *)
        let block_unit (t : Seam_surgery.t) b ~port ~last =
          unit t ~seg:b ~home:(block_home b) ~port ~own:true ~split:(own_count b)
            ~part:(if last then (ab + (b * segq), segq + tailq) else seg_part b)
            ([ Seam_surgery.Own b; Seam_surgery.Face b; Seam_surgery.Seg b ] @ (if last then [ Seam_surgery.Tail ] else [])) "block" in
        let merged = Array.init nfix (fun b ->
            Some (lazy (match block_unit t b ~port:(is_port fixed.(b)) ~last:(not family && b = nfix - 1) with
                | Some x -> x | None -> refuse "%s: a lattice block without rows" e.unit_name))) in
        let member, tail, size = match m.Qec_ast.mfan, edge with
          | Some fn, Some te ->
              let port = is_port fn.Qec_ast.ffactor in
              let get = function Some x -> x | None -> refuse "%s: a family's member has no lattice units" e.unit_name in
              (* every representative member's units are one shape *)
              let of_member b =
                { m_own = get (unit t ~seg:b ~home:(block_home b) ~port ~own:true ~part:(seg_part b) [ Seam_surgery.Own b ] "own")
                ; m_read = get (unit t ~seg:b ~home:(block_home b) ~port ~own:false ~part:(seg_part b)
                                  [ Seam_surgery.Face b; Seam_surgery.Seg b ] "faces")
                ; m_unread = get (unit te ~seg:b ~home:[||] ~port:false ~own:false ~part:(seg_part b)
                                    [ Seam_surgery.Edge b; Seam_surgery.Seg b ] "edge") } in
              let mem = of_member nfix in
              for b = nfix + 1 to nfix + fan_members - 1 do
                if of_member b <> mem then refuse "%s: a family's members differ in their lattice units" e.unit_name
              done;
              let tail = unit t ~seg:segs ~home:[||] ~port:false ~own:false ~part:(ab + (segs * segq), tailq) [ Seam_surgery.Tail ] "tail" in
              let members = fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)) in
              (Some mem, tail, fold (Add (Mul (Add (Lit nfix, members), Lit segq), Lit tailq)))
          | _ -> (None, None, Lit (Seam_surgery.anc_size t)) in
        (units, merged, None, member, tail, size, segq) in
  let g = fresh e "strip" in
  let l = { lt = t; lfixed = fixed; lfan = m.Qec_ast.mfan; lturned = turned; lgroup = g; lsize = size; lsegq = segq
          ; lunits = units; lmerged = merged; lpair = pair; lmember = member; ltail = tail; lout = m.mout; lsyn = None; ldecodes = [];
            lfold = folds; lraw = None } in
  e.seam <- Some { helper = QG (gh, oh); parity = BQ (Rec, fold (Add (m.mout.lo, Lit (2 * (r - 1)))), Lit 2)
                 ; target = tgt; mname = Some m.mname; fan = m.Qec_ast.mfan; more_helpers = []; lattice = Some l };
  seq_all (lattice_turn e l @ [ Def (g, size, GPhys) ])

let expand_lattice_extract (e : env) (l : lattice) (rounds : idx) (site : Qec_ast.extract_site option) : prog =
  let st = match site with Some st -> st | None -> refuse "an extraction must name its syndrome band" in
  if st.Qec_ast.erange <> None then refuse "%s: `over` on the extraction of a lattice merge is not lowered" e.unit_name;
  let nfix = Array.length l.lfixed in
  let per = List.length l.lt.Seam_surgery.codes.(0).Code.stabs in
  let last_name, last_parents = match e.seam with Some s -> s.mname, Some s.target | None -> None, None in
  let plan = match Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name ~last_parents site with
    | Ok p -> p | Error m -> refuse "%s" m in
  let slots, parents = Qec_extraction_targets.slots plan in
  let slot_of (f : Qec_ast.lfactor) =
    match List.find_opt (fun ((g : Qec_ast.lfactor), _, _) ->
        g.Qec_ast.lfam = f.Qec_ast.lfam && fold g.Qec_ast.patch = fold f.Qec_ast.patch) slots with
    | Some (_, first, prefix) -> (first, prefix)
    | None -> refuse "%s: a lattice merge's extraction does not cover block %s" e.unit_name (pp (fold f.Qec_ast.patch)) in
  if List.length slots <> nfix then refuse "%s: a lattice merge's extraction must cover its %d blocks" e.unit_name nfix;
  let members = match l.lfan with Some fn -> fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)) | None -> Lit 0 in
  (* the declared band counts a block with a distinct-block presence 1 under the canonical product's
     `blocks=distinct` (as the canonical extraction accepts it, with the assumption reported) *)
  let required = fold (Mul (Add (Lit nfix, members), Mul (rounds, Lit per))) in
  let b = st.Qec_ast.edst in
  if not (lit_eq (width_of b) required) then begin
    if lit_eq (fold (bound_all_presence (fold (width_of b)))) required then
      family_conditions := Printf.sprintf "%s: a lattice extraction band counts its blocks assuming they are distinct (the canonical product's `blocks=distinct`)" e.unit_name :: !family_conditions
    else require_width "lattice extraction syndrome band" b required
  end;
  let syn = fresh e "s" and tmp = fresh e "seamp" and rr = fresh e "rv_r" and mp = fresh e "seamm" in
  let cbase = fold (Add (qframe e Syn, b.Qec_ast.lo)) in
  let decl prefix = fold (Add (cbase, Add (Mul (rounds, Mul (prefix, Lit per)), Mul (Var rr, Lit per)))) in
  (* the members' faces in two loops, the even members and the odd ones (two neighbours share a bus column;
     two members two apart share nothing, so each loop's trips are independent); each loop's slots are a
     region of their own, round by round, so that L3 reads each loop's writes as one band *)
  let evens = fold (Div (Add (members, Lit 1), Lit 2)) and odds = fold (Div (members, Lit 2)) in
  let count parity = if parity = 0 then evens else odds in
  let mslots = fold (Add (evens, odds)) in
  let rank parity j = if parity = 0 then j else fold (Add (evens, j)) in
  (* the rows a unit writes to the invented band, and those of them the product reads (a unit of a block's
     own checks and its faces writes its own checks to the declared band) *)
  let invented (tp : ltemplate) = if List.mem_assoc "cbase2" tp.tbands then band_at tp "cbase2" else (0, tp.trows) in
  let inv_rows (tp : ltemplate) = snd (invented tp) in
  let inv_prod (tp : ltemplate) = let k0, c = invented tp in
    List.filter_map (fun k -> if k >= k0 && k < k0 + c then Some (k - k0) else None) tp.tprod in
  (* the strip's two blocks surely present: one unit for both *)
  let pair = match l.lpair with
    | Some lz when List.for_all (fun bk -> fold (fst (slot_of l.lfixed.(bk))) = Lit 1) [ 0; 1 ] -> Some (Lazy.force lz)
    | _ -> None in
  (* the invented band: a region per unit (a member's region every member's), its rounds one after another *)
  (* a fixed block whose slot is surely present: one unit of its own checks and faces *)
  let merged bk = match l.lmerged.(bk) with
    | Some lz when fold (fst (slot_of l.lfixed.(bk))) = Lit 1 -> Some (Lazy.force lz)
    | _ -> None in
  (* each block's faces, by the unit that writes them *)
  let faces = if pair <> None then [] else List.filter_map (fun (p, tp) -> match p with
      | LFaces bk -> Some (p, (match merged bk with Some mt -> mt | None -> Lazy.force tp))
      | LOwn _ -> None) l.lunits in
  let regions = (match pair with Some pt -> [ (`Pair, Lit (inv_rows pt)) ] | None -> [])
                @ List.map (fun (p, tp) -> (`Fixed p, Lit (inv_rows tp))) faces
                @ (match l.lmember with
                   | Some mb -> List.concat_map (fun p ->
                       [ (`Read p, fold (Mul (count p, Lit (inv_rows mb.m_read)))); (`Unread p, fold (Mul (count p, Lit mb.m_unread.trows))) ]) [ 0; 1 ]
                   | None -> [])
                @ (match l.ltail with Some tp -> [ (`Tail, Lit tp.trows) ] | None -> []) in
  let starts = Hashtbl.create 8 in
  let total = List.fold_left (fun acc (key, width) ->
      Hashtbl.replace starts key acc; fold (Add (acc, Mul (rounds, width)))) (Lit 0) regions in
  let off_unit key (tp : ltemplate) = fold (Add (Hashtbl.find starts key, Mul (Var rr, Lit (inv_rows tp)))) in
  let off_member key parity (tp : ltemplate) j = fold (Add (Hashtbl.find starts key, Mul (Add (Mul (Var rr, count parity), j), Lit (inv_rows tp)))) in
  let abs off = fold (Add (Var (base_var syn), off)) in
  (* the fixed blocks: a block whose slot is surely present in one unit of its own checks and faces;
     another's own checks under its presence, apart, and its faces; the even blocks' faces and then the odd
     blocks' (two neighbours on a bus share a column) *)
  let own_calls = if pair <> None then [] else List.filter_map (fun (p, tp) -> match p with
      | LOwn bk when merged bk = None ->
          let first, prefix = slot_of l.lfixed.(bk) in
          Some (when_present e first (lattice_call l (Lazy.force tp) ~dbase:(block_base e l.lfixed.(bk)) ~seg:(Lit bk) ~cbase:(decl prefix)))
      | _ -> None) l.lunits in
  let face_calls = List.map (fun (p, tp) -> match p with
      | LFaces bk ->
          (match merged bk with
           | Some mt ->
               lattice_call l mt ~dbase:(block_base e l.lfixed.(bk)) ~seg:(Lit bk) ~cbase:(decl (snd (slot_of l.lfixed.(bk))))
                 ~more:[ abs (off_unit (`Fixed p) tp) ]
           | None -> lattice_call l tp ~dbase:(block_base e l.lfixed.(bk)) ~seg:(Lit bk) ~cbase:(abs (off_unit (`Fixed p) tp)))
      | LOwn _ -> Skip)
      (List.stable_sort (fun (a, _) (b, _) -> compare (match a with LFaces x | LOwn x -> x land 1) (match b with LFaces x | LOwn x -> x land 1)) faces)
    @ (match pair with
       | Some pt ->
           [ lattice_call l pt ~dbase:(block_base e l.lfixed.(0)) ~dbase2:(block_base e l.lfixed.(1)) ~seg:(Lit 0)
               ~cbase:(decl (snd (slot_of l.lfixed.(0))))
               ~more:[ decl (snd (slot_of l.lfixed.(1))); abs (off_unit `Pair pt) ] ]
       | None -> []) in
  let tail_call = match l.ltail with
    | Some tp ->
        let segs = fold (Add (Lit nfix, members)) in
        [ lattice_call l tp ~dbase:(Lit 0) ~seg:segs ~cbase:(abs (off_unit `Tail tp)) ]
    | None -> [] in
  (* the product: per round, the parities of its parts, then of those *)
  (* a block's own rows the product reads: the separate unit's, or the first band of its merged one *)
  let own_prod bk tp =
    let in_band (t : ltemplate) f = let k0, c = band_at t f in
      List.filter_map (fun k -> if k >= k0 && k < k0 + c then Some (k - k0) else None) t.tprod in
    match pair with
    | Some pt -> in_band pt (if bk = 0 then "cbase" else "cbaseB")
    | None -> (match merged bk with Some mt -> in_band mt "cbase" | None -> (Lazy.force tp).tprod) in
  let declared = List.concat_map (fun (p, tp) -> match p with
      | LOwn bk when own_prod bk tp <> [] && bk > 0 && pair = None ->
          (* its rows are written under its presence *)
          refuse "%s: a lattice product reads block %d's own rows" e.unit_name bk
      | LOwn bk when own_prod bk tp <> [] ->
          let prod = own_prod bk tp in
          let _, prefix = slot_of l.lfixed.(bk) in
          [ (fun dst -> parity_of_bits e prod dst ~at:(fun k len ->
                BQ (Syn, fold (Add (b.Qec_ast.lo, Add (Mul (rounds, Mul (prefix, Lit per)), Add (Mul (Var rr, Lit per), k)))), len))) ]
      | _ -> []) l.lunits in
  let invented = List.filter_map (fun (key, tp) -> if inv_prod tp = [] then None else
      Some (fun dst -> parity_of_bits e (inv_prod tp) dst ~at:(fun k len -> BI (syn, fold (Add (off_unit key tp, k)), len))))
      ((match pair with Some pt -> [ (`Pair, pt) ] | None -> [])
       @ List.map (fun (p, tp) -> (`Fixed p, tp)) faces @ (match l.ltail with Some tp -> [ (`Tail, tp) ] | None -> [])) in
  (* a family: each member's own checks (every member's unit apart from the others'), then in pairs its faces
     and segment when it is read, its near edge and segment when it is not; the parity of the rows it wrote
     goes to [mp], the product reads those *)
  let member_calls, fan_parts = match l.lfan, l.lmember with
    | Some fn, Some mb ->
        let lead tp = inv_prod tp = List.init (List.length (inv_prod tp)) Fun.id in
        if not (lead mb.m_read && lead mb.m_unread) then
          refuse "%s: a member's lattice units do not lead with the product's rows" e.unit_name;
        let factor_at at = { fn.Qec_ast.ffactor with Qec_ast.patch = fold (subst_idx [ (fn.Qec_ast.fbinder, at) ] fn.Qec_ast.ffactor.Qec_ast.patch)
                                                   ; logical = Lit 0 } in
        (* a member read, or not, as a 0/1 presence `1 - (1 - y)` (the mask is 0 or 1, so the same count):
           P5 reserves a presence's frame at its bound, so the frames of the calls do not depend on the mask
           (as the mask itself, `m/2^v % 2` times a later trip's index is a product P5's facts check cannot
           bound) *)
        let mask_at at = fold (subst_idx [ (fn.Qec_ast.fbinder, at) ] fn.Qec_ast.fmask) in
        let read at body = when_present e (Sub (Lit 1, Sub (Lit 1, mask_at at))) body
        and unread at body = when_present e (Sub (Lit 1, Sub (Lit 1, Sub (Lit 1, mask_at at)))) body in
        (* each loop's trips touch qubits no other trip of the loop touches (a member's block and its own bus
           segment and columns: the own checks of two members, and the faces of two members two apart, share
           none) and each trip gets a frame of its own (P5): a matching, as a cat layer is *)
        let independent v =
          if members_injective ~unit_name:e.unit_name fn then begin
            Hashtbl.replace family_binders v (); Hashtbl.replace independent_binders v ()
          end in
        let own_loop =
          let v = fresh e "rv_fan" in
          independent v;
          let idx = fold (Sub (Var v, fn.Qec_ast.flo)) in
          For (v, fn.Qec_ast.flo, fn.Qec_ast.fhi, read (Var v)
            (lattice_call l mb.m_own ~dbase:(block_base e (factor_at (Var v))) ~seg:(fold (Add (Lit nfix, idx)))
               ~cbase:(decl (fold (Add (parents, idx)))))) in
        let pair_loop ~read:read_ parity =
          let j = fresh e "rv_pair" in
          independent j;
          let idx = fold (Add (Mul (Lit 2, Var j), Lit parity)) in
          let slot = rank parity (Var j) in
          let at = fold (Add (fn.Qec_ast.flo, idx)) in
          let s = fold (Add (Lit nfix, idx)) in
          let key, tp = if read_ then (`Read parity, mb.m_read) else (`Unread parity, mb.m_unread) in
          let call = lattice_call l tp ~dbase:(if read_ then block_base e (factor_at at) else Lit 0) ~seg:s
              ~cbase:(abs (off_member key parity tp (Var j))) in
          let bit = Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ BI (syn, off_member key parity tp (Var j), Lit (List.length tp.tprod)) ],
                                BI (mp, fold (Add (Mul (Var rr, mslots), slot)), Lit 1), Lit (List.length tp.tprod))) in
          For (j, Lit 0, (if parity = 0 then evens else odds),
               (if read_ then read else unread) at (seq_all [ call; bit ])) in
        ( [ own_loop; pair_loop ~read:true 0; pair_loop ~read:true 1; pair_loop ~read:false 0; pair_loop ~read:false 1 ],
          [ (fun dst -> Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ BI (mp, fold (Mul (Var rr, mslots)), members) ], dst, members))) ] )
    | _ -> ([], []) in
  let parts = declared @ invented @ fan_parts in
  let kp = List.length parts in
  if kp = 0 then refuse "%s: a lattice merge whose product reads no row" e.unit_name;
  let helper = match e.seam with Some s -> s.helper | None -> refuse "a lattice extraction with no open merge" in
  let out k = BQ (Rec, fold (Add (l.lout.Qec_ast.lo, Add (Mul (Var rr, Lit 2), Lit k))), Lit 1) in
  let tbit j = BI (tmp, fold (Add (Mul (Var rr, Lit kp), Lit j)), Lit 1) in
  (* with held frames that flip the product: the rounds' raw products apart, corrected at the split (where
     reading the frames' conditions holds no round) *)
  let raw = if l.lfold = [] then None else Some (fresh e "seamraw") in
  let product_dst = match raw with Some g -> BI (g, Var rr, Lit 1) | None -> out 0 in
  let product = List.mapi (fun j part -> part (tbit j)) parts
                @ [ Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ BI (tmp, fold (Mul (Var rr, Lit kp)), Lit kp) ], product_dst, Lit kp)) ] in
  l.lraw <- Option.map (fun g -> (g, rounds)) raw;
  l.lsyn <- Some (syn, rounds, b);
  (* the invented band's decode, held for the split: a job per unit's region and, in a member's region,
     per member, each one unit's rows over the merge's rounds, as a block's own checks are decoded block
     by block (a decoder per tile keeping pace); one job for the whole band would stream every member's
     rows through one decoder. A member's rows lie round by round, so its job reads them strided (a
     literal round count; else its region is one job). *)
  let held_jobs = List.concat_map (fun (key, width) ->
      let s = Hashtbl.find starts key in
      match key, l.lmember, fold rounds with
      | _, _, _ when fold width = Lit 0 -> []
      | (`Read p | `Unread p), Some mb, Lit r when r >= 1 && r <= 256 ->
          let rows = match key with `Read _ -> inv_rows mb.m_read | _ -> mb.m_unread.trows in
          let j = fresh e "rv_job" in
          [ For (j, Lit 0, count p, Op (Decode (rounds, List.init r (fun k ->
                BI (syn, fold (Add (s, Mul (Add (Mul (Lit k, count p), Var j), Lit rows))), Lit rows)), None))) ]
      | _ -> [ Op (Decode (rounds, [ BI (syn, s, fold (Mul (rounds, width))) ], None)) ]) regions in
  (* the coupled blocks are measured by their own units every round: covered, whatever their presence *)
  let covered = List.filter_map (fun (f : Qec_ast.lfactor) -> if is_port f then None else Some (Lit 1, f.Qec_ast.patch))
      (Array.to_list l.lfixed) in
  seq_all ([ IDef (syn, total, Syn); IDef (tmp, fold (Mul (rounds, Lit kp)), Rec) ]
           @ (match raw with Some g -> [ IDef (g, rounds, Rec) ] | None -> [])
           @ (if l.lfan = None then [] else [ IDef (mp, fold (Mul (rounds, mslots)), Rec) ])
           @ [ For (rr, Lit 0, rounds,
                 (* the tail before the members: its frame is then the round's own, not one past every member's
                    presence-dependent width (which P5's facts check has to bound) *)
                 seq_all (own_calls @ face_calls @ tail_call @ member_calls @ product @ [ Op (Meas (Sys_ast.BX, helper, out 1)) ]))
             ; (l.ldecodes <- held_jobs; Skip)
             ; idle_maintenance e rounds covered ])

let expand_lattice_split (e : env) (l : lattice) (site : Qec_ast.split_site option) : prog =
  let s = match e.seam with Some s -> s | None -> refuse "a lattice split with no open merge" in
  (match Qec_split_binding.validate ~last_name:s.mname ~last_parents:(Some s.target) site with
   | Ok () -> () | Error m -> refuse "%s" m);
  e.seam <- None;
  let t = l.lt in
  let nfix = Array.length l.lfixed in
  let rd = fresh e "seamrd" and v = fresh e "rv_read" in
  (* a strip's readout written out (a loop is a barrier of P6: it would wait for the classical work before it,
     a decoder latency) *)
  let measure_at i = Op (Meas (Sys_ast.BZ, QG (l.lgroup, i), BI (rd, i, Lit 1))) in
  let read = [ IDef (rd, l.lsize, Rec)
             ; (match fold l.lsize with
                | Lit k when k <= 64 -> seq_all (List.init k (fun i -> measure_at (Lit i)))
                | _ -> For (v, Lit 0, l.lsize, measure_at (Var v)))
             ; Op (Decode (Lit 1, [ BI (rd, Lit 0, l.lsize) ], None)) ] in
  let r = fresh e "o" in
  let helper = [ IDef (r, Lit 1, Rec); Op (Meas (Sys_ast.BZ, s.helper, BI (r, Lit 0, Lit 1))) ] in
  let factor (f : Qec_ast.lfactor) = { f with Qec_ast.logical = Lit 0 } in
  (* the fixed blocks' byproducts: the parity of each line, then (once turned back) the frame *)
  let fixed_by = List.filter (fun (bk, line) -> bk < nfix && line <> []) t.Seam_surgery.byproduct in
  let by = fresh e "sby" in
  let fixed_par, fixed_frames =
    if fixed_by = [] then ([], [])
    else
      ( IDef (by, Lit (List.length fixed_by), Rec)
        :: List.mapi (fun j (_, line) -> parity_of_bits e ~at:(fun k len -> BI (rd, k, len)) line (BI (by, Lit j, Lit 1))) fixed_by,
        List.mapi (fun j (bk, _) ->
          let cond = BI (by, Lit j, Lit 1) and tgt = [ factor l.lfixed.(bk) ] in
          if !defer_frames then (e.held <- e.held @ [ { hcond = cond; htgt = tgt; hemit = window_frame_calls e cond } ]; Skip)
          else window_frame_calls e cond tgt) fixed_by ) in
  (* a member's: the first block's riser, the run along row [run_row] of the segments before its own (a
     prefix of segment parities), its riser *)
  let member_par, member_frames = match l.lfan, t.Seam_surgery.bus with
    | Some fn, Some bus ->
        let depth = bus.Seam_surgery.depth and segw = bus.Seam_surgery.gap + t.Seam_surgery.w in
        let members = fold (Sub (fn.Qec_ast.fhi, fn.Qec_ast.flo)) in
        let nseg = fold (Add (Lit nfix, members)) in
        (* a record parity's bands are ANDed, so each sum below reads one band: [pr] holds, a segment j at
           2j, the prefix (the first block's riser and the run up to j) and at 2j + 1 segment j's run;
           [mr], a member at 2i, the prefix at its segment and at 2i + 1 its riser *)
        let pr = fresh e "sbpre" and mr = fresh e "sbris" and mb = fresh e "sbm" in
        let j = fresh e "rv_seg" and x = fresh e "rv_parity" and vv = fresh e "rv_fan" in
        let idx = fold (Sub (Var vv, fn.Qec_ast.flo)) in
        let seg = fold (Add (Lit nfix, idx)) in
        let riser0 = bus.Seam_surgery.riser.(0) and riser = bus.Seam_surgery.riser.(nfix) in
        (* a riser is never empty: a block's logical of the other letter ends on a face of its interface *)
        if riser0 = [] || riser = [] then refuse "%s: a lattice riser is empty" e.unit_name;
        let one band dst = Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ band ], dst, Lit 1)) in
        ( [ IDef (pr, fold (Mul (nseg, Lit 2)), Rec); IDef (mr, fold (Mul (members, Lit 2)), Rec); IDef (mb, members, Rec)
          ; parity_of_bits e ~at:(fun k len -> BI (rd, k, len)) riser0 (BI (pr, Lit 0, Lit 1))
          ; For (j, Lit 0, fold (Sub (nseg, Lit 1)), seq_all
              [ Op (Parity (x, Lit segw, Lit 1,
                            [ BI (rd, fold (Add (Mul (Add (Mul (Var j, Lit segw), Var x), Lit depth), Lit bus.Seam_surgery.run_row)), Lit 1) ],
                            BI (pr, fold (Add (Mul (Var j, Lit 2), Lit 1)), Lit 1), Lit segw))
              ; Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ BI (pr, fold (Mul (Var j, Lit 2)), Lit 2) ],
                            BI (pr, fold (Mul (Add (Var j, Lit 1), Lit 2)), Lit 1), Lit 2)) ])
          ; For (vv, fn.Qec_ast.flo, fn.Qec_ast.fhi, member_present e fn (Var vv) (seq_all
              [ one (BI (pr, fold (Mul (seg, Lit 2)), Lit 1)) (BI (mr, fold (Mul (idx, Lit 2)), Lit 1))
              ; parity_of_bits e ~at:(fun k len -> BI (rd, fold (Add (Mul (seg, Lit l.lsegq), k)), len)) riser
                  (BI (mr, fold (Add (Mul (idx, Lit 2), Lit 1)), Lit 1))
              ; Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ BI (mr, fold (Mul (idx, Lit 2)), Lit 2) ], BI (mb, idx, Lit 1), Lit 2)) ])) ],
          let v2 = fresh e "rv_fan" in
          let f2 = { fn.Qec_ast.ffactor with Qec_ast.patch = fold (subst_idx [ (fn.Qec_ast.fbinder, Var v2) ] fn.Qec_ast.ffactor.Qec_ast.patch)
                                           ; logical = Lit 0 } in
          [ For (v2, fn.Qec_ast.flo, fn.Qec_ast.fhi, member_present e fn (Var v2)
              (window_frame_calls e (BI (mb, fold (Sub (Var v2, fn.Qec_ast.flo)), Lit 1)) [ f2 ])) ] )
    | _ -> ([], []) in
  (* the outcome of each round: its raw product and the held frames' conditions that flip it *)
  let corrections = match l.lraw with
    | None -> []
    | Some (g, rounds) ->
        let k = 1 + List.length l.lfold in
        let c = fresh e "seamfix" and v = fresh e "rv_fix" in
        let one band dst = Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ band ], dst, band_len band)) in
        let bit r j = BI (c, fold (Add (Mul (r, Lit k), Lit j)), Lit 1) in
        let round r = seq_all
            (one (BI (g, r, Lit 1)) (bit r 0) :: List.mapi (fun j cond -> one cond (bit r (j + 1))) l.lfold
             @ [ Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ BI (c, fold (Mul (r, Lit k)), Lit k) ],
                             BQ (Rec, fold (Add (l.lout.Qec_ast.lo, Mul (r, Lit 2))), Lit 1), Lit k)) ]) in
        (* one loop, as the rounds write the band's other bits (L3 reads the band as tiled by the two) *)
        [ IDef (c, fold (Mul (rounds, Lit k)), Rec); For (v, Lit 0, rounds, round (Var v)) ] in
  seq_all (read @ helper @ fixed_par @ member_par @ lattice_turn e l @ fixed_frames @ member_frames @ corrections @ l.ldecodes)

(* ---- the canonical extractor (`extractors`, with `layered-windows`; off unless named) ----

   A `mask=input` family merge whose members are literal blocks and labels (the table write of a lookup: X on an
   ancilla and on the bits of a word that a table's entry selects) is measured by the merged code of its code's
   canonical extractor (Lp_extractor; Zheng, Zheng, Jiang and Xu, arXiv:2607.28605v2), not through a cat state.
   Every block of the product is a slot: its copy of the extractor's graph on edge qubits, joined to the next
   slot's by one bridge qubit on the two bridging vertices (the product of two bridged gadgets' operators is
   measured: the paper's Section on bridging, its reference's adapter at one edge).
   - The merge: the edge and bridge qubits (a group of this unit, in |0>); for a slot of members the guards'
     cells, each the parity of the source cells of its labels (a slot of fixed factors has its rows resolved in
     its round unit); the helper's own X check a round, which is outcome bit 1 of the round.
   - Its extraction: in each round every slot's round unit, one call a slot: the block's checks, the deformed ones
     with their connected edges, at the block's place of the declared syndrome band; the vertex checks and the flux
     rows at an invented band.  Then that band's decode, a slot a job, and the outcome bit 0 of each round: the
     parity of the round's vertex checks of every slot.
   - Its split: every edge and bridge qubit read in Z and decoded, then the corrections (Lp_extractor, "what the
     readout of the edges corrects"): for each logical of a slot and each site its conjugate meets, the logical's
     row of the product's letter under that site's guard and the parity of the readouts on the path from the first
     slot's bridging vertex, which is the bridges before the slot and the path inside it.
   What checks it: Lp_extractor.certify on the rows (once per code and letter); C2 on each round unit
   (Sysc_templates.check_extractor: every row's circuit as emitted, at every value of its guards) and on the
   merge as emitted (the guards' parities against the labels' source cells, the calls' operands, the outcome's
   bits; a product of few blocks simulated whole at sampled masks). *)
let extractors = ref false
(* the vertex of a slot's graph that carries its bridges *)
let extractor_bridge_vertex = 0

type ext_slot =
  { xs_factor : Qec_ast.lfactor               (* its block; logical 0 *)
  ; xs_labels : (int * band option) list      (* its labels in the product: always, or under a source cell *)
  ; xs_block : int option                     (* a slot of members: its block *)
  ; xs_unit : string
  ; xs_guards : int }                         (* a slot of members: its guards' cells start here *)

type ext_merge =
  { xm_ext : Lp_extractor.t
  ; xm_slots : ext_slot array
  ; xm_group : string          (* the edges, slot by slot, then the bridges *)
  ; xm_cells : string          (* the guards' cells *)
  ; xm_rounds : int
  ; xm_out : Qec_ast.band      (* the merge's outcome band, two bits a round *)
  ; xm_binder : string         (* the rounds' binder of the outcome parities *)
  ; xm_runs : (int * int * int) list
      (* the slots of members in runs (first slot, length, step): consecutive blocks with one set of labels, each
         label's source cell moving by the step from a slot to the next; a slot alone is a run of one *)
  ; mutable xm_syn : string option }   (* the vertex and flux rows' outcomes, once extracted *)
let extractor_merges : (string * string, ext_merge) Hashtbl.t = Hashtbl.create 4

(* a round unit of an extractor: what C2 reads (Sysc_templates.check_extractor) *)
type ext_cert =
  { xc_unit : string
  ; xc_ext : Lp_extractor.t
  ; xc_baked : int list option                                   (* a slot of fixed factors: its labels *)
  ; xc_rows : (qubit * (qubit * Code.pauli) list * (qubit * int) list * band) array
      (* a row: its check qubit, its sites, those under a guard, its outcome *)
  ; xc_cell : int -> band }                                       (* a guard's cell in the unit *)
let extractor_certs : ext_cert list ref = ref []
(* a merge as emitted: its unit, the slots, the statements of the merge, of the extraction and of the split, and
   the binders of its loops over the rounds *)
type ext_emitted =
  { xe_unit : string; xe_name : string; xe_merge : ext_merge
  ; xe_open : prog; mutable xe_rounds : prog; mutable xe_split : prog; mutable xe_binders : string list }
let extractor_emitted : ext_emitted list ref = ref []

let extractor_tables : (string * Qppm_ast.pkind, Lp_extractor.t option) Hashtbl.t = Hashtbl.create 2
let extractor_for (e : env) (letter : Qppm_ast.pkind) : Lp_extractor.t option =
  let code = e.code in
  match Hashtbl.find_opt extractor_tables (code.Code.name, letter) with
  | Some x -> x
  | None ->
      let x = match List.find_map (function Qec_ast.SSym y when y.Qec_ast.ycode = code.Code.name -> Some y | _ -> None) !file_surgery with
        | None -> None
        | Some y ->
            (match Lp_extractor.build ~lift:y.Qec_ast.yorder ~labels:(y.Qec_ast.ystride * y.Qec_ast.yorder) code letter with
             | exception Lp_extractor.Refused _ -> None
             | x ->
                 (match Lp_extractor.certify x with
                  | Ok () -> Some x
                  | Error m -> refuse "the extractor of `%s` for %s products is refused by its certificate: %s"
                                 code.Code.name (Qppm_ast.pkind_pretty letter) m)) in
      Hashtbl.replace extractor_tables (code.Code.name, letter) x; x

(* The round unit of a slot: the block's checks (deformed), the vertex checks, the flux rows, as one layered round
   (a window's round unit, `layered-windows`).  [baked]: the labels of a slot of fixed factors, its rows resolved;
   else a connected site's gate runs under its guard's cell `c[gbase + g]`.  [left], [right]: the bridges on the
   bridging vertex's check (`bq0`, then `bq1`). *)
let extractor_unit (x : Lp_extractor.t) ~(port : bool) ~(baked : int list option) ~(left : bool) ~(right : bool) : string =
  let code = x.Lp_extractor.code in
  let n = code.Code.n and ne = Array.length x.Lp_extractor.edges in
  let nb = (if left then 1 else 0) + (if right then 1 else 0) in
  let name = Printf.sprintf "extractorRound%s%s%s%s%s" (Qppm_ast.pkind_pretty x.Lp_extractor.letter)
      (match code_tag code with Some t -> "_" ^ t | None -> "")
      (if port then "_port" else "")
      (match baked with None -> "" | Some ls -> "_l" ^ String.concat "l" (List.map string_of_int ls))
      (match left, right with false, false -> "" | true, false -> "_bl" | false, true -> "_br" | true, true -> "_blr") in
  if not (Hashtbl.mem dispatch_units name) then begin
    let base, vertex, flux = Lp_extractor.rows x in
    let nbase = Array.length base in
    let rows = Array.concat [ base; vertex; flux ] in
    let rows = match baked with
      | None -> rows
      | Some ls ->
          let mask = Array.init x.Lp_extractor.labels (fun i -> List.mem i ls) in
          Array.map (fun r -> { Lp_extractor.sites = (Lp_extractor.resolved x mask r).Code.sites; guarded = [] }) rows in
    let u = nbase + extractor_bridge_vertex in
    rows.(u) <- { (rows.(u)) with Lp_extractor.sites = rows.(u).Lp_extractor.sites @ List.init nb (fun j -> (n + ne + j, Code.PX)) };
    let nrows = Array.length rows in
    let qubit i =
      if i < n then (let a = fold (Add (Var "dbase", Lit i)) in if port then QP a else QD a)
      else if i < n + ne then QP (fold (Add (Var "pbase", Lit (i - n))))
      else QP (Var (bq_formal (i - n - ne))) in
    let wk = "sw" in
    let out j = if j < nbase then BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1)
      else BQ (Rec, fold (Add (Var "xbase", Lit (j - nbase))), Lit 1) in
    let cell g = BQ (Rec, fold (Add (Var "gbase", Lit g)), Lit 1) in
    let opers = Array.map (fun (r : Lp_extractor.row) -> { Code.negative = false; sites = r.Lp_extractor.sites }) rows in
    let parts = Array.mapi (fun j h -> check_parts ~anc:(QG (wk, Lit j)) ~dq:qubit ~out:(out j) h) opers in
    let index = Hashtbl.create 2048 in
    for i = 0 to n + ne + nb - 1 do Hashtbl.replace index (qubit i) i done;
    let site q = match Hashtbl.find_opt index q with
      | Some i -> i | None -> refuse "%s: a ladder names %s, outside its slot" name (qubit_pretty q) in
    (* a row's ladder: each gate with its site, the Pauli it applies there and its guard *)
    let ladder j = let _, l, _ = parts.(j) in List.map (fun op ->
        let i, c = match op with
          | Op (G2 (g, a, b)) when a = QG (wk, Lit j) -> (site b, (match g with "CNOT" -> 'X' | "CY" -> 'Y' | _ -> 'Z'))
          | Op (G2 (_, a, _)) -> (site a, 'Z')
          | _ -> refuse "%s: a ladder holds a non-gate operation" name in
        (i, c, op, List.assoc_opt i rows.(j).Lp_extractor.guarded)) l in
    (* A guard ends a route (P4, C4, the VM's protocol rule), so a gate under a guard is routed on its own and is
       kept out of the round's one run: the vertex checks' data gates come before the run and the deformed
       checks' edge gates after it.  The round is then its rows one after another with the vertex checks first:
       on a data site its vertex check precedes every check of the other letter, on an edge the two vertex
       checks precede the flux rows and the deformed checks; the run's order (`layer_ladders`) places the
       vertex checks first.  C2 reads the order from the body. *)
    let vertex_row j = j >= nbase && j < nbase + Array.length vertex in
    let guarded_of pred = List.concat_map (fun j ->
        if not (pred j) then [] else
        List.filter_map (fun (_, _, op, g) -> Option.map (fun g -> Guard ([ cell g ], op)) g) (ladder j)) (List.init nrows Fun.id) in
    Array.iteri (fun j (r : Lp_extractor.row) ->
        if r.Lp_extractor.guarded <> [] && not (vertex_row j) && j >= nbase then refuse "%s: a flux row under a guard" name) rows;
    let before = guarded_of vertex_row and after = guarded_of (fun j -> j < nbase) in
    let free j = List.filter_map (fun (i, c, op, g) -> if g = None then Some (i, c, op) else None) (ladder j) in
    let support_key j = match Code.support opers.(j) with [] -> 0 | l -> List.fold_left min max_int l in
    let first = List.filter vertex_row (List.init nrows Fun.id) and rest = List.filter (fun j -> not (vertex_row j)) (List.init nrows Fun.id) in
    let by f = List.stable_sort (fun a b -> compare (f a) (f b)) rest in
    let candidates = List.map (fun l -> first @ l)
        [ rest; List.rev rest; by support_key; by (fun j -> - support_key j);
          by (fun j -> (Code.uniform_kind opers.(j) = Some Code.PZ, support_key j));
          by (fun j -> (Code.uniform_kind opers.(j) = Some Code.PX, support_key j)) ] in
    let order, placed = layer_ladders opers candidates free in
    let body = seq_all (Def (wk, Lit nrows, GPhys)
                        :: List.concat_map (fun j -> let p, _, _ = parts.(j) in p) order
                        @ before
                        @ List.map (fun (_, _, op) -> op) placed
                        @ after
                        @ List.concat_map (fun j -> let _, _, m = parts.(j) in m) order) in
    let bqs = List.init nb bq_formal in
    Hashtbl.replace window_units name
      { wu_rows = nrows; wu_n = n; wu_more = 0; wu_pancilla = ne; wu_bridges = nb; wu_port = port; wu_bqbase = None
      ; wu_bands = [ ("cbase", nbase) ]
      ; wu_facts = ("wtop", "pbase", Lit ne) :: List.concat_map (fun q -> [ ("wtop", q, Lit 1); (q, "pbase", Lit ne) ]) bqs
      ; wu_optional = [] };
    Hashtbl.replace extractor_unit_records name
      (("xbase", nrows - nbase) :: (if baked = None then [ ("gbase", Array.length x.Lp_extractor.guards) ] else []));
    (* a call is a round of its block, for the listing's demand (L2), as a lattice unit's of its blocks *)
    Hashtbl.replace lattice_block_units name [ port ];
    Hashtbl.replace dispatch_units name
      { uname = name
      ; uformals = [ "dbase"; "pbase"; "cbase"; "wtop" ] @ bqs @ [ "xbase" ] @ (if baked = None then [ "gbase" ] else [])
      ; ubody = body; uprogram = false };
    extractor_certs :=
      { xc_unit = name; xc_ext = x; xc_baked = baked
      ; xc_rows = Array.mapi (fun j (r : Lp_extractor.row) ->
            (QG (wk, Lit j), List.map (fun (i, p) -> (qubit i, p)) r.Lp_extractor.sites,
             List.map (fun (i, g) -> (qubit i, g)) r.Lp_extractor.guarded, out j)) rows
      ; xc_cell = cell } :: !extractor_certs
  end;
  name

(* The XOR of source cells at the given offsets of [base], into [dst]: one parity over the offsets, read from a
   listing table unless they are one run.  No offset: the cell is written 0, as the parity of one cell under the
   mask 0 ([any]: a source cell of the slot).  [at]: the least offset as an index (in a loop over a run of
   slots it moves with the slot). *)
let source_parity ?(at : int -> idx = fun o -> Lit o) (e : env) ~(base : idx) ~(any : int) (offsets : int list) (dst : band) : prog =
  let v = fresh e "rv_parity" in
  match List.sort_uniq compare offsets with
  | [] -> Op (Parity (v, Lit 1, Lit 0, [ BS (Qppm_ast.C, fold (Add (base, at any))) ], dst, Lit 1))
  | lo :: _ as offs ->
      let k = List.length offs and hi = List.fold_left max lo offs in
      if k = 1 then Op (Parity (v, Lit 1, Lit 1, [ BS (Qppm_ast.C, fold (Add (base, at lo))) ], dst, Lit 1))
      else if hi - lo + 1 = k then Op (Parity (v, Lit k, Lit 1, [ BS (Qppm_ast.C, fold (Add (base, Add (at lo, Var v)))) ], dst, Lit k))
      else
        let name = content_table "extractorOffs" (Array.of_list (List.map (fun o -> o - lo) offs)) in
        Op (Parity (v, Lit k, Lit 1, [ BS (Qppm_ast.C, fold (Add (base, Add (at lo, Arr (name, Var v))))) ], dst, Lit k))

let expand_extractor_merge (e : env) (tgt : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : prog option =
  if not (!extractors && !layered_windows) || e.families <> None then None else
  match m.Qec_ast.mfan with
  | Some fn when fn.Qec_ast.finput && fn.Qec_ast.frec = None && not (is_port fn.Qec_ast.ffactor) ->
      let letter = fn.Qec_ast.ffactor.Qec_ast.lkind in
      let fixed = List.map (fun (f : Qec_ast.lfactor) -> match fold f.Qec_ast.logical with Lit j -> Some (f, j) | _ -> None) tgt in
      (match labelled_members fn, fn.Qec_ast.fsrc, fold fn.Qec_ast.flo with
       | Some members, Some src, Lit flo
         when letter <> Qppm_ast.Y
              && List.for_all (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lkind = letter && f.Qec_ast.lsel = None && is_port f) tgt
              && List.for_all (fun x -> x <> None) fixed ->
           (match extractor_for e letter with
            | Some x when List.for_all (fun (_, _, j) -> j < x.Lp_extractor.labels) members
                          && List.for_all (function Some (_, j) -> j < x.Lp_extractor.labels | None -> false) fixed ->
                let fixed = List.filter_map Fun.id fixed in
                let r = rounds_of e in
                require_width "canonical surgery ancilla" m.manc (Lit 1);
                require_width "canonical surgery check workspace" m.mcheck_anc (Lit (2 * r));
                require_width "canonical surgery outcomes" m.mout (Lit (2 * r));
                let ne = Array.length x.Lp_extractor.edges and ng = Array.length x.Lp_extractor.guards in
                (* the slots: the fixed factors' blocks in the product's order, then the members' blocks upwards *)
                let fixed_blocks = List.fold_left (fun acc ((f : Qec_ast.lfactor), j) ->
                    let k = Sysc_lin.canon_key f.Qec_ast.patch in
                    if List.mem_assoc k acc then List.map (fun (k', (f', js)) -> if k' = k then (k', (f', js @ [ j ])) else (k', (f', js))) acc
                    else acc @ [ (k, (f, [ j ])) ]) [] fixed in
                let blocks = List.sort_uniq compare (List.map (fun (_, b, _) -> b) members) in
                let nfixed = List.length fixed_blocks in
                let ns = nfixed + List.length blocks in
                let cell v = BS (Qppm_ast.C, fold (Add (src, Lit (v - flo)))) in
                let slots = Array.of_list (
                    List.mapi (fun s (_, ((f : Qec_ast.lfactor), js)) ->
                        let js = List.sort_uniq compare js in
                        { xs_factor = { f with Qec_ast.logical = Lit 0 }; xs_labels = List.map (fun j -> (j, None)) js; xs_block = None
                        ; xs_unit = extractor_unit x ~port:true ~baked:(Some js) ~left:(s > 0) ~right:(s < ns - 1); xs_guards = 0 }) fixed_blocks
                    @ List.mapi (fun i b ->
                        let s = nfixed + i in
                        { xs_factor = { fn.Qec_ast.ffactor with Qec_ast.patch = Lit b; logical = Lit 0 }
                        ; xs_labels = List.filter_map (fun (v, b', j) -> if b' = b then Some (j, Some (cell v)) else None) members
                        ; xs_block = Some b
                        ; xs_unit = extractor_unit x ~port:false ~baked:None ~left:(s > 0) ~right:(s < ns - 1); xs_guards = i * ng }) blocks) in
                Array.iter (fun sl -> if List.mem_assoc sl.xs_unit e.qec_gadgets then refuse "gadget `%s` shadows an extractor's round unit" sl.xs_unit) slots;
                let xg = fresh e "ext" and cells = fresh e "extg" and s = fresh e "rv_s" in
                (* the guards' cells of a slot of members: each the parity of its labels' source cells.  A run of
                   slots is one loop, a trip a slot: a trip writes its slot's cells, which lie together, and reads
                   source cells (a loop a guard would write every slot's cell of one guard, cells a slot's width
                   apart, which the scheduler and the VM read as one range) *)
                let per = Array.of_list (List.map (fun b ->
                    List.sort compare (List.filter_map (fun (v, b', j) -> if b' = b then Some (j, v - flo) else None) members)) blocks) in
                let barr = Array.of_list blocks in
                let nm = Array.length barr in
                let step i =
                  if barr.(i + 1) <> barr.(i) + 1 || List.map fst per.(i) <> List.map fst per.(i + 1) then None
                  else match List.sort_uniq compare (List.map2 (fun (_, a) (_, b) -> b - a) per.(i) per.(i + 1)) with
                    | [ d ] -> Some d | _ -> None in
                let rec runs_from i acc =
                  if i >= nm then List.rev acc else
                  let rec extend j d =
                    if j + 1 >= nm then (j, d) else
                    match step j, d with
                    | Some d', None -> extend (j + 1) (Some d')
                    | Some d', Some d0 when d' = d0 -> extend (j + 1) d
                    | _ -> (j, d) in
                  (* the first slot of the product is no part of a run: no bridge comes before it *)
                  let j, d = if nfixed + i = 0 then (i, None) else extend i None in
                  runs_from (j + 1) ((i, j - i + 1, Option.value ~default:0 d) :: acc) in
                let member_runs = runs_from 0 [] in
                let guards = List.concat_map (fun (i0, len, d) ->
                    let any = match per.(i0) with (_, o) :: _ -> o | [] -> 0 in
                    let offsets ls = List.filter_map (fun j -> List.assoc_opt j per.(i0)) ls in
                    if len = 1 then
                      Array.to_list (Array.mapi (fun g ls ->
                          source_parity e ~base:src ~any (offsets ls) (BI (cells, Lit (i0 * ng + g), Lit 1))) x.Lp_extractor.guards)
                    else begin
                      let t = fresh e "rv_slot" in
                      Hashtbl.replace independent_binders t ();
                      let at o = if d >= 0 then Add (Lit o, Mul (Lit d, Var t)) else Sub (Lit o, Mul (Lit (- d), Var t)) in
                      [ For (t, Lit 0, Lit len, seq_all (Array.to_list (Array.mapi (fun g ls ->
                            source_parity ~at e ~base:src ~any (offsets ls)
                              (BI (cells, fold (Add (Lit (i0 * ng + g), Mul (Lit ng, Var t))), Lit 1))) x.Lp_extractor.guards))) ]
                    end) member_runs in
                (* the helper's own check, a round: outcome bit 1 *)
                let gh, oh = anc_group e m.manc and gc, oc = anc_group e m.mcheck_anc in
                let helper = QG (gh, oh) in
                let c1 = QG (gc, fold (Add (oc, Add (Mul (Var s, Lit 2), Lit 1)))) in
                let out j = BQ (Rec, fold (Add (m.mout.lo, Add (Mul (Var s, Lit 2), Lit j))), Lit 1) in
                let helper_rounds = For (s, Lit 0, Lit r,
                    seq_all [ Op (G1 ("H", c1)); Op (G2 ("CNOT", c1, helper)); Op (Meas (Sys_ast.BX, c1, out 1)) ]) in
                e.seam <- Some { helper; parity = BQ (Rec, fold (Add (m.mout.lo, Lit (2 * (r - 1)))), Lit 2)
                               ; target = tgt; mname = Some m.mname; fan = m.Qec_ast.mfan; more_helpers = []; lattice = None };
                let xm = { xm_ext = x; xm_slots = slots; xm_group = xg; xm_cells = cells; xm_rounds = r; xm_out = m.mout
                         ; xm_binder = s; xm_runs = List.map (fun (i0, len, d) -> (nfixed + i0, len, d)) member_runs; xm_syn = None } in
                Hashtbl.replace extractor_merges (e.unit_name, m.mname) xm;
                let opened = seq_all (Def (xg, Lit (ns * ne + ns - 1), GPhys)
                                      :: (if blocks = [] then [] else [ IDef (cells, Lit (List.length blocks * ng), Rec) ])
                                      @ guards @ [ helper_rounds ]) in
                extractor_emitted := { xe_unit = e.unit_name; xe_name = m.mname; xe_merge = xm; xe_open = opened; xe_rounds = Skip; xe_split = Skip; xe_binders = [ s ] }
                                     :: !extractor_emitted;
                Some opened
            | _ -> None)
       | _ -> None)
  | _ -> None

(* the statements of the merge [name] of this unit, as emitted *)
let extractor_record (e : env) (name : string) : ext_emitted =
  List.find (fun x -> x.xe_unit = e.unit_name && x.xe_name = name) !extractor_emitted

let expand_extractor_extract (e : env) (rounds : idx) (st : Qec_ast.extract_site) : prog option =
  match e.seam with
  | Some { mname = Some name; fan = Some fn; target; _ }
    when st.Qec_ast.eblk.Qec_ast.fam = name && Hashtbl.mem extractor_merges (e.unit_name, name) ->
      let xm = Hashtbl.find extractor_merges (e.unit_name, name) in
      let x = xm.xm_ext in
      if xm.xm_syn <> None then refuse "%s: the merge `%s` is extracted twice" e.unit_name name;
      let r = match fold rounds with
        | Lit r when r = xm.xm_rounds -> r
        | r -> refuse "%s: the merge `%s` is extracted over %s rounds, measured over %d" e.unit_name name (pp r) xm.xm_rounds in
      if st.Qec_ast.ephase <> None then refuse "%s: a check phase on the extraction of a merge measured by an extractor" e.unit_name;
      let plan = match Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name:(Some name) ~last_parents:(Some target) (Some st) with
        | Ok p -> p | Error m -> refuse "%s" m in
      let parents, nparents = Qec_extraction_targets.slots plan in
      let plo, nb = match st.Qec_ast.erange with
        | Some (fam, b) when fam = fn.Qec_ast.ffactor.Qec_ast.lfam ->
            (match fold b.Qec_ast.lo, fold b.Qec_ast.hi with
             | Lit lo, Lit hi when hi > lo -> (lo, hi - lo)
             | _ -> refuse "%s: the extraction of a merge measured by an extractor names its members' blocks by a literal range" e.unit_name)
        | _ -> refuse "%s: the extraction of a merge measured by an extractor is `over` its members' blocks" e.unit_name in
      let per = per_round e in
      let nparents = match fold nparents with
        | Lit k -> k | _ -> refuse "%s: the extraction's parent blocks are not a literal count" e.unit_name in
      require_width "extraction syndrome band" st.Qec_ast.edst (Lit ((nparents + nb) * r * per));
      let work = fresh e "w" in
      let wdef = match st.Qec_ast.eanc with
        | Some b -> require_width "extraction workspace band" b (Lit ((nparents + nb) * r * per)); Def (work, width_of b, GFrame)
        | None -> Def (work, Lit ((nparents + nb) * r * per), GFrame) in
      let cbase = fold (Add (qframe e Syn, st.Qec_ast.edst.Qec_ast.lo)) in
      (* a slot's place among the blocks of the declared band *)
      let prefix_of (sl : ext_slot) = match sl.xs_block with
        | Some b ->
            if b < plo || b >= plo + nb then refuse "%s: block %d of the product is outside the extraction's range" e.unit_name b;
            nparents + (b - plo)
        | None ->
            (match List.find_opt (fun ((f : Qec_ast.lfactor), _, _) ->
                 is_port f = is_port sl.xs_factor && Sysc_lin.canon_key f.Qec_ast.patch = Sysc_lin.canon_key sl.xs_factor.Qec_ast.patch) parents with
             | Some (_, first, prefix) ->
                 (match fold first, fold prefix with
                  | Lit 1, Lit p -> p
                  | _ -> refuse "%s: a fixed factor's block is not a present parent of the extraction" e.unit_name)
             | None -> refuse "%s: a fixed factor's block is no parent of the extraction" e.unit_name) in
      let ns = Array.length xm.xm_slots in
      let ne = Array.length x.Lp_extractor.edges in
      let extra = Lp_extractor.vertices x + Array.length x.Lp_extractor.flux in
      let syn = fresh e "exts" and rr = fresh e "rv_r" in
      xm.xm_syn <- Some syn;
      let band = Var (base_var xm.xm_group) in
      let call s (sl : ext_slot) =
        let p = prefix_of sl in
        Call (sl.xs_unit,
          [ block_base e sl.xs_factor
          ; fold (Add (band, Lit (s * ne)))
          ; fold (Add (cbase, Add (Lit (p * r * per), Mul (Var rr, Lit per))))
          ; fold (Add (band, Lit (ns * ne + ns - 1))) ]
          @ (if s > 0 then [ fold (Add (band, Lit (ns * ne + s - 1))) ] else [])
          @ (if s < ns - 1 then [ fold (Add (band, Lit (ns * ne + s))) ] else [])
          @ [ fold (Add (Var (base_var syn), Add (Lit (s * r * extra), Mul (Var rr, Lit extra)))) ]
          @ (if sl.xs_block <> None then [ fold (Add (Var (base_var xm.xm_cells), Lit sl.xs_guards)) ] else [])) in
      (* the blocks of the range that hold no member, and the parents that are no slot: their own rounds *)
      let taken = Array.to_list (Array.map prefix_of xm.xm_slots) in
      let helper_of f = round_helper_name ~port:(is_port f) None in
      let plain f p =
        let helper = helper_of f in
        use_helper e helper;
        Call (helper,
          [ block_base e f
          ; fold (Add (Var (base_var work), Mul (Add (Mul (Var rr, Lit (nparents + nb)), Lit p), Lit per)))
          ; fold (Add (cbase, Add (Lit (p * r * per), Mul (Var rr, Lit per)))) ]) in
      let others =
        List.filter_map (fun ((f : Qec_ast.lfactor), first, prefix) -> match fold first, fold prefix with
            | Lit 1, Lit p when not (List.mem p taken) -> Some (plain f p)
            | Lit 1, Lit _ | Lit 0, _ -> None
            | _ -> refuse "%s: a parent block of the extraction is present under a condition" e.unit_name) parents
        @ List.filter_map (fun i ->
            let p = nparents + i in
            if List.mem p taken then None
            else Some (plain { fn.Qec_ast.ffactor with Qec_ast.patch = Lit (plo + i); logical = Lit 0 } p)) (List.init nb Fun.id) in
      (* Two neighbouring slots' units both hold their bridge in the round's route, so one follows the other; the
         even slots are called first and the odd ones after them, and no slot waits for more than its neighbours *)
      let calls = Array.to_list (Array.mapi call xm.xm_slots) in
      let alternate = List.filteri (fun s _ -> s mod 2 = 0) calls @ List.filteri (fun s _ -> s mod 2 = 1) calls in
      let rounds_loop = For (rr, Lit 0, Lit r, seq_all (alternate @ others)) in
      (* the invented band's decode, a slot a job, then each round's outcome: the parity of its vertex checks *)
      let nv = Lp_extractor.vertices x in
      let pv = fresh e "rv_extp" in
      let tail = seq_all (
          List.init ns (fun s -> Op (Decode (Lit r, [ BI (syn, Lit (s * r * extra), Lit (r * extra)) ], None)))
          @ [ For (xm.xm_binder, Lit 0, Lit r,
                Op (Parity (pv, Lit ns, Lit 1,
                            [ BI (syn, fold (Add (Mul (Var pv, Lit (r * extra)), Mul (Var xm.xm_binder, Lit extra))), Lit nv) ],
                            BQ (Rec, fold (Add (xm.xm_out.Qec_ast.lo, Mul (Var xm.xm_binder, Lit 2))), Lit 1), Lit (ns * nv)))) ]) in
      let emitted = seq_all [ wdef; IDef (syn, Lit (ns * r * extra), Rec); rounds_loop; tail ] in
      let record = extractor_record e name in
      record.xe_rounds <- emitted; record.xe_binders <- rr :: record.xe_binders;
      Some emitted
  | _ -> None

let expand_extractor_split (e : env) (name : string option) : prog =
  match Option.bind name (fun n -> Option.map (fun xm -> (n, xm)) (Hashtbl.find_opt extractor_merges (e.unit_name, n))) with
  | None -> Skip
  | Some (name, xm) ->
      Hashtbl.remove extractor_merges (e.unit_name, name);
      if xm.xm_syn = None then refuse "%s: the merge `%s` is split before its extraction" e.unit_name name;
      let x = xm.xm_ext in
      let ns = Array.length xm.xm_slots and ne = Array.length x.Lp_extractor.edges in
      let width = ns * ne + ns - 1 in
      let ro = fresh e "extr" and bg = fresh e "extb" and tg = fresh e "extt" and v = fresh e "rv_read" in
      let reads = For (v, Lit 0, Lit width, Op (Meas (Sys_ast.BZ, QG (xm.xm_group, Var v), BI (ro, Var v, Lit 1)))) in
      let decode = Op (Decode (Lit 1, [ BI (ro, Lit 0, Lit width) ], None)) in
      let paths = Lp_extractor.paths x ~root:extractor_bridge_vertex in
      let sites = Lp_extractor.conjugate_sites x in
      let letter = x.Lp_extractor.letter in
      let ng = Array.length x.Lp_extractor.guards in
      (* The corrections.  The path from the first slot's bridging vertex to a vertex of slot s is the bridges
         before s, then the path inside s: a record a slot for the parity of the first (`bg`), a record a slot
         and vertex for the second (`tg`), and for each logical and each site its conjugate meets the logical's
         row twice, under the site's guard and each of the two records.  A run of slots is one loop, a trip a
         slot: its trips are on different blocks and write records that lie together. *)
      let vs = List.sort_uniq compare (List.filter (fun v -> paths.(v) <> []) (List.concat_map (List.map fst) (Array.to_list sites))) in
      let nvt = max 1 (List.length vs) in
      let vi v = let rec go i = function [] -> assert false | w :: r -> if w = v then i else go (i + 1) r in go 0 vs in
      let before =
        if ns < 2 then [] else begin
          let sv = fresh e "rv_slot" in
          Hashtbl.replace independent_binders sv ();
          [ For (sv, Lit 1, Lit ns,
                 Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ BI (ro, Lit (ns * ne), Var sv) ], BI (bg, Var sv, Lit 1), Var sv))) ]
        end in
      (* the statements of the slots [s0, s0 + len): [slot] the slot as an index, [guard] a guard's cell or its
         value, [factor] a logical's row on the slot's block *)
      let group ~(slot : idx) ~(guard : int -> [ `Cell of band | `Value of bool ]) ~(factor : int -> Qec_ast.lfactor) : prog list =
        let wrap p = p in
        let inside = List.map (fun v ->
            wrap (parity_of_bits ~sparse:true e ~at:(fun k len -> BI (ro, fold (Add (Mul (slot, Lit ne), k)), len)) paths.(v)
                    (BI (tg, fold (Add (Mul (slot, Lit nvt), Lit (vi v))), Lit 1)))) vs in
        let frame i (records : band list) =
          let f = factor i in
          check_family e f;
          let port = is_port f in
          let code = factor_code e f in
          let helper = frame_name ?tag:(code_tag code) letter ~port [] in
          need_helper (lazy (frame_helper code letter ~port [])) helper;
          wrap (Guard (records, Call (helper, [ Lit i; block_base e f ]))) in
        let frames = List.concat (Array.to_list (Array.mapi (fun i l -> List.concat_map (fun (v, g) ->
            match guard g with
            | `Value false -> []
            | c ->
                let cell = match c with `Cell b -> [ b ] | `Value _ -> [] in
                (if paths.(v) = [] then [] else [ frame i (BI (tg, fold (Add (Mul (slot, Lit nvt), Lit (vi v))), Lit 1) :: cell) ])
                @ (if fold slot = Lit 0 then [] else [ frame i (BI (bg, slot, Lit 1) :: cell) ])) l) sites)) in
        inside @ frames in
      let fixed_groups = List.concat (Array.to_list (Array.mapi (fun s (sl : ext_slot) ->
          match sl.xs_block with
          | Some _ -> []
          | None ->
              let value = Lp_extractor.guard_values x (Array.init x.Lp_extractor.labels (fun i -> List.mem_assoc i sl.xs_labels)) in
              group ~slot:(Lit s) ~guard:(fun g -> `Value value.(g))
                ~factor:(fun i -> { sl.xs_factor with Qec_ast.logical = Lit i; lkind = letter })) xm.xm_slots)) in
      let run_groups = List.concat_map (fun (s0, len, _) ->
          let sl = xm.xm_slots.(s0) in
          if len = 1 then
            group ~slot:(Lit s0) ~guard:(fun g -> `Cell (BI (xm.xm_cells, Lit (sl.xs_guards + g), Lit 1)))
              ~factor:(fun i -> { sl.xs_factor with Qec_ast.logical = Lit i; lkind = letter })
          else begin
            let t = fresh e "rv_slot" in
            Hashtbl.replace independent_binders t ();
            let outer = e.loops in
            e.loops <- (t, Lit 0, Lit len) :: outer;
            Fun.protect ~finally:(fun () -> e.loops <- outer) (fun () ->
                [ For (t, Lit 0, Lit len, seq_all (
                      group ~slot:(Add (Lit s0, Var t))
                        ~guard:(fun g -> `Cell (BI (xm.xm_cells, fold (Add (Lit (sl.xs_guards + g), Mul (Lit ng, Var t))), Lit 1)))
                        ~factor:(fun i -> { sl.xs_factor with Qec_ast.patch = fold (Add (sl.xs_factor.Qec_ast.patch, Var t)); logical = Lit i; lkind = letter }))) ])
          end) xm.xm_runs in
      (* The two groups of parities are defined before the readout band, so that they lie below it: a parity over
         a path reads the band by offsets of a listing table, a read whose upper end the scheduler does not
         evaluate, and it would follow every write above the band's base *)
      let groups = (if ns < 2 then [] else [ IDef (bg, Lit ns, Rec) ]) @ [ IDef (tg, Lit (ns * nvt), Rec) ] in
      let emitted = seq_all (groups @ IDef (ro, Lit width, Rec) :: reads :: decode :: before @ fixed_groups @ run_groups) in
      (extractor_record e name).xe_split <- emitted;
      emitted

let () =
  extractor_merge := expand_extractor_merge;
  extractor_extract := expand_extractor_extract;
  extractor_split := expand_extractor_split

(* ---- a cat-state measurement (docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, A) ----

   `CAT W = catmeasure P0 & P1 .. on F[e] with ancilla[..) rounds=R -> c[..) ..`: R cycles; in each,
   every product's cat cycle (`Sysc_cat_measure.cycle`) and then one round of the block's checks (the
   block's round helper, as a re-encoding calls it). After the cycles: the decode of the block's
   syndrome, the decode of the cats' bits, and for each product its outcome bit, the parity of the last
   cycle's value bits.

   A factor with a symbolic logical qubit is dispatched as `factor_cases` dispatches a merge's: one
   alternative a case, each under its 0/1 presence, and the declaration must give a representative of
   every case. The certificate is run here on every case (A-C1 and A-C2 for the declaration, A-C3 for
   every two alternatives of two products that the presences do not exclude). The cat qubits of a cycle
   are requested by it, so the statement's ancilla band is only checked for its width, 2 W a product. *)
let cat_decls () : Qec_ast.cat_decl list =
  List.filter_map (function Qec_ast.SCat d -> Some d | _ -> None) !file_surgery

(* `frame clifford` (Qec_ast.CliffordFrame), set below with the premise layer: the premise `clifford_frame` *)
let expand_clifford_frame : (env -> Qec_ast.ltarget -> prog) ref =
  ref (fun _ _ -> refuse "a run-time Clifford frame (`frame clifford`) lowers to the premise clifford_frame")

(* [via]: `catmeasure ... via frame`, each part's cat as wide as its declaration's weight, the bound of
   the representative the block's run-time frame selects (its sites are the catalog's representative of
   the product as written, so the coupling's qubits are those of the frame-free product). *)
let expand_cat_measure (e : env) ?(via = false) ~(cats : string list) ~(wname : string) ~(products : Qec_ast.ltarget list)
    ~(blocks : (string * idx) list) ~(stitch : int) ~(anc : Qec_ast.band) ~(rounds : idx) ~(out : Qec_ast.band) : prog =
  let where = Printf.sprintf "%s: catmeasure `%s`" e.unit_name wname in
  if products = [] then refuse "%s measures no product" where;
  (match blocks with
   | [ _ ] -> ()
   | [ (fa, pa); (fb, pb) ] ->
       (* two blocks of one family are different when their indices differ by a nonzero number: their
          difference folds to one, or one is the other plus a number, or the other less a number
          while the other is not 0 over the statement's loops (x - c is x only at x = 0: a lane's
          relay, `(q + 65)/4 - 17` beside `(q + 65)/4`, which is at least 16) *)
       let least x =
         let ib = List.map (fun (v, lo, hi) -> (v, (lo, hi))) e.loops in
         try Option.map fst (Code_layout.interval ib (fold x)) with _ -> None in
       let apart x y = match fold y with
         | Sub (x', Lit c) when c > 0 && fold x' = fold x ->
             (match least x with Some l -> l >= 1 | None -> false)
         | Add (x', Lit c) when c > 0 && fold x' = fold x -> true
         | Add (Lit c, x') when c > 0 && fold x' = fold x -> true
         | _ -> false in
       (* or the prover orders them under the unit's carried `requires` and the loops around the
          statement (`I[1]` beside `I[(16 - q)/20]`, which is 0 at every q), a value the `requires`
          pin first put in (a copy of the square's step runs at si = 126 alone); or they are
          (x + c1)/n and (x + c2)/n with c1 and c2 at least n apart *)
       let pairs = match Hashtbl.find_opt unit_requires e.unit_name with
         | Some r -> (try Sysc_lin.ge_pairs r with _ -> []) | None -> [] in
       let pinned = List.filter_map (fun (x, y) -> match fold x, fold y with
           | Var v, Lit k when List.exists (fun (x', y') -> fold x' = Lit k && fold y' = Var v) pairs -> Some (v, Lit k)
           | _ -> None) pairs in
       let pin x = if pinned = [] then fold x else fold (subst_idx pinned x) in
       (* or the statement is in the arm the cat-measure pass made for their being different: a loop
          of one trip where `[pa = pb]` is 0 (Cat_measure_pass, `by_classes`) *)
       let guarded = let arm x y = fold (Qec_ast.idx_equal (Qec_ast.idx_equal x y) (Lit 0)) in
         let candidates = [ arm pa pb; arm pb pa ] in
         List.exists (fun (_, lo, hi) -> fold lo = Lit 0 && List.mem (fold hi) candidates) e.loops in
       let pa, pb = pin pa, pin pb in
       let hyps = List.map (fun (x, y) -> (y, x)) pairs
         @ List.concat_map (fun (v, lo, hi) -> [ (lo, Var v); (Add (Var v, Lit 1), hi) ]) e.loops in
       let below x y = try Nat_inequality.le ~hyps ~monus:true (Add (x, Lit 1)) y with _ -> false in
       let shifted x = match fold x with
         | Div (a, Lit n) when n > 0 -> (match fold a with
             | Add (b, Lit c) | Add (Lit c, b) -> Some (b, c, n)
             | b -> Some (b, 0, n))
         | _ -> None in
       (* A/n and B/n differ where A + n <= B: B/n >= A/n + 1 (the square step's
          (q + si + 1)/4 and (2·si + q + 1)/4 under 126 <= si) *)
       let spaced = match shifted pa, shifted pb with
         | Some (b, c, n), Some (b', c', n') when b = b' && n = n' && abs (c - c') >= n -> true
         | _ -> (match fold pa, fold pb with
             | Div (a, Lit n), Div (b, Lit n') when n = n' && n > 0 ->
                 let le x y = try Nat_inequality.le ~hyps ~monus:true x y with _ -> false in
                 le (Add (a, Lit n)) b || le (Add (b, Lit n)) a
             | _ -> false) in
       if String.equal fa fb && not (guarded || apart pa pb || apart pb pa || spaced || below pa pb || below pb pa)
          && (match fold (Sub (pa, pb)), fold (Sub (pb, pa)) with
              | Lit 0, Lit 0 -> true
              | Lit _, _ | _, Lit _ -> false
              | _ -> true) then
         refuse "%s: its two blocks are not shown to be different" where
   | _ -> refuse "%s measures on one block or on two" where);
  if List.length cats <> List.length blocks then
    refuse "%s names %d cats for %d blocks" where (List.length cats) (List.length blocks);
  let on (fam, patch) (f : Qec_ast.lfactor) = String.equal f.Qec_ast.lfam fam && lit_eq f.Qec_ast.patch patch in
  List.iter (List.iter (fun (f : Qec_ast.lfactor) ->
      if f.Qec_ast.lsel <> None then refuse "%s: a factor under a record selector" where;
      if not (List.exists (fun b -> on b f) blocks) then
        refuse "%s: a factor outside the measured blocks" where)) products;
  (* each block: a factor that names it, its code and its declaration *)
  let sides = List.map2 (fun cat ((fam, patch) as b) ->
      let anchor = match List.find_opt (on b) (List.concat products) with
        | Some f -> f | None -> refuse "%s: no product has a factor on %s[%s]" where fam (pp (fold patch)) in
      let d = match List.find_opt (fun (d : Qec_ast.cat_decl) -> d.Qec_ast.cname = cat) (cat_decls ()) with
        | Some d -> d | None -> refuse "%s names the cat `%s`, which the file does not declare" where cat in
      let code = factor_code e anchor in
      (try ignore (Qec_cat_measure_certificate.check_decl [ code ] d)
       with Qec_cat_measure_certificate.Invalid m -> refuse "%s: %s" where m);
      (b, anchor, d, code)) cats blocks in
  let verify = match List.sort_uniq compare (List.map (fun (_, _, (d : Qec_ast.cat_decl), _) -> d.Qec_ast.cverify) sides) with
    | [ v ] -> v | _ -> refuse "%s: its cats declare different numbers of verification rounds" where in
  (* the cases of a part: every assignment of literal logical qubits to its factors *)
  let cases (d : Qec_ast.cat_decl) (t : Qec_ast.ltarget) : (idx * Qec_ast.cat_row) list =
    let rec go (fs : Qec_ast.lfactor list) : (idx * (Qppm_ast.pkind * int) list) list =
      match fs with
      | [] -> [ (Lit 1, []) ]
      | f :: rest ->
          let tails = go rest in
          List.concat_map (fun (present, j) ->
              List.map (fun (p, ops) -> (fold (Mul (present, p)), (f.Qec_ast.lkind, j) :: ops)) tails)
            (factor_cases e f) in
    let all = List.filter (fun (p, ops) ->
        fold p <> Lit 0 && List.length (List.sort_uniq compare (List.map snd ops)) = List.length ops) (go t) in
    if List.length all > 4096 then refuse "%s: a product has %d cases of its logical qubits" where (List.length all);
    List.map (fun (present, ops) ->
        match Qec_cat_measure_certificate.row_of d ops with
        | Some r -> (present, r)
        | None -> refuse "%s: the cat `%s` gives no representative of `%s`" where d.Qec_ast.cname
                    (Cat_measure_certificate.product_pretty ops)) all in
  (* a product: its parts, in the blocks' order *)
  let parts_of (t : Qec_ast.ltarget) =
    List.filter_map (fun (b, anchor, d, _) ->
        match List.filter (on b) t with
        | [] -> None
        | part -> Some (b, anchor, d, cases d part)) sides in
  let per_product = List.map parts_of products in
  (* A-C3 on every two alternatives of two products on one block *)
  let rec pairs = function
    | [] -> ()
    | a :: rest ->
        List.iter (fun b ->
            List.iter (fun (ba, _, _, ca) -> List.iter (fun (bb, _, _, cb) ->
                if ba = bb then
                  List.iter (fun (pa, ra) -> List.iter (fun (pb, rb) ->
                      if fold (Mul (pa, pb)) <> Lit 0 then
                        (try Qec_cat_measure_certificate.check_together ~where [ ra; rb ]
                         with Qec_cat_measure_certificate.Invalid m -> refuse "%s" m)) cb) ca) b) a) rest;
        pairs rest in
  pairs per_product;
  let two = List.filter (fun ps -> List.length ps = 2) per_product in
  if two <> [] && stitch < 1 then refuse "%s: a product on two blocks needs `stitch=K`" where;
  if two = [] && stitch <> 0 then refuse "%s: `stitch=` without a product on two blocks" where;
  let room = List.fold_left (fun n ps ->
      List.fold_left (fun n (_, _, (d : Qec_ast.cat_decl), _) -> n + 2 * d.Qec_ast.cweight) n ps
      + (if List.length ps = 2 then 2 * stitch else 0)) 0 per_product in
  let count = List.length products in
  require_width "catmeasure ancilla band" anc (Lit room);
  require_width "catmeasure outcome band" out (Lit (count + List.length two));
  let pre = release_held e in
  (* the cat of a part is as wide as its widest representative, or its declared weight `via frame` *)
  let part (_, anchor, (d : Qec_ast.cat_decl), cs) : Sysc_cat_measure.part =
    { Sysc_cat_measure.w = List.fold_left (fun m (_, (r : Qec_ast.cat_row)) -> max m (List.length r.Qec_ast.cgphysical))
          (if via then d.Qec_ast.cweight else 1) cs
    ; alternatives = List.map (fun (present, (r : Qec_ast.cat_row)) ->
          { Sysc_cat_measure.present; negative = r.Qec_ast.cgnegative
          ; sites = List.map (fun (l, q) -> (block_qubit e anchor q, Surgery_algebra.code_pauli l)) r.Qec_ast.cgphysical }) cs } in
  let parts = List.map (List.map part) per_product in
  let v = fresh e "rv_catround" in
  let bits = List.map (fun _ -> fresh e "catbits") products in
  let cycles = List.map2 (fun ps b ->
      Sysc_cat_measure.cycle ~fresh:(fresh e) ~when_present:(when_present e) ~verify ~stitch ~parts:ps ~bits:b ~at:(Var v))
      parts bits in
  (* each block's round of the cycle, into fresh invented syndrome bits. The rounds of one cycle
     work in one frame, a cycle after another: the allocations of a cycle then lie within its pitch *)
  let pitch = List.fold_left (fun n (_, _, _, code) -> n + Code.check_count code) 0 sides in
  let work = fresh e "w" in
  let rounds_of = List.mapi (fun i (_, anchor, _, code) ->
      let checks = Code.check_count code in
      let before = List.fold_left (fun n (_, _, _, c) -> n + Code.check_count c) 0 (List.filteri (fun j _ -> j < i) sides) in
      let helper = round_helper_name ?code:(code_tag code) ~port:(is_port anchor) None in
      use_helper e helper;
      let syn = fresh e "s" in
      ( [ IDef (syn, fold (Mul (rounds, Lit checks)), Syn) ]
      , Call (helper,
          [ block_base e anchor
          ; fold (Add (Var (base_var work), Add (Mul (Var v, Lit pitch), Lit before)))
          ; fold (Add (Var (base_var syn), Mul (Var v, Lit checks))) ])
      , decode_jobs ~per:checks e rounds syn (Lit 0) )) sides in
  let last = fold (Sub (rounds, Lit 1)) in
  let per ps = Sysc_cat_measure.bits_per_cycle ~verify ~stitch ps in
  let outcomes = List.mapi (fun j (ps, b) ->
      Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ Sysc_cat_measure.value_bits ~verify ~stitch ~parts:ps ~bits:b ~at:last ],
                  BQ (Rec, fold (Add (out.Qec_ast.lo, Lit j)), Lit 1), Lit (2 * Sysc_cat_measure.weight ps))))
      (List.combine parts bits) in
  (* the stitches of a product on two blocks: the parity of the first pair, over the cycles *)
  let flips = List.mapi (fun s (ps, b) ->
      let r = fresh e "rv_parity" in
      Op (Parity (r, rounds, Lit 1, [ Sysc_cat_measure.stitch_bits ~verify ~stitch ~parts:ps ~bits:b ~at:(Var r) ],
                  BQ (Rec, fold (Add (out.Qec_ast.lo, Lit (count + s))), Lit 1), fold (Mul (rounds, Lit 2)))))
      (List.filter (fun (ps, _) -> Sysc_cat_measure.stitched ps) (List.combine parts bits)) in
  seq pre (seq_all
    (Def (work, fold (Mul (rounds, Lit pitch)), GFrame) :: List.concat_map (fun (defs, _, _) -> defs) rounds_of
     @ List.map2 (fun ps b -> IDef (b, fold (Mul (rounds, Lit (per ps))), Syn)) parts bits
     @ [ For (v, Lit 0, rounds, seq_all (cycles @ List.map (fun (_, call, _) -> call) rounds_of)) ]
     @ List.map (fun (_, _, jobs) -> jobs) rounds_of
     @ List.map2 (fun ps b -> Op (Decode (rounds, [ BI (b, Lit 0, fold (Mul (rounds, Lit (per ps)))) ], None))) parts bits
     @ outcomes @ flips))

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
  | Qec_ast.Alloc (Qec_ast.ALogicalOf code, b) ->
      (* blocks of a declared code, numbered in LogicalAncilla's frame.  Their group is not a
         maintained patch: the VM charges patches to the one code of `LogicalAncilla`, so these
         blocks' rounds are the listing's own extractions. *)
      let w = width_of b and g = fresh e "p" in
      let n = (code_of_family e (Qec_ast.lanc_of code)).Code.n in
      Hashtbl.replace port_group_n g n;
      (match fold w with
       | Lit k -> for j = 0 to k - 1 do
           e.port <- (key "LogicalAncilla" (fold (Add (b.lo, Lit j))), (g, Lit (j * n))) :: e.port done;
           e.port_bands <- (fold b.lo, k, g) :: e.port_bands
       | _ -> e.port <- (key "LogicalAncilla" b.lo, (g, Lit 0)) :: e.port; e.port_bands <- (fold b.lo, -1, g) :: e.port_bands);
      Def (g, fold (Mul (w, Lit n)), GPhys)
  | Qec_ast.PrepPlus b ->
      let g, off = anc_group e b in
      let v = fresh e "rv_plus" in
      For (v, Lit 0, width_of b, Op (G1 ("H", QG (g, fold (Add (off, Var v))))))
  | Qec_ast.MergeOp (tgt, Some m) ->
      (match lattice_of e tgt m with
       | Some (t, edge, turned) ->
           (* held frames: written first where a block may coincide or a family's member may be one of
              theirs; folded into the product where they flip it *)
           let fam = Option.map (fun (fn : Qec_ast.fan) -> fn.Qec_ast.ffactor.Qec_ast.lfam) m.Qec_ast.mfan in
           let pre = release_held e ~keep:(fun h ->
               meets h tgt <> `Unknown
               && (match fam with
                   | Some f -> not (List.exists (fun (a : Qec_ast.lfactor) -> String.equal a.Qec_ast.lfam f) h.htgt)
                   | None -> true)) in
           let folds = List.filter_map (fun h -> if meets h tgt = `Flip then Some h.hcond else None) e.held in
           seq pre (expand_lattice_merge ~folds e t edge turned tgt m)
       | None -> seq (release_held e ~keep:(fun h -> meets h tgt = `Pass)) (expand_merge e tgt m))
  | Qec_ast.MergeOp (_, None) -> refuse "merge requires an explicit canonical-product descriptor"
  | Qec_ast.Extract (rounds, site) ->
      (match e.seam with
       | Some { lattice = Some l; _ } when l.lsyn = None -> expand_lattice_extract e l rounds site
       | _ -> expand_extract e rounds site)
  | Qec_ast.Split site ->
      (match e.seam with
       | Some { lattice = Some l; _ } -> expand_lattice_split e l site
       | _ -> expand_split e site)
  | Qec_ast.Decode (_, None) -> refuse "decode requires an explicit record band"
  | Qec_ast.Decode (rounds, Some (Qec_ast.CSyn, b)) when window_of_syndrome e b <> None ->
      let n, w = Option.get (window_of_syndrome e b) in
      Sysc_ir.timed_hook ("window decode " ^ n) (fun () -> census ("decode " ^ n) (decode_window e rounds n w))
  | Qec_ast.Decode (rounds, Some (reg, b)) ->
      (* an open lattice merge's: held for its split *)
      let hold p = match e.seam with
        | Some { lattice = Some l; _ } when l.lsyn <> None -> l.ldecodes <- l.ldecodes @ [ p ]; Skip
        | _ -> p in
      hold @@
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
  | Qec_ast.CondFrame (sels, tgt) ->
      (match sel_bands e sels with
       | [ cond ] when !defer_frames && List.for_all (fun (f : Qec_ast.lfactor) -> f.Qec_ast.lsel = None) tgt ->
           e.held <- e.held @ [ { hcond = cond; htgt = tgt; hemit = frame_ops e [ cond ] } ]; Skip
       | reads -> frame_ops e reads tgt)
  | Qec_ast.MeasLogical (f, b) ->
      (* the readout ends the block: a held frame on it that commutes with the readout ends with it, one that
         does not (or may be on it, or on another of its logicals) is written first *)
      let pre = release_held e ~keep:(fun h -> List.for_all (fun (a : Qec_ast.lfactor) ->
          match logical_rel ~block_only:true a f with
          | LApart -> true
          | LSame -> logical_rel a f = LSame && a.Qec_ast.lkind = f.Qec_ast.lkind
          | LUnknown -> false) h.htgt) in
      e.held <- List.filter_map (fun h ->
          match List.filter (fun (a : Qec_ast.lfactor) -> logical_rel ~block_only:true a f <> LSame) h.htgt with
          | [] -> None | rest -> Some { h with htgt = rest }) e.held;
      seq pre (expand_measure e f b)
  | Qec_ast.Transversal { tgate; tblocks } -> expand_transversal e tgate tblocks
  | Qec_ast.TransversalFan { ugate; ucover; ufan } -> expand_cover_fan e ugate ucover ufan
  | Qec_ast.CatMeasure { cmcats; cmname; cmproducts; cmblocks; cmstitch; cmanc; cmrounds; cmout; cmvia; _ } ->
      expand_cat_measure e ~via:cmvia ~cats:cmcats ~wname:cmname ~products:cmproducts ~blocks:cmblocks ~stitch:cmstitch
        ~anc:cmanc ~rounds:cmrounds ~out:cmout
  | Qec_ast.CliffordFrame { cfaxis; _ } -> !expand_clifford_frame e cfaxis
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

(* Whether the next statement is the layer that lays the fresh block at [b] over logical rows
   (`transversal CX F[b] X[..]`, docs/design/COVER_ACCESS_PROPOSAL.md).  The layer commutes with the
   block's checks, so the block's preparation before it is its physical layer alone and the
   extraction after the layer is its rounds. *)
let covers_next (b : Qec_ast.band) : Qec_ast.prog list -> bool = function
  | Qec_ast.Stmt (Qec_ast.Transversal { tblocks; _ }) :: _ ->
      (match Qec_ast.transversal_form tblocks with
       | Qec_ast.TCover { cover; _ } -> Qec_ast.is_lanc cover.Qec_ast.lfam && lit_eq cover.Qec_ast.patch b.Qec_ast.lo
       | Qec_ast.TBlocks _ -> false)
  | Qec_ast.Stmt (Qec_ast.TransversalFan { ucover; _ }) :: _ ->
      Qec_ast.is_lanc ucover.Qec_ast.lfam && lit_eq ucover.Qec_ast.patch b.Qec_ast.lo
  | _ -> false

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
let premise_kinds = [ "bridged_measure"; "in_block_measure"; "one_round_prep"; "pipelined_round"; "expected_fixup";
                      "clifford_frame" ]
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
(* `clifford_frame` (IonQ: docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, "Run-time block frames"): a quarter rotation
   inside a block, composed into the block's run-time Clifford frame by the controller and not executed.  The
   premise holds the block for its declared latency, so the block's later operations, the `via frame`
   measurements that read the frame among them, wait for it.  It replaces nothing of ours: without the
   premise the statement is refused, and the program is lowered without block frames. *)
let () = expand_clifford_frame := (fun e axis ->
  match axis with
  | [] -> refuse "a run-time Clifford frame with no factor"
  | f :: _ ->
      if not (premise_on "clifford_frame") then
        refuse "a run-time Clifford frame (`frame clifford`) lowers only to the premise clifford_frame (`--opt premise=clifford_frame`, declared `spec premise.clifford_frame` in the machine file)";
      if not (premise_code_ok "clifford_frame" [ factor_code e f ]) then
        refuse "a run-time Clifford frame on a block of a code the premise clifford_frame does not cover";
      premise_noted "clifford_frame";
      Op (Premise ("clifford_frame", premise_blocks e [ f ], [])))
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
  | Qec_ast.Stmt s when e.held <> [] ->
      (* the statements a held frame passes (or that handle it themselves: merges, readouts); before any other,
         the held frames are written. A physical surgery ancilla's preparation touches no block; a logical
         preparation writes those on ports first (it may bring one of their blocks online) *)
      (match s with
       | Qec_ast.Alloc _ | Qec_ast.PrepPlus _ | Qec_ast.Extract _ | Qec_ast.Split _ | Qec_ast.Decode _ | Qec_ast.Frame _
       | Qec_ast.CondFrame _ | Qec_ast.ParityRec _ | Qec_ast.MergeOp _ | Qec_ast.MeasLogical _ -> expand_stmt e s
       | Qec_ast.PrepState _ ->
           let pre = release_held e ~keep:(fun h -> not (List.exists is_port h.htgt)) in
           seq pre (expand_stmt e s)
       | _ -> let pre = release_held e in seq pre (expand_stmt e s))
  | Qec_ast.Stmt s -> expand_stmt e s
  | Qec_ast.Seq _ as p ->
      (* flattened, so that a runtime if/else of two readouts is seen as one pair *)
      let rec go acc items = match surgery_residue_dispatch e items with
        | Some(selector,arms,rest) ->
            let pre=seq (release_held e) (flush_pending e) in
            let alternatives=List.map(fun(j,body)->
              let saved=snapshot e in
              let b=Fun.protect ~finally:(fun()->restore e saved)
                (fun()->let b=expand_prog e body in seq (seq b (release_held e)) (flush_pending e)) in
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
        | (Qec_ast.Stmt (Qec_ast.PrepState ((Qec_ast.PSPlus | Qec_ast.PSZero), (Qec_ast.PFresh b | Qec_ast.PFreshOf (_, b)))) as prep) :: rest
          when covers_next b rest ->
            Hashtbl.replace preps_before_merge (e.unit_name, pp (fold b.Qec_ast.lo)) ();
            prep_before_merge := true;
            let p = Fun.protect ~finally:(fun () -> prep_before_merge := false) (fun () -> expand_prog e prep) in
            go (p :: acc) rest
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
            let pre = seq (release_held e) (flush_pending e) in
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
            let pre = seq (release_held e) (flush_pending e) in
            go (expand_readout_pair e s rx ry :: pre :: acc) rest
        | x :: rest -> go (expand_prog e x :: acc) rest
        | [] -> seq_all (List.rev acc) in
      go [] (Qec_magic_in.flatten p)
  | Qec_ast.ForRange (v, lo, hi, body) ->
      let pre = seq (release_held e) (flush_pending e) in
      let s = snapshot e in
      let outer = e.loops in
      e.loops <- (v, lo, hi) :: outer;
      let b = Fun.protect ~finally:(fun () -> e.loops <- outer) (fun () -> expand_prog e body) in
      let b = seq (seq b (release_held e)) (flush_pending e) in
      restore e s;
      seq pre (For (v, lo, hi, b))
  | Qec_ast.Guard (sels, body)
    when List.exists (function Qec_ast.SelNot _ -> true | _ -> false) sels && frames_only body ->
      expand_prog e (positive_frame_guards sels body)
  | Qec_ast.Guard (sels, body) ->
      let pre = seq (release_held e) (flush_pending e) in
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
      let b = seq (seq b (release_held e)) (flush_pending e) in
      restore e s;
      (* Each guard after the classical read of its own bands, then the guarded body. *)
      if neg = [] then seq pre (seq (Op (Frame (pos, []))) (Guard (pos, b)))
      else
        let b = seq (Op (Frame (neg, []))) (GuardNot (neg, b)) in
        seq pre (if pos = [] then b else seq (Op (Frame (pos, []))) (Guard (pos, b)))
  | Qec_ast.Call (name, args) -> let pre = seq (release_held e) (flush_pending e) in seq pre (expand_call e name args)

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
  Hashtbl.reset port_group_n;
  file_surgery := f.Qec_ast.fsurgery; Hashtbl.reset windows; window_certs := []; Hashtbl.reset window_unit_guards; Hashtbl.reset window_units; Hashtbl.reset window_calls; Hashtbl.reset deformed_checks; Hashtbl.reset logical_products; Hashtbl.reset table_by_content;
  Hashtbl.reset extractor_merges; extractor_certs := []; extractor_emitted := []; Hashtbl.reset extractor_unit_records; Hashtbl.reset extractor_tables;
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
            ; anc = []; port = []; port_bands = []; loops = []; seam = None; helpers = []; qec_gadgets; pending = []; held = []
            ; data_count = List.find_map (function
                | Qec_ast.FFam (_, c, v) when v = data_family -> Some c | _ -> None) formals
            ; data_base = (if List.mem "rv_database" (Qec_call_arguments.scalar_names formals)
                           then Var "rv_database" else Lit 0)
            ; families
            ; family_counts = (if families = None then [] else List.filter_map (function
                | Qec_ast.FFam (_, c, v) when v <> "LogicalAncilla" -> Some (v, c) | _ -> None) formals) } in
    enter_magic_inputs e name;
    let b = expand_prog e body in
    let b = seq (seq b (release_held e)) (flush_pending e) in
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
    | Qec_ast.CatMeasure { cmout; _ } -> b Rec cmout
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
      (* an item of no syndrome (or record) extent, as under cat measurements, has no group: base 0 *)
      else if fm = Qec_ast.syn_base_formal then (if s > 0 then Var (base_var "wsyn") else Lit 0)
      else if fm = Qec_ast.rec_base_formal then (if r > 0 then Var (base_var "wrec") else Lit 0)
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
  lattice_surgery := false;
  defer_frames := false;
  frame_widths := false;
  Hashtbl.reset lattice_memo;
  Hashtbl.reset lattice_block_units;
  Hashtbl.reset lattice_units;
  Hashtbl.reset unit_requires;
  Hashtbl.reset dispatch_units;
  port_groups := [];
  Hashtbl.reset port_group_n;
  cover_groups := [];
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
  cat_labels := false;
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
  window_certs := []; Hashtbl.reset window_unit_guards;
  Hashtbl.reset window_units;
  Hashtbl.reset window_calls;
  Hashtbl.reset deformed_checks;
  mask_tables := 0;
  Hashtbl.reset table_by_content;
  extractors := false;
  Hashtbl.reset extractor_merges; extractor_certs := []; extractor_emitted := []; Hashtbl.reset extractor_unit_records;
  Hashtbl.reset extractor_tables;
  Hashtbl.reset logical_products;
  Hashtbl.reset magic_inputs
