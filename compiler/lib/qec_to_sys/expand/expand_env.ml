(* P2 expand, the unit being expanded: the names of its frames and helpers, and its environment. *)

open Gexpr
open Sysc_ir

let base_var (g : string) : string = "rv_base_" ^ g
let base_prefix = "rv_base_"

let is_base_var (v : string) =
  String.length v > String.length base_prefix && String.sub v 0 (String.length base_prefix) = base_prefix

let group_of_base_var (v : string) =
  String.sub v (String.length base_prefix) (String.length v - String.length base_prefix)

(* The .qec frame formals keep their meaning and change their name, so the
   printer's implicit frame shifting (Sys_census.gadget_body_for_export) never
   applies to a staged listing: every offset is explicit in the text. *)
let qec_syn_frame = "rv_qsyn"
let qec_rec_frame = "rv_qrec"

let rename_formal = function
  | f when f = Qec_shift.syn_base_formal -> qec_syn_frame
  | f when f = Qec_shift.rec_base_formal -> qec_rec_frame
  | f -> f

(* The names of the round helpers, which system specifications and the VM know. *)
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
   helper's name.  `surfaceRound__<Code>` and P1's `surfaceRound__<phase>` never meet: the
   first form exists only in multi-code files, the second only in single-code files. *)
let file_codes : Code.block list ref = ref []
let is_multi () = !file_codes <> []

let find_code (name : string) : Code.block option =
  List.find_opt (fun (c : Code.block) -> c.Code.name = name) !file_codes

let round_helper_name ?(code : string option) ~(port : bool) (phase : string option) : string =
  (if port then round_port else round_data)
  ^ (match code with None -> "" | Some c -> phase_sep ^ c)
  ^ match phase with None -> "" | Some p -> phase_sep ^ p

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
    if not (is_multi ()) then Some { hport = port; hcode = None; hphase = Some rest }
    else
      (* `<Code>` or `<Code>__<phase>` *)
      let rec split i =
        if i + 1 >= String.length rest then (rest, None)
        else if rest.[i] = '_' && rest.[i + 1] = '_' then
          (String.sub rest 0 i, Some (String.sub rest (i + 2) (String.length rest - i - 2)))
        else split (i + 1)
      in
      match split 0 with
      | c, phase when find_code c <> None -> Some { hport = port; hcode = Some c; hphase = phase }
      | _ -> Some { hport = port; hcode = None; hphase = Some rest }
  in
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
  | Some { hcode = Some c; _ } -> ( match find_code c with Some b -> b | None -> default)
  | _ -> default

(* The checks a round helper measures, in declared order: every check, or one phase's. *)
let helper_checks (code : Code.block) (n : string) : Code.oper list =
  match round_helper_info n with
  | Some k -> Code.phase_checks (helper_code code n) k.hphase
  | None -> invalid_arg ("helper_checks: `" ^ n ^ "` is not a round helper")

(* The code tag of a representative helper (`...__<Code>`), else [default]. *)
let tagged_code (default : Code.block) (n : string) : Code.block =
  if not (is_multi ()) then default
  else
    match
      List.find_opt
        (fun (c : Code.block) ->
          let s = phase_sep ^ c.Code.name in
          String.length n > String.length s
          && String.sub n (String.length n - String.length s) (String.length s) = s)
        !file_codes
    with
    | Some c -> c
    | None -> default

let code_tag (c : Code.block) : string option = if is_multi () then Some c.Code.name else None

(* Representative helpers (a symbolic logical index, resolved from the declared rows). *)
let ladder_prefix = "logicalLadder"
let frame_prefix = "logicalFrame"

(* `fan-ladders`: a ladder helper whose arms fan the check qubit out over a workspace *)
let fan_prefix = "fanLadder"

(* the layer that lays a block over a logical row whose index is not a number in its unit *)
let cover_prefix = "coverLayer"

let is_dispatch_helper n =
  has_prefix ladder_prefix n || has_prefix frame_prefix n || has_prefix fan_prefix n
  || has_prefix cover_prefix n

(* The word walk of a synthesized rotation, per sign and axis shape (a framed gadget). *)
let is_walk n = has_prefix "synthRot" n

(* Helpers the compiler introduces, whose header and contract it derives. *)
let is_derived_helper n = is_dispatch_helper n
let is_local_helper n = is_round_helper n || is_derived_helper n

(* What C2 must validate about one emitted merge: the actual round loop, the
   helper qubit, and the declared product it must measure. *)
type merge_cert = {
  mc_unit : string;
  mc_rounds : int;
  mc_loop : prog; (* the emitted For over rounds *)
  mc_helper : qubit;
  mc_factors : (idx * Qec_ast.lfactor * int) list (* block, factor, literal logical *);
  mc_sites : (qubit * Code.pauli) list list (* each factor's emitted sites *);
  mc_parity : string * idx (* the round binder and outcome band base *);
  mc_commuting : bool; (* R1 proved the factors commute *)
  mc_dispatched : bool;
      (* a symbolic factor: checked at one representative; its ladder per
                               representative is checked on the helper (C2) *)
  mc_emitted : prog; (* the statements P2 emits for the merge: its rounds and their tail *)
  mc_fan : Qec_ast.fan option (* its family of members *);
  mc_sim : (Qec_ast.fan * prog) option;
      (* `cat-labels`: the family C2 simulates and the statements emitted for it: the merge's
                               own, or for a family of more cat qubits than `labelled_sim_cells` the same emission
                               at its first members (the whole emission is then read gate by gate, not simulated) *)
  mc_fixed : int;
      (* how many of mc_factors are the fixed factors (the rest: the member
                               the certificate was built at) *)
  mc_parametric : bool;
      (* a symbolic factor may share a block with another: only the
                               instance with distinct blocks is simulated; the others follow by
                               the template lemma (design 4.2a) *)
  mc_multi : merge_codes option;
  mc_build : string;
      (* how the certificate measures each fixed factor (l: the inline
                               ladder, t: the inline fan tree of `fan-literals`, s: a symbolic
                               factor at its representative) and whether the rounds are a cat
                               check: part of C2's shape key, so a merge is never taken as
                               checked by one of the same shape built otherwise *)
}

(* A merge of a multi-code file (P2-sys): the factors' codes and the data address of each factor's
   block (qubit 0), in `mc_factors` order.  Its blocks are identified by family and patch: two
   families never share a block. *)
and merge_codes = { mcodes : Code.block list; mbases : idx list }

let merge_certs : merge_cert list ref = ref []

(* Each gadget's carried precondition (`requires`, Qec_requires), for P6's disjointness facts. *)
let unit_requires : (string, Requires.t) Hashtbl.t = Hashtbl.create 64

(* [k] under the facts of the unit's carried precondition, which every call establishes *)
let under_requires (unit_name : string) (k : unit -> 'a) : 'a =
  Linear_bounds.under_requires (Hashtbl.find_opt unit_requires unit_name) k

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

(* A round unit of a lattice merge (`lattice-surgery`, Lattice_merges.expand_lattice_merge): its name, rows a
   round, the rows of the product among them, and its bridge sites as offsets from its segment's first
   ancilla qubit (the strip's first, on a strip). *)
type ltemplate = {
  tunit : string;
  trows : int;
  tprod : int list;
  tbridges : int list;
  tbands : (string * int) list;
      (* the bands its rows are written to, in row order: [cbase] alone, or a block's own checks at `cbase`
         (declared) and its faces at `cbase2` (invented), or a pair's: A's own at `cbase`, B's at `cbaseB`,
         both blocks' faces at `cbase2` *)
}

(* where band [f] of [tp] starts among its rows, and how many rows it has (0: none) *)
let band_at (tp : ltemplate) (f : string) : int * int =
  let rec go k = function [] -> (k, 0) | (g, c) :: rest -> if g = f then (k, c) else go (k + c) rest in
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
type lattice = {
  lt : Seam_surgery.t;
  lfixed : Qec_ast.lfactor array;
  lfan : Qec_ast.fan option (* a family: its members are the bus's later segments *);
  lturned : bool array (* a fixed factor of the other letter: H on every qubit around the merge *);
  lgroup : string; (* the strip or bus *)
  lsize : idx; (* its qubits *)
  lsegq : int; (* a bus segment's qubits (0: a strip) *)
  lunits : (lrole * ltemplate Lazy.t) list (* the fixed blocks' units, registered when called *);
  lmerged : ltemplate Lazy.t option array;
      (* a fixed block's own checks and faces in one unit (used
                                                       when its slot is surely present) *)
  lpair : ltemplate Lazy.t option;
      (* a strip's two blocks, their own checks and faces in one
                                                       unit (used when both slots are surely present) *)
  lmember : lmember option;
  ltail : ltemplate option;
  lout : Qec_ast.band; (* the merge's outcome band: two bits a round *)
  mutable lsyn : (string * idx * Qec_ast.band) option (* invented band, rounds, the declared band *);
  mutable ldecodes : prog list;
  lfold : band list (* held frames' conditions that flip its product *);
  mutable lraw : (string * idx) option (* with [lfold]: the band of the rounds' raw products *);
}
(* the merge's decodes, held from its extraction to its split, which emits them after its readout: a
       decode is classical, so the strip is read right after the last merged round, not a decoder latency
       later (a loop of decodes is a barrier of P6) *)

type seam = {
  helper : qubit;
  parity : band;
  target : Qec_ast.ltarget;
  mname : string option;
  fan : Qec_ast.fan option (* a merge's parametric family: its extraction covers every member *);
  more_helpers : qubit list (* a `mergebatch`'s helpers after the first: the split reads each *);
  lattice : lattice option;
}

(* `defer-frames`: a logical frame update held instead of written at its place (see [release_held]): its
   condition (one record band), its logicals, and how it is written *)
type held = { hcond : band; htgt : Qec_ast.ltarget; hemit : Qec_ast.ltarget -> prog }

type env = {
  code : Code.block;
  machine : Sysc_machine.t;
  data_family : string;
  unit_name : string;
  program : bool;
  reserved : string list;
  formals : string list (* the unit's .qec scalar formals *);
  mutable counter : int;
  mutable anc : (string * (string * idx * idx)) list (* key -> group, offset, capacity *);
  mutable port : (string * (string * idx)) list (* key -> group, offset *);
  mutable port_bands :
    (idx * int * string) list (* every `alloc LogicalAncilla[lo, lo + w)` in scope, w literal *);
  mutable loops : (string * idx * idx) list (* the enclosing loops, innermost first *);
  mutable seam : seam option;
  mutable helpers : string list;
  mutable pending : prog list (* a cat check's decode and parities, deferred past its extraction *);
  mutable held : held list (* `defer-frames`: frame updates held, in their order *);
  qec_gadgets : (string * Qec_ast.formal list) list;
  data_count : idx option (* the blocks of the unit's data register *);
  data_base : idx; (* the patch index of the register's first block *)
  families : Qec_families.t option (* a multi-code file: its typed families (P2-sys) *);
  family_counts : (string * idx) list (* multi-code: each data family's blocks in this unit *);
}

(** The environment at the start of a unit with the formals [formals]. The unit's data family is the whole
    register, from block 0 also in a gadget that a call shifts; with [unshifted], no call does and the base
    formal is 0. *)
let of_unit ~(code : Code.block) ~(machine : Sysc_machine.t) ~(data_family : string)
    ~(families : Qec_families.t option) ~(qec_gadgets : (string * Qec_ast.formal list) list)
    ~(unshifted : bool) ~(program : bool) ~(reserved : string list) (unit_name : string)
    (formals : Qec_ast.formal list) : env =
  let scalars = Qec_call_arguments.scalar_names formals in
  let count wanted = function Qec_ast.FFam (_, blocks, v) when wanted v -> Some (v, blocks) | _ -> None in
  let counts wanted = List.filter_map (count wanted) formals in
  {
    code;
    machine;
    data_family;
    unit_name;
    program;
    reserved;
    formals = scalars;
    counter = 0;
    anc = [];
    port = [];
    port_bands = [];
    loops = [];
    seam = None;
    helpers = [];
    qec_gadgets;
    pending = [];
    held = [];
    data_count = List.assoc_opt data_family (counts (fun _ -> true));
    data_base =
      (if unshifted && List.mem Qec_shift.data_base_formal scalars then Var Qec_shift.data_base_formal
       else Lit 0);
    families;
    family_counts = (if families = None then [] else counts (fun v -> v <> "LogicalAncilla"));
  }

let flush_pending (e : env) : prog =
  let p = seq_all e.pending in
  e.pending <- [];
  p

(* `defer-frames`. A Pauli frame is classical: in every paper's model a later
   physical operation does not wait for it (only a non-Clifford correction waits for the decoder). Written
   at its place, a frame update on a block waits for its condition's decode, and the next operation on the
   block waits for it (a lattice split's byproduct holds the next merge on its block a decoder latency).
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

(* All that was put off, written: before a loop, a guard, a call or a window. *)
let settled (e : env) : prog = seq (release_held e) (flush_pending e)

(* [body], then what it put off. *)
let settled_after (e : env) (body : prog) : prog = seq (seq body (release_held e)) (flush_pending e)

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
    else
      match (pa, pb, la, lb) with
      | Lit x, Lit y, _, _ when x <> y -> LApart
      | _, _, Lit x, Lit y when x <> y && pa = pb -> LApart
      | _ -> LUnknown

(* how a held frame meets a measured product: it flips the outcome (an odd number of its logicals
   anticommute with the product's), passes, or may share a block that is not known *)
let meets (h : held) (product : Qec_ast.ltarget) : [ `Flip | `Pass | `Unknown ] =
  let unknown = ref false and odd = ref false in
  List.iter
    (fun (a : Qec_ast.lfactor) ->
      List.iter
        (fun (b : Qec_ast.lfactor) ->
          match logical_rel a b with
          | LUnknown -> unknown := true
          | LSame -> if a.Qec_ast.lkind <> b.Qec_ast.lkind then odd := not !odd
          | LApart -> ())
        product)
    h.htgt;
  if !unknown then `Unknown else if !odd then `Flip else `Pass

let fresh (e : env) (stem : string) : string =
  let rec go () =
    e.counter <- e.counter + 1;
    let n = Printf.sprintf "%s%d" stem e.counter in
    if List.mem n e.reserved then go () else n
  in
  go ()

let n_of (e : env) = e.code.Code.n

(* The code of a factor's block: the file's one code, or (multi-code) its family's; a
   LogicalAncilla factor is a block of the encoded-ancilla code `e.code`, a `LogicalAncilla@CODE`
   factor one of the declared code CODE. *)
let code_of_family (e : env) (fam : string) : Code.block =
  match (e.families, Qec_ast.lanc_code fam) with
  | None, Some code when code <> e.code.Code.name ->
      refuse "%s: blocks of `%s` need a file of several codes; this file has the one code `%s`" e.unit_name
        fam e.code.Code.name
  | None, _ -> e.code
  | Some fs, _ -> (
      if fam = "LogicalAncilla" then e.code
      else try Qec_families.code fs fam with Qec_families.Invalid m -> refuse "%s" m)

let factor_code (e : env) (f : Qec_ast.lfactor) : Code.block = code_of_family e f.Qec_ast.lfam
let per_round (e : env) = Code.check_count e.code
let rounds_of (e : env) = Code.rounds e.code
let key reg (lo : idx) = reg ^ "|" ^ pp (fold lo)
let width_of (b : Qec_ast.band) : idx = Polynomial_forms.simplify (Sub (b.Qec_ast.hi, b.Qec_ast.lo))

(* The .qec frame of a register: zero in the program, the renamed frame formal in a gadget. *)
let qframe (e : env) (k : ckind) : idx =
  let formal, renamed =
    match k with
    | Syn -> (Qec_shift.syn_base_formal, qec_syn_frame)
    | Rec -> (Qec_shift.rec_base_formal, qec_rec_frame)
  in
  if e.program || not (List.mem formal e.formals) then Lit 0 else Var renamed

let lit_eq (a : idx) (b : idx) : bool = Polynomial_forms.equal a b

let require_width label (b : Qec_ast.band) (w : idx) =
  if not (lit_eq (width_of b) w) then
    refuse "%s must declare exactly %s entries, got [%s,%s)" label (pp w) (pp b.Qec_ast.lo) (pp b.Qec_ast.hi)

(* What a loop trip or a guard body may not change for what follows it. *)
type scope = {
  s_anc : (string * (string * idx * idx)) list;
  s_port : (string * (string * idx)) list;
  s_port_bands : (idx * int * string) list;
  s_seam : seam option;
}

let scope (e : env) : scope = { s_anc = e.anc; s_port = e.port; s_port_bands = e.port_bands; s_seam = e.seam }

(** Back to [s]: a loop trip or a guard body may not export its groups; a seam changed inside it is unknown
    afterwards. *)
let back_to (e : env) (s : scope) : unit =
  e.anc <- s.s_anc;
  e.port <- s.s_port;
  e.port_bands <- s.s_port_bands;
  if e.seam != s.s_seam then e.seam <- None

let reset () =
  file_codes := [];
  merge_certs := [];
  defer_frames := false;
  Hashtbl.reset unit_requires;
  Hashtbl.reset dispatch_units;
  port_groups := [];
  Hashtbl.reset port_group_n;
  cover_groups := [];
  unverified := [];
  contact_rounds := false;
  Hashtbl.reset contact_variants
