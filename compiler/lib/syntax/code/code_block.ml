(* A code block: its checks, logical operators and gates, the phases of a round, and what they count. *)

open Pauli_operator

(* A code block, exactly as the `codes:` section declares it.

    `[[n,k,d]]` is the code, not the footprint.  The papers quote 2(d+1)^2 —
      1568 for GE2021, 1352 for Gidney 2025 — which is a patch's physical
      footprint including syndrome ancillas and inter-patch spacing.  `n` here is
      the data qubit count of the rotated patch, d^2: 729 and 625.  Writing the
      footprint into [[n,...]] would claim `rotatedSurface 27` has 1568 data
      qubits.  Both numbers are true and they are about different things. *)
(* A named check phase of a code block (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md, P1): the
    checks `stabs[lo, hi)`, extracted once every `period` rounds.  The period is a resource
    expression over the program's parameters, not a constant of the language.  A phase is a
    property of the code, never of a PPM. *)
type phase = { pname : string; period : Gexpr.idx; lo : int; hi : int }

(** A declared transversal gate of one block (docs/design/TRANSVERSAL_GATES.md): physical gates on the block's
    qubits, in order (`H`, `S`, `Sdg`, `X`, `Z` on one qubit; `CZ`, `CNOT` on two), then a relabelling: the
    qubit at index q is afterwards the qubit at index `relabel.(q)` (the atoms' move; `None` is no move). A
    declaration is a claim, certified before any use (`Sysc_transversal`), never assumed. *)
type tgate = { tname : string; tops : (string * int list) list; trelabel : int array option }

type block = {
  name : string;
  n : int; (* data qubits *)
  k : int; (* logical qubits per block *)
  d : int; (* distance *)
  stabs : oper list (* the checks — X-type and Z-type *);
  log_x : oper list (* logical X representatives, one per k *);
  log_z : oper list;
      (* The declared check phases, in order.  `[]` is the single phase of a block that
       declares none: every check, every round.  Declared phases tile `[0, |stabs|)`
       (`check_wf`). *)
  phases : phase list;
      (* The declared single-block transversal gates (`gate` rows); `[]` for a code that declares
       none, which prints as it always has. *)
  tgates : tgate list;
}

(* The checks a phase extracts: `stabs[lo, hi)` in declared order.  `None` is every check,
    the unphased extraction.  An undeclared phase name is an error naming the declared ones. *)
let phase_checks (b : block) (phase : string option) : oper list =
  match phase with
  | None -> b.stabs
  | Some p -> (
      match List.find_opt (fun ph -> ph.pname = p) b.phases with
      | Some ph -> List.filteri (fun i _ -> i >= ph.lo && i < ph.hi) b.stabs
      | None ->
          failwith
            (Printf.sprintf "code `%s` declares no check phase `%s` (declared: %s)" b.name p
               (match b.phases with
               | [] -> "none"
               | l -> String.concat ", " (List.map (fun ph -> ph.pname) l))))

(** The phase of period one of a phased code: the checks every round measures. `None` for a code that declares
    no phase, or none of period one. *)
let round_phase (b : block) : string option =
  List.find_map (fun ph -> if Gexpr.fold ph.period = Gexpr.Lit 1 then Some ph.pname else None) b.phases

(** The phase a merge extraction's `phase=` selects of a parent of code [b]: that phase where [b] declares
    check phases, and `None`, every check, where [b] declares none (a yoked block merged with a plain patch).
    A code that declares phases, but not this one, is an error (`phase_checks`). *)
let parent_phase (b : block) (phase : string option) : string option =
  match phase with
  | None -> None
  | Some _ when b.phases = [] -> None
  | Some _ ->
      ignore (phase_checks b phase);
      phase

(** The decode cells of checks taken in their declared order: `Some c` when they fall into two or more runs of
    [c] consecutive checks and checks of different runs act on disjoint qubits, each run being connected
    through shared qubits (so no shorter run length does); `None` otherwise. The checks of a cell are then
    measured on qubits no other cell touches, as the checks of two blocks are: the inner patches of a
    concatenated or yoked block, taken without the outer checks that join them. *)
let decode_cells (checks : oper list) : int option =
  let arr = Array.of_list checks in
  let n = Array.length arr in
  if n < 2 then None
  else begin
    (* checks joined through shared qubits; a class is named by its least check *)
    let parent = Array.init n Fun.id in
    let rec find i =
      if parent.(i) = i then i
      else
        let r = find parent.(i) in
        parent.(i) <- r;
        r
    in
    let union a b =
      let ra = find a and rb = find b in
      if ra <> rb then parent.(max ra rb) <- min ra rb
    in
    let owner = Hashtbl.create (4 * n) in
    Array.iteri
      (fun j h ->
        List.iter
          (fun q ->
            match Hashtbl.find_opt owner q with Some j0 -> union j0 j | None -> Hashtbl.replace owner q j)
          (support h))
      arr;
    let root = Array.init n find in
    (* the first class's run; every class must be the run of that length at its multiple *)
    let c =
      let rec len i = if i < n && root.(i) = root.(0) then len (i + 1) else i in
      len 0
    in
    if c >= n || n mod c <> 0 then None
    else if Array.for_all Fun.id (Array.mapi (fun j r -> r = j / c * c) root) then Some c
    else None
  end

(* One shared name for the protocol and its declaration. The selected base code
   is user-named and may itself be called merged1, merged2, etc. *)
let merged_type_name (code : block) arity =
  let candidate = Printf.sprintf "merged%d" arity in
  if String.lowercase_ascii candidate = String.lowercase_ascii code.name then candidate ^ "_surgery"
  else candidate

(** How many logical qubits one block of this family holds. The A5 addressing rule turns on this being 1: at k
    = 1 the inverse of the flat map is the identity and no division is needed. At k > 1 it is refused by name
    — see `Lowering_context.band_resolve`. *)
let logical_per_block (b : block) : int = b.k

(** The check count is read off the declared stabilisers, not computed from d. For the rotated surface patch
    these agree (d^2 - 1), and that agreement is exactly what `check_count_matches_surface` pins — but the
    declaration is the authority, so a user-supplied qLDPC block works with no change here. *)
let check_count (b : block) : int = List.length b.stabs

(** The one-basis model (CainXu2026 F22, a machine input: `check_bases: 1 total`): one ancilla set measures a
    CSS code's X checks in one round and its Z checks in the next. A code without phases whose checks are all
    X-type, then all Z-type, gets the two as check phases `x` and `z` of period 1; any other code is returned
    as it was. *)
let basis_phase_names = ("x", "z")

let with_basis_phases (b : block) : block =
  let kinds = List.map uniform_kind b.stabs in
  let nx = List.length (List.filter (( = ) (Some PX)) kinds) in
  let n = List.length kinds in
  let x_first =
    List.for_all (( = ) (Some PX)) (List.filteri (fun i _ -> i < nx) kinds)
    && List.for_all (( = ) (Some PZ)) (List.filteri (fun i _ -> i >= nx) kinds)
  in
  if b.phases <> [] || nx = 0 || nx = n || (not x_first) || List.exists (fun h -> h.negative) b.stabs then b
  else
    let x, z = basis_phase_names in
    {
      b with
      phases =
        [
          { pname = x; period = Gexpr.Lit 1; lo = 0; hi = nx };
          { pname = z; period = Gexpr.Lit 1; lo = nx; hi = n };
        ];
    }

(** The measure qubits one block holds: one per check, or under the one-basis model the larger basis, which
    both rounds share. *)
let measure_count ~(one_basis : bool) (b : block) : int =
  match b.phases with
  | [ px; pz ] when one_basis && (px.pname, pz.pname) = basis_phase_names ->
      max (px.hi - px.lo) (pz.hi - pz.lo)
  | _ -> check_count b

(** The selected repetition count is the declaration's d field. This fixes the emitted schedule and its
    resource count; it is not a fault-tolerance proof. In particular, repetition does not detect a hook fault
    of the Steane code. An FT claim needs its own protocol contract.

    FORMALRV_SURGERY_TWO_THIRDS=NAME[,NAME..]: a block of a named code runs ceil(2d/3) rounds instead
    (Cain-Xu's surgery cycle tau_s ~ 2d/3, main.tex:211 and :489). Every surgery round count of the compiler
    is this one (R1's merges, fan-outs and rotations, the surgery windows, the staged compiler and the
    admission checks), so one setting holds for a whole run; it is read once. Names match without regard to
    case, as code names do. *)
let two_thirds_codes =
  lazy
    (match Sys.getenv_opt "FORMALRV_SURGERY_TWO_THIRDS" with
    | Some s ->
        List.filter (( <> ) "")
          (List.map (fun n -> String.lowercase_ascii (String.trim n)) (String.split_on_char ',' s))
    | None -> [])

let rounds (b : block) : int =
  if List.mem (String.lowercase_ascii b.name) (Lazy.force two_thirds_codes) then ((2 * b.d) + 2) / 3 else b.d

(** Syndrome bits one extraction of this block writes. width = rounds x checkCount exact, not a bound. The
    band allocator (Rules1) lays these end to end and never overlaps them — that is A8d. Machine overflow must
    be refused before this count becomes an index literal; it can otherwise wrap to zero. *)
let syndrome_width (b : block) : int = Gexpr.checked_mul (rounds b) (check_count b)
