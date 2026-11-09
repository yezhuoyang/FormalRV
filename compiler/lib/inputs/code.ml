(* ────────────────────────────────────────────────────────────────────────────
   THE CODE IS THE USER'S INPUT.                                    [req. 1]

   Owner's rule 1: *the code blocks are specified by the User; the compiler just
   handles the compilation once the code is fixed.*

   So EVERY code-derived number the compiler emits — the extraction round count,
   the syndrome band width, the merge ancilla size, the merged block's [[n,k,d]]
   — is a FUNCTION OF THIS RECORD.  Nothing below is a constant.

   THIS IS THE OBLIGATION A6b.  The Lean emitter it replaces had `d` as a
     per-job numeral at five sites (scripts/EmitQecFromQppm.lean) and
     `checkCount = d*d - 1` hardcoded.  A distance change there moved five
     derived columns and nothing said so.
   ──────────────────────────────────────────────────────────────────────────── *)

type pauli = PX | PY | PZ

let pauli_pretty = function PX -> "X" | PY -> "Y" | PZ -> "Z"

let pauli_of_char = function 'X' -> Some PX | 'Y' -> Some PY | 'Z' -> Some PZ | _ -> None

(** One SIGNED PAULI ROW of a declaration: a stabiliser generator or a logical
    representative, written `-X[0]Z[1]Y[2]`.  `sites` lists `(data qubit, letter)`
    in the written order; `negative` is the row's sign.  A CSS row is the special
    case in which every letter agrees (`uniform`); nothing below assumes it.  The
    sign is part of the CODE: the codespace is the `-1` eigenspace of a negative
    row, and its extraction prepares the syndrome ancilla in the opposite
    eigenstate so that the measured observable IS the signed row (`Rules2`). *)
type oper = { negative : bool; sites : (int * pauli) list }

(** The data qubits a row acts on, in the written order. *)
let support (o : oper) : int list = List.map fst o.sites

(** A positive row with one letter on every site — every row the CSS-only
    frontend could express. *)
let uniform (k : pauli) (supp : int list) : oper =
  { negative = false; sites = List.map (fun q -> (q, k)) supp }

(** `Some k` when the row is nonempty and every site carries the letter [k].
    A consumer that needs a CSS row — the transversal readout, the CSS encoder —
    asks this and REFUSES BY NAME on `None`; it does not pick a letter. *)
let uniform_kind (o : oper) : pauli option =
  match o.sites with
  | [] -> None
  | (_, k) :: rest -> if List.for_all (fun (_, k') -> k' = k) rest then Some k else None

let letter_at (o : oper) (q : int) : pauli option = List.assoc_opt q o.sites

let oper_pretty (o : oper) : string =
  (if o.negative then "-" else "")
  ^ String.concat ""
      (List.map (fun (q, p) -> Printf.sprintf "%s[%d]" (pauli_pretty p) q) o.sites)

(** Read a row as `oper_pretty` writes it: an optional sign, then `<L>[<q>]`
    factors.  THE ONE GRAMMAR for `.qec` and `.qppm` `codes:` rows, so the
    Lean readers (`Compile/ArtifactRead`) and this agree on every byte. *)
let oper_parse (s : string) : (oper, string) result =
  let s = String.trim s in
  let n = String.length s in
  let negative, i0 =
    if n > 0 && s.[0] = '-' then (true, 1) else (false, 0)
  in
  let rec go i acc =
    if i >= n then if acc = [] then Error "empty Pauli row" else Ok (List.rev acc)
    else
      match pauli_of_char s.[i] with
      | None -> Error (Printf.sprintf "expected a Pauli letter at `%s`" (String.sub s i (n - i)))
      | Some p ->
          if i + 1 >= n || s.[i + 1] <> '[' then Error "expected `[` after the Pauli letter"
          else
            match String.index_from_opt s (i + 2) ']' with
            | None -> Error "unterminated `[` in a Pauli row"
            | Some j -> (
                match int_of_string_opt (String.trim (String.sub s (i + 2) (j - i - 2))) with
                | None -> Error "expected a data-qubit index inside `[...]`"
                | Some q -> go (j + 1) ((q, p) :: acc))
  in
  match go i0 [] with Ok sites -> Ok { negative; sites } | Error e -> Error e

(** A row from a letter string such as `"XZZXI"`: letter `i` acts on data qubit
    `i`, `I` is absent.  For writing small codes in this file. *)
let oper_of_word ?(negative = false) (w : string) : oper =
  let sites = ref [] in
  String.iteri (fun q c -> match pauli_of_char c with Some p -> sites := (q, p) :: !sites | None -> ()) w;
  { negative; sites = List.rev !sites }

(** A code block, exactly as the `codes:` section declares it.

    `[[n,k,d]]` IS THE CODE, NOT THE FOOTPRINT.  The papers quote 2(d+1)^2 —
      1568 for GE2021, 1352 for Gidney 2025 — which is a patch's PHYSICAL
      footprint including syndrome ancillas and inter-patch spacing.  `n` here is
      the DATA qubit count of the rotated patch, d^2: 729 and 625.  Writing the
      footprint into [[n,...]] would claim `rotatedSurface 27` has 1568 data
      qubits.  Both numbers are true and they are about different things. *)
(** A named check phase of a code block (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md, P1): the
    checks `stabs[lo, hi)`, extracted once every `period` rounds.  The period is a resource
    expression over the program's parameters, not a constant of the language.  A phase is a
    property of the code, never of a PPM. *)
type phase =
  { pname : string
  ; period : Gexpr.idx
  ; lo : int
  ; hi : int }

(** A declared transversal gate of one block (docs/design/TRANSVERSAL_GATES.md): physical gates on
    the block's qubits, in order (`H`, `S`, `Sdg`, `X`, `Z` on one qubit; `CZ`, `CNOT` on two), then
    a relabelling: the qubit at index q is afterwards the qubit at index `relabel.(q)` (the atoms'
    move; `None` is no move).  A declaration is a claim, certified before any use
    (`Sysc_transversal`), never assumed. *)
type tgate =
  { tname : string
  ; tops : (string * int list) list
  ; trelabel : int array option }

type block =
  { name : string
  ; n : int                       (* data qubits *)
  ; k : int                       (* logical qubits per block *)
  ; d : int                       (* distance *)
  ; stabs : oper list             (* the checks — X-type and Z-type *)
  ; log_x : oper list             (* logical X representatives, one per k *)
  ; log_z : oper list
    (* The declared check phases, in order.  `[]` is the single phase every block had before
       phases existed: every check, every round.  Declared phases tile `[0, |stabs|)`
       (`check_wf`). *)
  ; phases : phase list
    (* The declared single-block transversal gates (`gate` rows); `[]` for a code that declares
       none, which prints as it always has. *)
  ; tgates : tgate list }

(** The checks a phase extracts: `stabs[lo, hi)` in declared order.  `None` is every check,
    the unphased extraction.  An undeclared phase name is an error naming the declared ones. *)
let phase_checks (b : block) (phase : string option) : oper list =
  match phase with
  | None -> b.stabs
  | Some p ->
      match List.find_opt (fun ph -> ph.pname = p) b.phases with
      | Some ph -> List.filteri (fun i _ -> i >= ph.lo && i < ph.hi) b.stabs
      | None ->
          failwith (Printf.sprintf "code `%s` declares no check phase `%s` (declared: %s)" b.name p
            (match b.phases with [] -> "none"
             | l -> String.concat ", " (List.map (fun ph -> ph.pname) l)))

(** The phase of period one of a phased code: the checks every round measures.  `None` for a code
    that declares no phase, or none of period one. *)
let round_phase (b : block) : string option =
  List.find_map (fun ph -> if Gexpr.fold ph.period = Gexpr.Lit 1 then Some ph.pname else None) b.phases

(** The phase a merge extraction's `phase=` selects of a parent of code [b]: that phase where [b]
    declares check phases, and `None`, every check, where [b] declares none (a yoked block
    merged with a plain patch).  A code that declares phases, but not this one, is an error
    (`phase_checks`). *)
let parent_phase (b : block) (phase : string option) : string option =
  match phase with
  | None -> None
  | Some _ when b.phases = [] -> None
  | Some _ -> ignore (phase_checks b phase); phase

(** The decode cells of checks taken in their declared order: `Some c` when they fall into two or
    more runs of [c] consecutive checks and checks of different runs act on disjoint qubits, each
    run being connected through shared qubits (so no shorter run length does); `None` otherwise.
    The checks of a cell are then measured on qubits no other cell touches, as the checks of two
    blocks are: the inner patches of a concatenated or yoked block, taken without the outer
    checks that join them. *)
let decode_cells (checks : oper list) : int option =
  let arr = Array.of_list checks in
  let n = Array.length arr in
  if n < 2 then None else begin
    (* checks joined through shared qubits; a class is named by its least check *)
    let parent = Array.init n Fun.id in
    let rec find i = if parent.(i) = i then i else (let r = find parent.(i) in parent.(i) <- r; r) in
    let union a b = let ra = find a and rb = find b in
      if ra <> rb then parent.(max ra rb) <- min ra rb in
    let owner = Hashtbl.create (4 * n) in
    Array.iteri (fun j h -> List.iter (fun q -> match Hashtbl.find_opt owner q with
      | Some j0 -> union j0 j
      | None -> Hashtbl.replace owner q j) (support h)) arr;
    let root = Array.init n find in
    (* the first class's run; every class must be the run of that length at its multiple *)
    let c = let rec len i = if i < n && root.(i) = root.(0) then len (i + 1) else i in len 0 in
    if c >= n || n mod c <> 0 then None
    else if Array.for_all Fun.id (Array.mapi (fun j r -> r = j / c * c) root) then Some c
    else None
  end

(* One shared name for the protocol and its declaration. The selected base code
   is user-named and may itself be called merged1, merged2, etc. *)
let merged_type_name (code : block) arity =
  let candidate = Printf.sprintf "merged%d" arity in
  if String.lowercase_ascii candidate = String.lowercase_ascii code.name
  then candidate ^ "_surgery" else candidate

(** How many logical qubits one block of this family holds.  The A5 addressing
    rule turns on this being 1: at k = 1 the inverse of the flat map is the
    identity and no division is needed.  At k > 1 it is REFUSED by name — see
    `Rules1.band_resolve`. *)
let logical_per_block (b : block) : int = b.k

(** THE CHECK COUNT IS READ OFF THE DECLARED STABILISERS, NOT COMPUTED FROM d.
    For the rotated surface patch these agree (d^2 - 1), and that agreement is
    exactly what `check_count_matches_surface` pins — but the declaration is the
    authority, so a user-supplied qLDPC block works with no change here. *)
let check_count (b : block) : int = List.length b.stabs

(** THE ONE-BASIS MODEL (CainXu2026 F22, a machine input: `check_bases: 1 total`): one ancilla set measures a CSS
    code's X checks in one round and its Z checks in the next.  A code without phases whose checks are all X-type,
    then all Z-type, gets the two as check phases `x` and `z` of period 1; any other code is returned as it was. *)
let basis_phase_names = ("x", "z")

let with_basis_phases (b : block) : block =
  let kinds = List.map uniform_kind b.stabs in
  let nx = List.length (List.filter (( = ) (Some PX)) kinds) in
  let n = List.length kinds in
  let x_first = List.for_all (( = ) (Some PX)) (List.filteri (fun i _ -> i < nx) kinds)
                && List.for_all (( = ) (Some PZ)) (List.filteri (fun i _ -> i >= nx) kinds) in
  if b.phases <> [] || nx = 0 || nx = n || not x_first || List.exists (fun h -> h.negative) b.stabs then b
  else
    let x, z = basis_phase_names in
    { b with phases = [ { pname = x; period = Gexpr.Lit 1; lo = 0; hi = nx }
                      ; { pname = z; period = Gexpr.Lit 1; lo = nx; hi = n } ] }

(** The measure qubits one block holds: one per check, or under the one-basis model the larger basis, which both
    rounds share. *)
let measure_count ~(one_basis : bool) (b : block) : int =
  match b.phases with
  | [ px; pz ] when one_basis && (px.pname, pz.pname) = basis_phase_names -> max (px.hi - px.lo) (pz.hi - pz.lo)
  | _ -> check_count b

(** The selected repetition count is the declaration's d field. This fixes the
    emitted schedule and its resource count; it is not a fault-tolerance proof.
    In particular, repetitions do not distinguish the Steane hook-fault witness
    in test/resource_protocol_audit.ml. An FT claim needs its own protocol contract.

    FORMALRV_SURGERY_TWO_THIRDS=NAME[,NAME..]: a block of a named code runs ceil(2d/3) rounds instead (Cain-Xu's
    surgery cycle tau_s ~ 2d/3, main.tex:211 and :489). Every surgery round count of the compiler is this one
    (R1's merges, fan-outs and rotations, the surgery windows, the staged compiler and the admission checks), so
    one setting holds for a whole run; it is read once. Names match without regard to case, as code names do. *)
let two_thirds_codes = lazy (match Sys.getenv_opt "FORMALRV_SURGERY_TWO_THIRDS" with
  | Some s -> List.filter (( <> ) "") (List.map (fun n -> String.lowercase_ascii (String.trim n)) (String.split_on_char ',' s))
  | None -> [])
let rounds (b : block) : int =
  if List.mem (String.lowercase_ascii b.name) (Lazy.force two_thirds_codes) then (2 * b.d + 2) / 3 else b.d

(** Syndrome bits one extraction of this block writes.             [A8c]
      width = rounds x checkCount
    EXACT, not a bound.  The band allocator (Rules1) lays these end to end and
      never overlaps them — that is A8d. Machine overflow must be refused before
      this count becomes an index literal; it can otherwise wrap to zero. *)
let syndrome_width (b : block) : int = Gexpr.checked_mul (rounds b) (check_count b)

(** Ancilla tiles a k-patch chain merge needs.                     [A7d]
    `chainAncTiles d k = k*d - 1` — the seam between k patches at distance d. *)
let chain_anc_tiles (d : int) (k : int) : int = (k * d) - 1

(* ── §2.  The rotated surface code — the DEFAULT the corpus uses. ─────────── *)

(** Rotated surface patch of odd distance [d]: d^2 data qubits, one logical,
    d^2 - 1 checks.  Supplied as a CONSTRUCTOR, not baked in: a user who
    declares a different family gets that family. *)
let rotated_surface (d : int) : block =
  (* AN EXACT PORT OF `FormalRV/QEC/Codes/Surface/RotatedSurface.lean`.

     IT MUST BE EXACT, AND MY OWN GENERATOR WAS A DIFFERENT CODE.  Mine had
       X-boundary checks {2,5},{3,6} and logX = the top row; Lean's has {1,2},{6,7}
       and logX = COLUMN 0.  Both are valid rotated surface codes — and that is
       precisely the danger: the compiler would have been emitting circuits for
       one code while the Lean side verified the lattice surgery of another, with
       every check green on both sides.

     ⇒ THE LEAN DEFINITION IS THE AUTHORITY.  This is `faceSupp` / `faceActive` /
       `colourFaces` / `colourChecks` transcribed, so
       `Compile/SurgeryVerified.lean` verifies the surgery of the code this
       compiler actually uses.  Owner: *"don't reinvent it, reuse it."*

     The convention (`ridx` to `rotatedSurface` in `FormalRV/QEC/Codes/Surface/RotatedSurface.lean`): data qubit (r,c) has index
     r*d + c.  A DUAL FACE (a,b), for a,b in [0,d], carries a stabiliser on its
     four corner data qubits clipped to the grid, provided the face is not a
     corner and survives the boundary trim: top/bottom face-edges keep only
     (a+b) EVEN, left/right keep only (a+b) ODD.  Colour: (a+b) even = X. *)
  let ridx r c = (r * d) + c in
  let face_supp a b =
    (if a >= 1 && b >= 1 then [ ridx (a - 1) (b - 1) ] else [])
    @ (if a >= 1 && b < d then [ ridx (a - 1) b ] else [])
    @ (if a < d && b >= 1 then [ ridx a (b - 1) ] else [])
    @ (if a < d && b < d then [ ridx a b ] else [])
  in
  let face_active a b =
    let on_tb = a = 0 || a = d in
    let on_lr = b = 0 || b = d in
    face_supp a b <> []
    && not (on_tb && on_lr)
    && ((not on_tb) || (a + b) mod 2 = 0)
    && ((not on_lr) || (a + b) mod 2 = 1)
  in
  let colour_faces x_colour =
    List.concat
      (List.init (d + 1) (fun a ->
           List.filter_map
             (fun b ->
               if face_active a b && (((a + b) mod 2 = 0) = x_colour) then Some (a, b)
               else None)
             (List.init (d + 1) (fun b -> b))))
  in
  let colour_checks kind x_colour =
    List.map
      (fun (a, b) -> uniform (kind) (face_supp a b))
      (colour_faces x_colour)
  in
  { name = "Surface"
  ; n = d * d
  ; k = 1
  ; d
  ; stabs = colour_checks PX true @ colour_checks PZ false
    (* AND THE LOGICALS ARE LEAN'S TOO (`logicalXSupp` to `logicalZ` in `FormalRV/QEC/Codes/Surface/RotatedLogical.lean`):
         logicalX = COLUMN 0, logicalZ = ROW 0.  Mine had them the other way
         round, which on its own would have made every merge measure the
         conjugate operator. *)
  ; log_x = [ uniform (PX) (List.init d (fun r -> ridx r 0)) ]
  ; log_z = [ uniform (PZ) (List.init d (fun c -> ridx 0 c)) ]
  ; phases = []; tgates = [] }

(** The rotated surface code's transversal H̄ (arXiv:2412.01391, Fig. 1): H on every data qubit,
    then the π/2 patch rotation (r, c) -> (c, d-1-r) of this code's indexing (qubit (r, c) is
    r*d + c), which maps the X- and Z-type faces H exchanged back onto the declared ones and logical
    X (column 0) onto logical Z (row 0).  A declaration like any other: `Sysc_transversal`
    certifies it. *)
let rotated_surface_h (d : int) : tgate =
  { tname = "H"; tops = List.init (d * d) (fun q -> ("H", [ q ]))
  ; trelabel = Some (Array.init (d * d) (fun q -> let r = q / d and c = q mod d in (c * d) + (d - 1 - r))) }

(** A code with its built-in transversal gates attached (the rotated surface code's H̄), for
    `--opt transversal-gates`; any other code as it is. *)
let with_builtin_tgates (b : block) : block =
  if b.name = "Surface" && b.n = b.d * b.d && b.tgates = [] then { b with tgates = [ rotated_surface_h b.d ] } else b

(* Litinski, arXiv:1808.02892v3, Appendix A Figure 37: the six-boundary
   two-qubit patch, using the shown width 2d rather than the optional 2d-1.
   Coordinates grow right/down from the top-left data vertex. Bright faces
   are Z and dark faces X. This is a different geometry and orientation from
   the authority-bound [rotated_surface] constructor above.

   The chosen basis is X1 top-right, Z1 top-left, X2 bottom-right, Z2
   bottom-left. Left vertical X represents X1 X2, right vertical Z represents
   Z1 Z2. Thus the six labels follow the paper's order counterclockwise in
   these coordinates. [d] is the paper's distance parameter; [check_wf]
   validates the stabilizer algebra, not a minimum-distance computation. *)
let two_qubit_surface (d : int) : block =
  if d < 3 || d mod 2 = 0 then
    invalid_arg "two-qubit surface patch requires odd distance at least three";
  let width = Gexpr.checked_mul 2 d in
  let n = Gexpr.checked_mul width d in
  let at x y = y * width + x in
  let interiors = List.concat (List.init (d - 1) (fun y ->
    List.init (width - 1) (fun x ->
      uniform (if (x + y) mod 2 = 0 then PZ else PX)
        [at x y; at (x + 1) y; at x (y + 1); at (x + 1) (y + 1)]))) in
  let pairs kind start dx dy = List.init ((d - 1) / 2) (fun i ->
    let x,y = start i in
    uniform kind [at x y; at (x + dx) (y + dy)]) in
  let boundaries =
    pairs PX (fun i -> 2 * i, 0) 1 0
    @ pairs PZ (fun i -> d + 2 * i, 0) 1 0
    @ pairs PX (fun i -> 1 + 2 * i, d - 1) 1 0
    @ pairs PZ (fun i -> d + 1 + 2 * i, d - 1) 1 0
    @ pairs PZ (fun i -> 0, 1 + 2 * i) 0 1
    @ pairs PX (fun i -> width - 1, 2 * i) 0 1 in
  let xs,zs = List.partition (fun row -> uniform_kind row = Some PX)
      (interiors @ boundaries) in
  { name = "SurfaceTwoQubit"; n; k = 2; d; stabs = xs @ zs
  ; log_x = [uniform PX (List.init (d + 1) (fun x -> at (d - 1 + x) 0));
             uniform PX (List.init d (fun x -> at (d + x) (d - 1)))]
  ; log_z = [uniform PZ (List.init d (fun x -> at x 0));
             uniform PZ (List.init (d + 1) (fun x -> at x (d - 1)))]
  ; phases = []; tgates = [] }

(* ── §3.  A6c — the declared code is CHECKED, not assumed. ───────────────── *)

type wf_report = { wf_ok : bool; wf_notes : string list }

(** Rank over GF(2) of the SYMPLECTIC rows of [ops] — X half at bit `q`, Z half
    at bit `n + q`, a `Y` in both — using machine-word XOR rows.  Dependent or
    repeated rows are permitted; repeated qubits within a row are rejected by
    `check_wf` before reaching this helper.  For a CSS declaration this is
    `rank(Hx) + rank(Hz)`, and that is exactly the number `k = n - rank` needs. *)
let symplectic_analysis (n : int) (ops : oper list) : int * bool =
  (* The second result is a sign-consistency test for commuting, well-formed
     rows. check_wf checks those prerequisites separately before accepting. *)
  let word = Sys.int_size in
  let width = 2 * n in
  let words = max 1 ((n + word - 1) / word) in
  let pivots = Array.make (max width 1) None in
  let rank = ref 0 and consistent = ref true in
  let parity bits =
    let value = ref bits and shift = ref 1 in
    while !shift < word do
      value := !value lxor (!value lsr !shift);
      shift := 2 * !shift
    done;
    !value land 1 in
  List.iter (fun o ->
    (* Canonical form i^phase X^x Z^z. Each Y contributes iXZ, so phase
       must travel through elimination; binary rank alone misses -I. *)
    let x = Array.make words 0 and z = Array.make words 0 in
    let phase = ref (if o.negative then 2 else 0) in
    let set row q = row.(q / word) <- row.(q / word) lor (1 lsl (q mod word)) in
    List.iter (fun (q, p) -> if q >= 0 && q < n then begin
      if p <> PZ then set x q;
      if p <> PX then set z q;
      if p = PY then phase := (!phase + 1) land 3 end) o.sites;
    let q = ref (width - 1) and inserted = ref false in
    while !q >= 0 && not !inserted do
      let row,bit = if !q < n then x,!q else z,!q-n in
      if row.(bit / word) land (1 lsl (bit mod word)) <> 0 then begin
        match pivots.(!q) with
        | None -> pivots.(!q) <- Some (x,z,!phase); incr rank; inserted := true
        | Some (px,pz,pp) ->
            let crossings = ref 0 in
            for j = 0 to words-1 do
              crossings := !crossings lxor parity (z.(j) land px.(j));
              x.(j) <- x.(j) lxor px.(j);
              z.(j) <- z.(j) lxor pz.(j)
            done;
            phase := (!phase + pp + 2 * !crossings) land 3
      end;
      decr q
    done;
    if not !inserted && !phase <> 0 then consistent := false) ops;
  !rank, !consistent

let symplectic_rank (n : int) (ops : oper list) : int =
  fst (symplectic_analysis n ops)

(** Kind-blind rank of the supports — kept for callers that reason about a CSS
    half on its own. *)
let support_rank (n : int) (ops : oper list) : int =
  symplectic_rank n (List.map (fun o -> uniform PX (support o)) ops)

(** Symplectic commutation of two rows: they commute iff the number of sites on
    which BOTH act with DIFFERENT letters is even.  This is the general test;
    "same type, therefore fine" is its CSS corollary, not its definition. *)
let commutes (a : oper) (b : oper) : bool =
  let clashes =
    List.fold_left
      (fun acc (q, p) ->
        match letter_at b q with Some p' when p' <> p -> acc + 1 | _ -> acc)
      0 a.sites
  in
  clashes mod 2 = 0

(** Every row is CSS-shaped: nonempty, one letter, and that letter X or Z.  The
    consumers that need this — the CSS encoder, the transversal readout, the
    CNOT-only extraction schedule — ask it and refuse by name otherwise. *)
let is_css (b : block) : bool =
  List.for_all (fun o -> match uniform_kind o with Some PX | Some PZ -> true | _ -> false)
    (b.stabs @ b.log_x @ b.log_z)

(* Dense X/Z halves of one row, for the pairwise walks below. *)
type halves = { hx : Bytes.t; hz : Bytes.t }

let halves (width : int) (o : oper) : halves =
  let mk () = Bytes.make ((width + 7) / 8) '\000' in
  let hx = mk () and hz = mk () in
  let set m q =
    let i = q lsr 3 and bit = 1 lsl (q land 7) in
    Bytes.unsafe_set m i (Char.unsafe_chr (Char.code (Bytes.unsafe_get m i) lor bit))
  in
  List.iter
    (fun (q, p) ->
      if q >= 0 && q < width then begin
        if p <> PZ then set hx q;
        if p <> PX then set hz q
      end)
    o.sites;
  { hx; hz }

let has (m : Bytes.t) (q : int) : bool =
  Char.code (Bytes.unsafe_get m (q lsr 3)) land (1 lsl (q land 7)) <> 0

(** `commutes`, with the DENSE operand pre-expanded: O(|sparse|) per pair. *)
let commutes_dense (width : int) (sparse : oper) (dense : halves) : bool =
  let n = ref 0 in
  List.iter
    (fun (q, p) ->
      if q >= 0 && q < width then begin
        if p <> PZ && has dense.hz q then incr n;
        if p <> PX && has dense.hx q then incr n
      end)
    sparse.sites;
  !n land 1 = 0

(* Dense logical representatives can contain thousands of sites. The same
   symplectic parity is a bitwise intersection followed by population parity;
   Zarith performs that exact integer operation in word-sized chunks. Signs do
   not affect commutation. Shape/sign-consistency checks remain separate. *)
let packed_halves width op =
  let h = halves width op in
  Z.of_bits (Bytes.to_string h.hx), Z.of_bits (Bytes.to_string h.hz)

let commutes_packed (ax,az) (bx,bz) =
  ((Z.popcount (Z.logand ax bz) land 1) lxor
   (Z.popcount (Z.logand az bx) land 1)) = 0

(** A6c, GENERAL: every row well-formed, the checks pairwise commuting, `k`
    equal to `n - rank` of the symplectic check matrix, the declared logicals
    commuting with every check, and the logicals forming a SYMPLECTIC BASIS —
    `X̄ᵢ` anticommuting with `Z̄ᵢ` and commuting with every other `Z̄ⱼ`.  The last
    one is what makes `k` declared pairs into `k` independent qubits, and `LP2`
    shipped without it.
    NO CSS CLAUSE.  A mixed or signed row is a row; a code that is CSS is one
      whose rows happen to be uniform.  The consumers that need CSS ask `is_css`.
    REPORTED, never repaired.  A code that fails this is the USER's to fix —
      the compiler does not adjust it. *)
let check_wf (b : block) : wf_report =
  let notes = ref [] in
  let ok = ref true in
  let reject fmt = Printf.ksprintf (fun s -> ok := false; notes := s :: !notes) fmt in
  if b.n <= 0 || b.k <= 0 || b.k > b.n || b.d <= 0 then
    reject "invalid code parameters [[%d,%d,%d]]" b.n b.k b.d;
  List.iter (fun (label, ops) -> List.iter (fun o ->
    if o.sites = [] then reject "%s is the empty operator" label;
    let qs = support o in
    if List.length (List.sort_uniq compare qs) <> List.length qs then
      reject "%s repeats a physical qubit in %s" label (oper_pretty o);
    List.iter (fun q -> if q < 0 || q >= b.n then
      reject "%s names data qubit %d outside block length %d" label q b.n) qs) ops)
    [ ("check", b.stabs); ("logical X", b.log_x); ("logical Z", b.log_z) ];
  (* Check phases (P1): named by unique identifiers, tiling `[0, |stabs|)` in declared order,
     each with a period of at least one round when the period is a literal.  `[]` is the
     single implicit phase and needs no check. *)
  if b.phases <> [] then begin
    let ident s = s <> "" && not (s.[0] >= '0' && s.[0] <= '9')
      && String.for_all (function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true | _ -> false) s in
    let names = List.map (fun ph -> ph.pname) b.phases in
    List.iter (fun nm -> if not (ident nm) then reject "check phase name `%s` is not an identifier" nm) names;
    if List.length (List.sort_uniq compare names) <> List.length names then
      reject "check phase names are not unique: %s" (String.concat ", " names);
    let checks = List.length b.stabs in
    let ends = List.fold_left (fun at ph ->
      if ph.lo <> at then
        reject "check phase `%s` starts at check %d, but the previous phase ends at %d" ph.pname ph.lo at;
      if ph.hi <= ph.lo then reject "check phase `%s` has the empty range [%d,%d)" ph.pname ph.lo ph.hi;
      (match ph.period with
       | Gexpr.Lit p when p < 1 -> reject "check phase `%s` has period %d; a period is at least 1 round" ph.pname p
       | _ -> ());
      ph.hi) 0 b.phases in
    if ends <> checks then
      reject "check phases cover [0,%d), but the code declares %d checks" ends checks
  end;
  if not !ok then { wf_ok = false; wf_notes = List.rev !notes } else
  (* THE SAME PREDICATE, INDEXED.  `commutes` scans one row with `assoc` over
     the other, which is O(|a|·|b|) — right, and quadratic in the WEIGHT.  At the
     surface patch (weight 4) nothing notices; at Cain–Xu's `lp20` a logical
     averages 560 data qubits and there are 2448 of them against 3150 checks, so
     part (3) below is 4·10^10 list steps and A6c stops being a gate anyone runs.
     `commutes_dense` answers the identical question against the dense operand's
     X/Z halves in O(|sparse|). *)
  let width = b.n in
  let budget = ref 8 in
  let note fmt = Printf.ksprintf (fun s -> ok := false;
    if !budget > 0 then (decr budget; notes := s :: !notes)) fmt in
  (* (1) every pair of checks commutes — the symplectic condition, of which
     `Hx . Hz^T = 0` is the CSS special case. *)
  let dense = List.map (fun s -> (s, halves width s)) b.stabs in
  let rec pairs = function
    | [] -> ()
    | (s1, _) :: rest ->
        List.iter (fun (s2, m2) -> if not (commutes_dense width s1 m2) then
          note "checks anticommute: %s and %s" (oper_pretty s1) (oper_pretty s2)) rest;
        pairs rest
  in
  pairs dense;
  (* (2) k = n - rank of the symplectic check matrix. *)
  let r, signed_consistent = symplectic_analysis b.n b.stabs in
  if b.k <> b.n - r then
    note "declared k=%d disagrees with n-rank(checks)=%d (symplectic rank %d)" b.k (b.n - r) r;
  if not signed_consistent then
    note "inconsistent signed stabilizers: a dependency has nontrivial identity phase";
  (* (3) the logicals commute with every check — that is what makes them
     LOGICAL rather than detectable. *)
  List.iter
    (fun l ->
      let ml = halves width l in
      List.iter
        (fun s -> if not (commutes_dense width s ml) then
          note "logical %s anticommutes with check %s" (oper_pretty l) (oper_pretty s))
        b.stabs)
    (b.log_x @ b.log_z);
  (* (4) k logicals of each type are declared. *)
  if List.length b.log_x <> b.k || List.length b.log_z <> b.k then
    note "declares k=%d but %d logX and %d logZ representatives" b.k
      (List.length b.log_x) (List.length b.log_z);
  (* (5) **THE LOGICALS PAIR — A LIST OF LOGICALS IS NOT A BASIS.** [2026-09-04]
     `X̄ᵢ` must ANTICOMMUTE with `Z̄ᵢ` and COMMUTE with `Z̄ⱼ` for `j <> i` — the
     symplectic form must be the IDENTITY.  `LP2` shipped with the ALL-ZERO
     matrix, `check_wf` accepted it, and `Shor_LP2.qec` shipped a `codes:`
     block with no faithful reading as two independent qubits.  GUARDED ON (4). *)
  if List.length b.log_x = b.k && List.length b.log_z = b.k then begin
    let same_axis label ops =
      let uniform = match ops with
        | [] -> true
        | first :: _ -> (match uniform_kind first with
            | None -> false
            | Some kind -> List.for_all (fun row -> uniform_kind row = Some kind) ops) in
      let rec pairs = function
        | [] -> ()
        | (a,_) :: rest ->
            List.iter (fun (b,dense) -> if not (commutes_dense width a dense) then
              note "logical %s representatives anticommute: %s and %s"
                label (oper_pretty a) (oper_pretty b)) rest;
            pairs rest in
      if not uniform then pairs (List.map (fun row -> row,halves width row) ops) in
    same_axis "X" b.log_x;
    same_axis "Z" b.log_z;
    let zmaps = List.map (packed_halves width) b.log_z in
    List.iteri
      (fun i (lx : oper) ->
        let mx = packed_halves width lx in
        List.iteri
          (fun j mz ->
            let commute = commutes_packed mx mz in
            let want_commute = i <> j in
            if commute <> want_commute then
              note
                "logical basis is not symplectic: %s and %s %s, and a basis needs \
                 them to %s (X-bar_%d against Z-bar_%d)"
                (oper_pretty lx) (oper_pretty (List.nth b.log_z j))
                (if commute then "COMMUTE" else "ANTICOMMUTE")
                (if want_commute then "commute" else "anticommute") i j)
          zmaps)
      b.log_x
  end;
  { wf_ok = !ok; wf_notes = List.rev !notes }

(* Logical representatives belong to the declared base code. Canonical-product
   merged types are dependent descriptors in Qec_ast, not guessed [[n,k,d]]
   blocks or partial base-check lists. *)

(** The data qubits a logical operator of the given kind acts on, for logical
    index [j].  READ OFF THE DECLARATION — this is the user's code saying which
    physical qubits carry the logical operator, and it is what makes a logical
    measurement transversal rather than a syndrome round. *)
let logical_support (b : block) (k : pauli) (j : int) : int list =
  let reps = match k with PX -> b.log_x | PZ -> b.log_z | PY -> b.log_z in
  match List.nth_opt reps j with
  | Some o -> support o
  | None -> []

(** The declared representative ROW — sign and per-site letters — of logical
    [j] on the X or Z side.  A general code's representative need not be
    uniform, so a consumer that emits a circuit reads THIS, not `logical_support`. *)
let logical_row (b : block) (k : pauli) (j : int) : oper option =
  List.nth_opt (match k with PX -> b.log_x | PZ -> b.log_z | PY -> b.log_z) j

(** The basis a transversal measurement of this logical uses: 0 = Z, 1 = X.
    A `Y` logical has no single-basis transversal reading on a CSS code — it is
      `X·Z` up to phase — so it is REFUSED by the caller rather than silently
      measured in Z, which would return the wrong bit with no error anywhere. *)
let logical_basis (k : pauli) : pauli option =
  match k with PZ -> Some PZ | PX -> Some PX | PY -> None

(* ── §6.  A NON-SURFACE CODE, SO "GENERAL qLDPC" IS DEMONSTRATED, NOT CLAIMED.

   Owner, 2026-08-31: *"this should work for general qLDPC Code, not just Surface
   code."*  The seam construction reads only the stabiliser list, the logical
   representatives and `n` — nothing geometric — so it SHOULD carry over.  A
   claim like that is worth exactly what tests it, so here is a code with a
   different length, a different check weight and a different logical support. ── *)

(** The [[7,1,3]] Steane code.  NOT A SURFACE PATCH: 7 data qubits (not a
    square), 6 checks of weight 4 (not a mix of 4 and 2), and logicals of weight
    3 supported on {0,1,2} rather than a lattice row. *)
let steane : block =
  (* THE HAMMING [7,4,3] PARITY CHECKS, AND I FIRST WROTE THEM WRONG.
     My initial guess `{0,1,2,3} {1,2,4,5} {2,3,5,6}` is not a parity-check matrix
     of the Hamming code, and `Z[0]Z[1]Z[2]` overlaps `X[0]X[1]X[2]X[3]` in THREE
     qubits — odd, so they anticommute and the declared "logical" is not logical.
     TWO CHECKS CAUGHT IT INDEPENDENTLY: `check_wf` reported `wf=BAD` (A6c: the
       logicals must commute with every stabiliser) and the seam's P1 reported the
       consequence.  The defect was in the CODE DECLARATION, which is exactly the
       thing A6c exists to refuse — and exactly what owner's rule 1 makes the
       user's responsibility rather than the compiler's to paper over.
     The real checks are the Hamming columns: {3,4,5,6} {1,2,5,6} {0,2,4,6}. *)
  let x = [ [ 3; 4; 5; 6 ]; [ 1; 2; 5; 6 ]; [ 0; 2; 4; 6 ] ] in
  { name = "Steane"
  ; n = 7
  ; k = 1
  ; d = 3
  ; stabs =
      List.map (fun sup -> uniform (PX) (sup)) x
      @ List.map (fun sup -> uniform (PZ) (sup)) x
  ; log_x = [ uniform (PX) ([ 0; 1; 2 ]) ]
  ; log_z = [ uniform (PZ) ([ 0; 1; 2 ]) ]; phases = []; tgates = [] }

(** A rate-carrying block with k > 1 — the case the surface patch never exercises
    and where `logical_per_block` stops being 1.  Deliberately small: the point
    is that the seam construction does not branch on the family, not that this
    particular code is useful. *)
let two_logical : block =
  let x1 = [ 0; 1; 2; 3 ] and x2 = [ 2; 3; 4; 5 ] in
  { name = "LP2"
  ; n = 6
  ; k = 2
  ; d = 2
  ; stabs = [ uniform (PX) (x1); uniform (PX) (x2)
            ; uniform (PZ) (x1); uniform (PZ) (x2) ]
  (* **A SYMPLECTIC BASIS, AND THE OLD ONE WAS NOT.**            [2026-09-04]

     IT WAS `logX = X{0,1}, X{4,5}` AND `logZ = Z{0,1}, Z{4,5}` — every X/Z
       pair meeting in TWO positions, so the symplectic matrix was `[[0,0],[0,0]]`
       where two independent qubits need `[[1,0],[0,1]]`.  Each logical X
       commuted with its own logical Z; and `X{0,1}·X{4,5} = {0,1,4,5}` IS the
       product of the two X stabilisers, so the two representatives named ONE
       encoded qubit.  Nothing checked it — see `check_wf` clause (5), added with
       this repair.

     THE REPLACEMENT IS THE CHEAPEST ONE THAT PAIRS.  Symplectic matrix
       `[[1,0],[0,1]]`; all four commute with all four checks; no representative
       and no product of them lies in the stabiliser group
       `{∅, {0,1,2,3}, {2,3,4,5}, {0,1,4,5}}`; minimum nontrivial weight is still
       2, so `d = 2` stands.
     ONE OF THE FOUR HAS TO GROW.  The only weight-2 elements of the normaliser
       are `{0,1}`, `{2,3}` and `{4,5}`, and they are all in ONE class — so no
       basis of this block holds both index-0 representatives at weight 2.  The Z
       side is the cheaper one to grow: `logical_support … PX 0` keeps weight 2,
       which is what the emitted `measure X[…] -> c[i*6, i*6+2)` bands are sized
       by. *)
  ; log_x = [ uniform (PX) ([ 0; 1 ])
            ; uniform (PX) ([ 1; 2; 4 ]) ]
  ; log_z = [ uniform (PZ) ([ 0; 2; 4 ])
            ; uniform (PZ) ([ 0; 1 ]) ]; phases = []; tgates = [] }

(** THE [[5,1,3]] CODE — THE SMALLEST PERFECT CODE, AND NOT CSS.  Its four
    generators `XZZXI` and cyclic shifts each carry BOTH letters, so nothing about
    it can be expressed as an `Hx`/`Hz` pair.  It is here as the built-in control
    that the general row representation, the symplectic `check_wf`, the general
    extraction schedule and the Lean readers all accept a non-CSS declaration —
    and that the CSS-only consumers (`Css_prep`, the transversal readout) refuse
    it BY NAME rather than by silently reading one letter. *)
let five_qubit : block =
  { name = "FiveQubit"
  ; n = 5
  ; k = 1
  ; d = 3
  ; stabs = List.map oper_of_word [ "XZZXI"; "IXZZX"; "XIXZZ"; "ZXIXZ" ]
  ; log_x = [ oper_of_word "XXXXX" ]
  ; log_z = [ oper_of_word "ZZZZZ" ]; phases = []; tgates = [] }

(* ── §3b.  THE TWO CAIN–XU LIFTED-PRODUCT CODES.               [brief §3.2] ──

   `Code_lp` carries their check matrices and logical basis as DATA (see that
   module's header for where every number comes from and how it was cross-checked).
   Here they become `block`s: the checks are already data-qubit supports, and a
   logical is decoded from its hex bitset exactly as `FormalRV.QEC.bitsToVec`
   decodes it — bit `i` set means the operator acts on data qubit `i`.

   `d` IS AN UPPER BOUND (`[[4350,1224,≤20]]`, `[[1122,148,≤20]]`), so
     `Code.rounds` = 20 is derived from a bound, not from a measured distance.
     This is a chosen schedule parameter, not a proved distance lower bound or
     fault-tolerance guarantee for the emitted bare-ancilla extraction circuit. *)

(** Decode one hex bitset (LOW nibble LAST, as `Nat` literals print) into the
    ascending list of set bit positions.  The whole logical basis is stored this
    way because a `[[4350,1224]]` basis is ~1.5 million set bits and the hex is the
    same bytes the Lean import carries. *)
let support_of_hex (h : string) : int list =
  let len = String.length h in
  let acc = ref [] in
  for i = len - 1 downto 0 do
    let nib =
      match h.[i] with
      | '0' .. '9' as c -> Char.code c - Char.code '0'
      | 'a' .. 'f' as c -> Char.code c - Char.code 'a' + 10
      | 'A' .. 'F' as c -> Char.code c - Char.code 'A' + 10
      | c -> failwith (Printf.sprintf "code_lp: `%c` is not a hex digit" c)
    in
    let base = (len - 1 - i) * 4 in
    for b = 3 downto 0 do
      if nib land (1 lsl b) <> 0 then acc := (base + b) :: !acc
    done
  done;
  !acc

let lp_block ~(name : string) ~(n : int) ~(k : int) ~(d : int)
    ~(hx : int list list) ~(hz : int list list) ~(lx : string array)
    ~(lz : string array) : block =
  { name
  ; n
  ; k
  ; d
  ; stabs =
      List.map (fun sup -> uniform (PX) (sup)) hx
      @ List.map (fun sup -> uniform (PZ) (sup)) hz
  ; log_x =
      Array.to_list
        (Array.map (fun h -> uniform (PX) (support_of_hex h)) lx)
  ; log_z =
      Array.to_list
        (Array.map (fun h -> uniform (PZ) (support_of_hex h)) lz); phases = []; tgates = [] }

(** Cain–Xu's MEMORY code, LP(A, A†) at ℓ = 75 on the 3×7 seed — `[[4350,1224,≤20]]`.
    BUILT LAZILY.  The block materialises 1224 logical supports averaging ~560
    data qubits each; paying for that when the compile targets the surface code
    would be a megabyte of allocation per run for nothing. *)
let lp20 : block Lazy.t =
  lazy
    (lp_block ~name:"LP20" ~n:4350 ~k:1224 ~d:20 ~hx:Code_lp.lp20_hx ~hz:Code_lp.lp20_hz
       ~lx:Code_lp.lp20_lx_hex ~lz:Code_lp.lp20_lz_hex)

(** Cain–Xu's PROCESSOR code, LP(A, A†) at ℓ = 33 on the 3×5 seed —
    `[[1122,148,≤20]]`. *)
let lpproc : block Lazy.t =
  lazy
    (lp_block ~name:"LPProc" ~n:1122 ~k:148 ~d:20 ~hx:Code_lp.lpproc_hx
       ~hz:Code_lp.lpproc_hz ~lx:Code_lp.lpproc_lx_hex ~lz:Code_lp.lpproc_lz_hex)

(* ── THE CODE REGISTRY.                                             [owner] ──

   Owner: *"The compiler should be aware of the code first before compile.  For this
   project, you first add default Surface code / LP code.  In the future, user can
   define their own code and ask compiler to automatically compile."*

   THE CODE WAS A COMMAND-LINE FLAG, WHICH IS THE WRONG PLACE FOR IT.  A program is
     compiled AGAINST a code - every round count, every check weight, every logical
     support and every ancilla footprint is a function of it - so which code a source
     targets is a property of the SOURCE, not of the invocation.  Two runs of the same
     file with different flags produced two different programs and neither artifact
     recorded which.

   THE REGISTRY IS THE EXTENSION POINT.  A name resolves to a builder; the defaults
     are the surface code and the LP code the owner named, plus Steane.  A
     user-defined code becomes one more entry - and, when the `.qppm` learns to carry
     a full `codes:` block the way the `.qec` already does, one more source of
     builders with no change to anything downstream. *)

type builder = { bname : string; bmake : int -> block; bparam : bool }

let registry : builder list =
  [ { bname = "surface"; bmake = (fun d -> rotated_surface d); bparam = true }
  ; { bname = "steane"; bmake = (fun _ -> steane); bparam = false }
  ; { bname = "lp2"; bmake = (fun _ -> two_logical); bparam = false }
    (* THE PAPER'S OWN TWO CODES, not a toy standing in for them.  `lp2` above is
       the k>1 FIXTURE (six qubits); these are the [[4350,1224,≤20]] memory block and
       the [[1122,148,≤20]] processing block Cain–Xu 2026 actually specifies. *)
  ; { bname = "lp20"; bmake = (fun _ -> Lazy.force lp20); bparam = false }
  ; { bname = "lpproc"; bmake = (fun _ -> Lazy.force lpproc); bparam = false }
  ; { bname = "fivequbit"; bmake = (fun _ -> five_qubit); bparam = false } ]

let registry_names () : string = String.concat " | " (List.map (fun b -> b.bname) registry)

(** Resolve a declared code name.  NEVER a silent default: an unknown name is an
    error naming what IS available, because compiling against the wrong code is a
    program that is wrong in every derived number and looks perfectly well-formed. *)
let of_name (nm : string) (d : int) : block =
  let key = String.lowercase_ascii (String.trim nm) in
  let key = if key = "lp" then "lp2" else key in
  match List.find_opt (fun b -> b.bname = key) registry with
  | Some b -> b.bmake d
  | None ->
      failwith
        (Printf.sprintf "unknown code `%s` — the registry holds: %s" nm (registry_names ()))


(** Resolve the code a SOURCE selects.  A `codes:` block written in the
    `.qppm` is the user's own declaration and wins over the registry: the same
    text the `.qec` prints, parsed by the same grammar (`oper_parse`).  The
    selection's `d=` must agree with the declared triple — a distance is not a
    parameter of a written code.  An unknown name is an error naming what IS
    available; nothing defaults silently. *)
let resolve ?(declared : block list = []) (nm : string) (d : int) : block =
  let key = String.lowercase_ascii (String.trim nm) in
  match List.find_opt (fun b -> String.lowercase_ascii b.name = key) declared with
  | Some b ->
      if b.d <> d then
        failwith
          (Printf.sprintf "code `%s` is declared as [[%d,%d,%d]] but selected with d=%d"
             b.name b.n b.k b.d d);
      b
  | None -> of_name nm d

(* ── Planar geometry read from a declaration (faces of tiles, logical directions). ── *)

(* Are [checks], on a block of [n] data qubits, faces of w x w planar patches
   tiling the block?  Read from the declared `[[n,k,d]]` and `stab` rows only:
     - w * w divides n: tile t holds the block's data qubits t * w^2 .. (t + 1) * w^2 - 1 on its
       own w x w grid, offset r * w + c at row r, column c (the index convention of
       [rotated_surface], per tile);
     - every check's support is exactly the data qubits of one face (a, b), 0 <= a, b <= w, of
       one tile's grid: the grid points (r, c) with r in {a - 1, a} and c in {b - 1, b} (a face
       on the border keeps the points inside the grid), each qubit at most once;
     - no two checks have the same face of the same tile, so each check's measure qubit has a
       face of its own, at distance one from every data qubit it couples to.
   `local-rounds` (Sysc_expand.local_round), hook-safe ladders and lattice surgery read it.  Such a
   round's two-qubit gates are each between a measure qubit and a data qubit of its own
   face (C2 holds every gate of a round helper to its check's template): the native
   nearest-neighbour couplers of one patch, which the owner's decision does not route.  A check
   over several tiles, a long-range check or two checks on one face is not one, and the rounds
   that measure it keep their routes.  No code is named: the test is the same function of the
   declaration for every code. *)
let faces_of_tiles ~(n : int) ~(w : int) (checks : oper list) : bool =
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
  List.for_all (fun (s : oper) ->
    let q = List.map fst s.sites in
    let supp = List.sort_uniq compare q in
    List.length supp = List.length q && supp <> [] &&
    (let t = List.hd supp / area in
     List.for_all (fun x -> x >= 0 && x < n && x / area = t) supp &&
     let local = List.map (fun x -> x - t * area) supp in
     Hashtbl.mem faces local && not (Hashtbl.mem used (t, local))
     && (Hashtbl.replace used (t, local) (); true))) checks

(* a width w >= 2 whose tiles the checks are faces of (one planar patch first) *)
let face_width (n : int) (checks : oper list) : int option =
  let planar = int_of_float (Float.round (sqrt (float_of_int n))) in
  if planar >= 2 && planar * planar = n && faces_of_tiles ~n ~w:planar checks then Some planar
  else
    let rec go w = if w * w > n then None
      else if n mod (w * w) = 0 && faces_of_tiles ~n ~w checks then Some w else go (w + 1) in
    go 2

(* where the code's logicals of Pauli [p] run in its tiles of width [w] *)
let logical_direction (code : block) ~(w : int) (p : pauli) : [ `Row | `Col ] option =
  let area = w * w in
  let logicals = List.filter (fun o -> uniform_kind o = Some p)
      (if p = PX then code.log_x else code.log_z) in
  let dirs = List.concat_map (fun (l : oper) ->
    let tiles = Hashtbl.create 8 in
    List.iter (fun i -> Hashtbl.replace tiles (i / area)
                  ((i mod area) :: Option.value ~default:[] (Hashtbl.find_opt tiles (i / area)))) (support l);
    Hashtbl.fold (fun _ pts acc ->
      if List.length pts < 2 then acc
      else
        let one f = List.length (List.sort_uniq compare (List.map f pts)) = 1 in
        (if one (fun x -> x / w) then `Row else if one (fun x -> x mod w) then `Col else `Mixed) :: acc) tiles [])
    logicals in
  match List.sort_uniq compare dirs with
  | [ `Row ] -> Some `Row
  | [ `Col ] -> Some `Col
  | _ -> None

