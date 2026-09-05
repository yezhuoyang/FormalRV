(* ────────────────────────────────────────────────────────────────────────────
   THE CODE IS THE USER'S INPUT.                                    [req. 1]

   Owner's rule 1: *the code blocks are specified by the User; the compiler just
   handles the compilation once the code is fixed.*

   So EVERY code-derived number the compiler emits — the extraction round count,
   the syndrome band width, the merge ancilla size, the merged block's [[n,k,d]]
   — is a FUNCTION OF THIS RECORD.  Nothing below is a constant.

   ⚠ THIS IS THE OBLIGATION A6b.  The Lean emitter it replaces had `d` as a
     per-job numeral at five sites (scripts/EmitQecFromQppm.lean) and
     `checkCount = d*d - 1` hardcoded.  A distance change there moved five
     derived columns and nothing said so.
   ──────────────────────────────────────────────────────────────────────────── *)

type pauli = PX | PY | PZ

let pauli_pretty = function PX -> "X" | PY -> "Y" | PZ -> "Z"

(** One stabiliser generator or logical operator: a Pauli on named data qubits.
    `support` is the list of DATA qubit indices the operator acts on. *)
type oper = { op_kind : pauli; support : int list }

let oper_pretty (o : oper) : string =
  String.concat ""
    (List.map (fun q -> Printf.sprintf "%s[%d]" (pauli_pretty o.op_kind) q) o.support)

(** A code block, exactly as the `codes:` section declares it.

    ⚠ `[[n,k,d]]` IS THE CODE, NOT THE FOOTPRINT.  The papers quote 2(d+1)^2 —
      1568 for GE2021, 1352 for Gidney 2025 — which is a patch's PHYSICAL
      footprint including syndrome ancillas and inter-patch spacing.  `n` here is
      the DATA qubit count of the rotated patch, d^2: 729 and 625.  Writing the
      footprint into [[n,...]] would claim `rotatedSurface 27` has 1568 data
      qubits.  Both numbers are true and they are about different things. *)
type block =
  { name : string
  ; n : int                       (* data qubits *)
  ; k : int                       (* logical qubits per block *)
  ; d : int                       (* distance *)
  ; stabs : oper list             (* the checks — X-type and Z-type *)
  ; log_x : oper list             (* logical X representatives, one per k *)
  ; log_z : oper list }

(** How many logical qubits one block of this family holds.  ★ The A5 addressing
    rule turns on this being 1: at k = 1 the inverse of the flat map is the
    identity and no division is needed.  At k > 1 it is REFUSED by name — see
    `Rules1.band_resolve`. *)
let logical_per_block (b : block) : int = b.k

(** ★ THE CHECK COUNT IS READ OFF THE DECLARED STABILISERS, NOT COMPUTED FROM d.
    For the rotated surface patch these agree (d^2 - 1), and that agreement is
    exactly what `check_count_matches_surface` pins — but the declaration is the
    authority, so a user-supplied qLDPC block works with no change here. *)
let check_count (b : block) : int = List.length b.stabs

(** ★ ROUNDS = THE DECLARED DISTANCE.                             [A8b]
    d rounds of extraction is what makes the syndrome record tolerant of a
    measurement error; fewer is not a cheaper program, it is a different one. *)
let rounds (b : block) : int = b.d

(** Syndrome bits one extraction of this block writes.             [A8c]
      width = rounds x checkCount
    ⚠ EXACT, not a bound.  The band allocator (Rules1) lays these end to end and
      never overlaps them — that is A8d. *)
let syndrome_width (b : block) : int = rounds b * check_count b

(** Ancilla tiles a k-patch chain merge needs.                     [A7d]
    `chainAncTiles d k = k*d - 1` — the seam between k patches at distance d. *)
let chain_anc_tiles (d : int) (k : int) : int = (k * d) - 1

(* ── §2.  The rotated surface code — the DEFAULT the corpus uses. ─────────── *)

(** Rotated surface patch of odd distance [d]: d^2 data qubits, one logical,
    d^2 - 1 checks.  Supplied as a CONSTRUCTOR, not baked in: a user who
    declares a different family gets that family. *)
let rotated_surface (d : int) : block =
  (* ★★★ AN EXACT PORT OF `FormalRV/QEC/Codes/Surface/RotatedSurface.lean`.

     ⚠⚠ IT MUST BE EXACT, AND MY OWN GENERATOR WAS A DIFFERENT CODE.  Mine had
       X-boundary checks {2,5},{3,6} and logX = the top row; Lean's has {1,2},{6,7}
       and logX = COLUMN 0.  Both are valid rotated surface codes — and that is
       precisely the danger: the compiler would have been emitting circuits for
       one code while the Lean side verified the lattice surgery of another, with
       every check green on both sides.

     ⇒ THE LEAN DEFINITION IS THE AUTHORITY.  This is `faceSupp` / `faceActive` /
       `colourFaces` / `colourChecks` transcribed, so
       `Compile/SurgeryVerified.lean` verifies the surgery of the code this
       compiler actually uses.  Owner: *"don't reinvent it, reuse it."*

     The convention (RotatedSurface.lean:33-77): data qubit (r,c) has index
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
      (fun (a, b) -> { op_kind = kind; support = face_supp a b })
      (colour_faces x_colour)
  in
  { name = "Surface"
  ; n = d * d
  ; k = 1
  ; d
  ; stabs = colour_checks PX true @ colour_checks PZ false
    (* ★ AND THE LOGICALS ARE LEAN'S TOO (RotatedLogical.lean:33-42):
         logicalX = COLUMN 0, logicalZ = ROW 0.  Mine had them the other way
         round, which on its own would have made every merge measure the
         conjugate operator. *)
  ; log_x = [ { op_kind = PX; support = List.init d (fun r -> ridx r 0) } ]
  ; log_z = [ { op_kind = PZ; support = List.init d (fun c -> ridx 0 c) } ] }

(* ── §3.  A6c — the declared code is CHECKED, not assumed. ───────────────── *)

type wf_report = { wf_ok : bool; wf_notes : string list }

(** Rank of a binary support matrix, using machine-word XOR rows. Dependent
    or repeated CHECK ROWS are permitted; repeated entries within a support
    are rejected by check_wf before reaching this helper. *)
let support_rank (n : int) (ops : oper list) : int =
  let word = Sys.int_size in
  let words = (n + word - 1) / word in
  let pivots = Array.make n None in
  let rank = ref 0 in
  List.iter (fun o ->
    let row = Array.make words 0 in
    List.iter (fun q -> if q >= 0 && q < n then
      row.(q / word) <- row.(q / word) lor (1 lsl (q mod word))) o.support;
    let q = ref (n - 1) and inserted = ref false in
    while !q >= 0 && not !inserted do
      if row.(!q / word) land (1 lsl (!q mod word)) <> 0 then begin
        match pivots.(!q) with
        | None -> pivots.(!q) <- Some row; incr rank; inserted := true
        | Some p -> for j = 0 to !q / word do row.(j) <- row.(j) lxor p.(j) done
      end;
      decr q
    done) ops;
  !rank

(** GF(2) symplectic commutation of two Pauli operators given as supports.
    Two operators of the SAME type always commute; X vs Z commute iff their
    supports overlap in an EVEN number of positions. *)
let commutes (a : oper) (b : oper) : bool =
  if a.op_kind = b.op_kind then true
  else
    let overlap =
      List.fold_left (fun acc q -> if List.mem q b.support then acc + 1 else acc) 0 a.support
    in
    overlap mod 2 = 0

(** A6c: the CSS condition (all checks pairwise commute), the [[n,k,d]]
    self-consistency, that the declared logicals commute with every check, AND
    that they form a SYMPLECTIC BASIS — `X̄ᵢ` anticommuting with `Z̄ᵢ` and
    commuting with every other `Z̄ⱼ`.  The last one is what makes `k` declared
    pairs into `k` independent qubits, and `LP2` shipped without it.
    ⚠ REPORTED, never repaired.  A code that fails this is the USER's to fix —
      the compiler does not adjust it. *)
let check_wf (b : block) : wf_report =
  let notes = ref [] in
  let ok = ref true in
  let reject fmt = Printf.ksprintf (fun s -> ok := false; notes := s :: !notes) fmt in
  if b.n <= 0 || b.k <= 0 || b.k > b.n || b.d <= 0 then
    reject "invalid code parameters [[%d,%d,%d]]" b.n b.k b.d;
  List.iter (fun (label, ops, kind) -> List.iter (fun o ->
    if o.op_kind <> kind then reject "%s has the wrong Pauli kind: %s" label (oper_pretty o);
    if List.length (List.sort_uniq compare o.support) <> List.length o.support then
      reject "%s repeats a physical qubit in support %s" label (oper_pretty o);
    List.iter (fun q -> if q < 0 || q >= b.n then
      reject "%s names data qubit %d outside block length %d" label q b.n) o.support) ops)
    [ ("X check", List.filter (fun o -> o.op_kind = PX) b.stabs, PX)
    ; ("Z check", List.filter (fun o -> o.op_kind = PZ) b.stabs, PZ)
    ; ("logical X", b.log_x, PX); ("logical Z", b.log_z, PZ) ];
  if List.exists (fun o -> o.op_kind = PY) b.stabs then
    reject "this code interface requires CSS checks; mixed/Y stabilizers require a general stabilizer-code adapter";
  if not !ok then { wf_ok = false; wf_notes = List.rev !notes } else
  (* ★★ THE SAME PREDICATE, INDEXED.  `commutes` scans one support with `List.mem`
     over the other, which is O(|a|·|b|) — right, and quadratic in the WEIGHT.  At
     the surface patch (weight 4) nothing notices; at Cain-Xu's `lp20` a logical
     averages 560 data qubits and there are 2448 of them against 3150 checks, so
     part (3) below is 4·10^10 list steps and A6c stops being a gate anyone runs.
     `par` answers the identical question — is |support a ∩ support b| even — by
     testing the SPARSE operand's qubits against a bitmap of the dense one, in
     O(|sparse|).  ⚠ The bitmap is sized by the largest index ANY operator names,
     not by `b.n`, so an out-of-range support (part (2)) is still counted here
     rather than crashing the index. *)
  let width =
    List.fold_left
      (fun acc (o : oper) -> List.fold_left (fun a q -> max a (q + 1)) acc o.support)
      1
      (b.stabs @ b.log_x @ b.log_z)
  in
  let bits (o : oper) : Bytes.t =
    let m = Bytes.make ((width + 7) / 8) '\000' in
    List.iter
      (fun q ->
        if q >= 0 && q < width then
          let i = q lsr 3 and m' = 1 lsl (q land 7) in
          Bytes.unsafe_set m i (Char.unsafe_chr (Char.code (Bytes.unsafe_get m i) lor m')))
      o.support;
    m
  in
  let par (sparse : oper) (dense : Bytes.t) : bool =
    let n = ref 0 in
    List.iter
      (fun q ->
        if q >= 0 && q < width
           && Char.code (Bytes.unsafe_get dense (q lsr 3)) land (1 lsl (q land 7)) <> 0
        then incr n)
      sparse.support;
    !n land 1 = 0
  in
  let xs = List.filter (fun (o : oper) -> o.op_kind <> PZ) b.stabs in
  let zs = List.filter (fun (o : oper) -> o.op_kind = PZ) b.stabs in
  let rx = support_rank b.n xs and rz = support_rank b.n zs in
  if b.k <> b.n - rx - rz then
    reject "declared k=%d disagrees with n-rank(Hx)-rank(Hz)=%d (ranks %d,%d)"
      b.k (b.n - rx - rz) rx rz;
  (* (1) CSS condition: Hx . Hz^T = 0, i.e. every X-check commutes with every
     Z-check.  Same-type pairs commute by construction (`commutes`'s first arm),
     so only the X-against-Z half is walked. *)
  List.iter
    (fun s2 ->
      let m2 = bits s2 in
      List.iter
        (fun s1 ->
          if not (par s1 m2) then (
            ok := false;
            notes :=
              Printf.sprintf "CSS VIOLATION: %s and %s anticommute" (oper_pretty s1)
                (oper_pretty s2)
              :: !notes))
        xs)
    zs;
  (* (2) every check's support lies inside the block. *)
  List.iter
    (fun s ->
      List.iter
        (fun q ->
          if q < 0 || q >= b.n then (
            ok := false;
            notes :=
              Printf.sprintf "check %s names data qubit %d, outside [[%d,...]]"
                (oper_pretty s) q b.n
              :: !notes))
        s.support)
    b.stabs;
  (* (3) the logicals commute with every check — that is what makes them
     LOGICAL rather than detectable. *)
  List.iter
    (fun l ->
      let ml = bits l in
      List.iter
        (fun s ->
          if s.op_kind <> l.op_kind && not (par s ml) then (
            ok := false;
            notes :=
              Printf.sprintf "logical %s anticommutes with check %s" (oper_pretty l)
                (oper_pretty s)
              :: !notes))
        b.stabs)
    (b.log_x @ b.log_z);
  (* (4) k logicals of each type are declared. *)
  if List.length b.log_x <> b.k || List.length b.log_z <> b.k then (
    ok := false;
    notes :=
      Printf.sprintf "declares k=%d but %d logX and %d logZ representatives" b.k
        (List.length b.log_x) (List.length b.log_z)
      :: !notes);
  (* ★★★ (5) **THE LOGICALS PAIR — A LIST OF LOGICALS IS NOT A BASIS.** [2026-09-04]

     ⚠⚠⚠ (3) MAKES EACH OPERATOR *LOGICAL*; NOTHING HERE MADE THE PAIR A *BASIS*.
       `X̄ᵢ` must ANTICOMMUTE with `Z̄ᵢ` and COMMUTE with `Z̄ⱼ` for `j <> i` — the
       symplectic form must be the IDENTITY.  `LP2` shipped with the ALL-ZERO
       matrix: `logX[0] = X{0,1}` and `logZ[0] = Z{0,1}` overlap in TWO positions,
       so each purported logical X commutes with its own logical Z, and
       `logX[0]·logX[1] = {0,1,4,5}` is the product of the two X stabilisers — two
       NAMES FOR ONE LOGICAL QUBIT.  `check_wf` accepted it, and
       `50_Shor_LP2.qec` shipped a `codes:` block with no faithful reading as two
       independent qubits.

     ★ THIS TREE'S OWN LEAN READER ALREADY REFUSES IT (`QParamQEC/File.lean`, the
       identical clause, with a negative control beside it).  The two
       implementations of one language disagreed, and the half nobody ran was
       this one.

     ⚠ GUARDED ON (4).  A declaration (4) has already rejected has the wrong
       number of representatives, so indexing them pairwise would report a second
       failure about the first one's cause.  `merged` ships `log_x = log_z = []`
       with `k > 0` and is never passed here, but the guard makes that safe too. *)
  if List.length b.log_x = b.k && List.length b.log_z = b.k then begin
    let zmaps = List.map bits b.log_z in
    List.iteri
      (fun i (lx : oper) ->
        List.iteri
          (fun j mz ->
            (* `par` is TRUE when the supports meet EVENLY, i.e. when they COMMUTE. *)
            let commute = par lx mz in
            let want_commute = i <> j in
            if commute <> want_commute && List.length !notes < 8 then (
              ok := false;
              notes :=
                Printf.sprintf
                  "logical basis is not symplectic: %s and %s %s, and a basis needs \
                   them to %s (X-bar_%d against Z-bar_%d)"
                  (oper_pretty lx)
                  (oper_pretty (List.nth b.log_z j))
                  (if commute then "COMMUTE" else "ANTICOMMUTE")
                  (if want_commute then "commute" else "anticommute")
                  i j
                :: !notes))
          zmaps)
      b.log_x
  end;
  { wf_ok = !ok; wf_notes = List.rev !notes }

(* Logical representatives belong to the declared base code. Canonical-product
   merged types are dependent descriptors in Qec_ast, not guessed [[n,k,d]]
   blocks or partial base-check lists. *)

(** The data qubits a logical operator of the given kind acts on, for logical
    index [j].  ★ READ OFF THE DECLARATION — this is the user's code saying which
    physical qubits carry the logical operator, and it is what makes a logical
    measurement transversal rather than a syndrome round. *)
let logical_support (b : block) (k : pauli) (j : int) : int list =
  let reps = match k with PX -> b.log_x | PZ -> b.log_z | PY -> b.log_z in
  match List.nth_opt reps j with
  | Some o -> o.support
  | None -> []

(** The basis a transversal measurement of this logical uses: 0 = Z, 1 = X.
    ⚠ A `Y` logical has no single-basis transversal reading on a CSS code — it is
      `X·Z` up to phase — so it is REFUSED by the caller rather than silently
      measured in Z, which would return the wrong bit with no error anywhere. *)
let logical_basis (k : pauli) : pauli option =
  match k with PZ -> Some PZ | PX -> Some PX | PY -> None

(* ── §6.  ★ A NON-SURFACE CODE, SO "GENERAL qLDPC" IS DEMONSTRATED, NOT CLAIMED.

   Owner, 2026-08-31: *"this should work for general qLDPC Code, not just Surface
   code."*  The seam construction reads only the stabiliser list, the logical
   representatives and `n` — nothing geometric — so it SHOULD carry over.  A
   claim like that is worth exactly what tests it, so here is a code with a
   different length, a different check weight and a different logical support. ── *)

(** The [[7,1,3]] Steane code.  ⚠ NOT A SURFACE PATCH: 7 data qubits (not a
    square), 6 checks of weight 4 (not a mix of 4 and 2), and logicals of weight
    3 supported on {0,1,2} rather than a lattice row. *)
let steane : block =
  (* ⚠⚠ THE HAMMING [7,4,3] PARITY CHECKS, AND I FIRST WROTE THEM WRONG.
     My initial guess `{0,1,2,3} {1,2,4,5} {2,3,5,6}` is not a parity-check matrix
     of the Hamming code, and `Z[0]Z[1]Z[2]` overlaps `X[0]X[1]X[2]X[3]` in THREE
     qubits — odd, so they anticommute and the declared "logical" is not logical.
     ★ TWO CHECKS CAUGHT IT INDEPENDENTLY: `check_wf` reported `wf=BAD` (A6c: the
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
      List.map (fun sup -> { op_kind = PX; support = sup }) x
      @ List.map (fun sup -> { op_kind = PZ; support = sup }) x
  ; log_x = [ { op_kind = PX; support = [ 0; 1; 2 ] } ]
  ; log_z = [ { op_kind = PZ; support = [ 0; 1; 2 ] } ] }

(** A rate-carrying block with k > 1 — the case the surface patch never exercises
    and where `logical_per_block` stops being 1.  ⚠ Deliberately small: the point
    is that the seam construction does not branch on the family, not that this
    particular code is useful. *)
let two_logical : block =
  let x1 = [ 0; 1; 2; 3 ] and x2 = [ 2; 3; 4; 5 ] in
  { name = "LP2"
  ; n = 6
  ; k = 2
  ; d = 2
  ; stabs = [ { op_kind = PX; support = x1 }; { op_kind = PX; support = x2 }
            ; { op_kind = PZ; support = x1 }; { op_kind = PZ; support = x2 } ]
  (* ★★★ **A SYMPLECTIC BASIS, AND THE OLD ONE WAS NOT.**            [2026-09-04]

     ⚠⚠⚠ IT WAS `logX = X{0,1}, X{4,5}` AND `logZ = Z{0,1}, Z{4,5}` — every X/Z
       pair meeting in TWO positions, so the symplectic matrix was `[[0,0],[0,0]]`
       where two independent qubits need `[[1,0],[0,1]]`.  Each logical X
       commuted with its own logical Z; and `X{0,1}·X{4,5} = {0,1,4,5}` IS the
       product of the two X stabilisers, so the two representatives named ONE
       encoded qubit.  Nothing checked it — see `check_wf` clause (5), added with
       this repair.

     ★ THE REPLACEMENT IS THE CHEAPEST ONE THAT PAIRS.  Symplectic matrix
       `[[1,0],[0,1]]`; all four commute with all four checks; no representative
       and no product of them lies in the stabiliser group
       `{∅, {0,1,2,3}, {2,3,4,5}, {0,1,4,5}}`; minimum nontrivial weight is still
       2, so `d = 2` stands.
     ⚠ ONE OF THE FOUR HAS TO GROW.  The only weight-2 elements of the normaliser
       are `{0,1}`, `{2,3}` and `{4,5}`, and they are all in ONE class — so no
       basis of this block holds both index-0 representatives at weight 2.  The Z
       side is the cheaper one to grow: `logical_support … PX 0` keeps weight 2,
       which is what the emitted `measure X[…] -> c[i*6, i*6+2)` bands are sized
       by. *)
  ; log_x = [ { op_kind = PX; support = [ 0; 1 ] }
            ; { op_kind = PX; support = [ 1; 2; 4 ] } ]
  ; log_z = [ { op_kind = PZ; support = [ 0; 2; 4 ] }
            ; { op_kind = PZ; support = [ 0; 1 ] } ] }

(* ── §3b.  ★★ THE TWO CAIN–XU LIFTED-PRODUCT CODES.               [brief §3.2] ──

   `Code_lp` carries their check matrices and logical basis as DATA (see that
   module's header for where every number comes from and how it was cross-checked).
   Here they become `block`s: the checks are already data-qubit supports, and a
   logical is decoded from its hex bitset exactly as `FormalRV.QEC.bitsToVec`
   decodes it — bit `i` set means the operator acts on data qubit `i`.

   ⚠ `d` IS AN UPPER BOUND (`[[4350,1224,≤20]]`, `[[1122,148,≤20]]`), so
     `Code.rounds` = 20 is derived from a bound, not from a measured distance.
     Over-declaring rounds is the safe direction; under-declaring would not be, and
     this is the one number here that is not derived. *)

(** Decode one hex bitset (LOW nibble LAST, as `Nat` literals print) into the
    ascending list of set bit positions.  ★ The whole logical basis is stored this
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
      List.map (fun sup -> { op_kind = PX; support = sup }) hx
      @ List.map (fun sup -> { op_kind = PZ; support = sup }) hz
  ; log_x =
      Array.to_list
        (Array.map (fun h -> { op_kind = PX; support = support_of_hex h }) lx)
  ; log_z =
      Array.to_list
        (Array.map (fun h -> { op_kind = PZ; support = support_of_hex h }) lz) }

(** Cain–Xu's MEMORY code, LP(A, A†) at ℓ = 75 on the 3×7 seed — `[[4350,1224,≤20]]`.
    ⚠ BUILT LAZILY.  The block materialises 1224 logical supports averaging ~560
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

(* ── ★★ THE CODE REGISTRY.                                             [owner] ──

   Owner: *"The compiler should be aware of the code first before compile.  For this
   project, you first add default Surface code / LP code.  In the future, user can
   define their own code and ask compiler to automatically compile."*

   ⚠ THE CODE WAS A COMMAND-LINE FLAG, WHICH IS THE WRONG PLACE FOR IT.  A program is
     compiled AGAINST a code - every round count, every check weight, every logical
     support and every ancilla footprint is a function of it - so which code a source
     targets is a property of the SOURCE, not of the invocation.  Two runs of the same
     file with different flags produced two different programs and neither artifact
     recorded which.

   ★ THE REGISTRY IS THE EXTENSION POINT.  A name resolves to a builder; the defaults
     are the surface code and the LP code the owner named, plus Steane.  A
     user-defined code becomes one more entry - and, when the `.qppm` learns to carry
     a full `codes:` block the way the `.qec` already does, one more source of
     builders with no change to anything downstream. *)

type builder = { bname : string; bmake : int -> block; bparam : bool }

let registry : builder list =
  [ { bname = "surface"; bmake = (fun d -> rotated_surface d); bparam = true }
  ; { bname = "steane"; bmake = (fun _ -> steane); bparam = false }
  ; { bname = "lp2"; bmake = (fun _ -> two_logical); bparam = false }
    (* ★ THE PAPER'S OWN TWO CODES, not a toy standing in for them.  `lp2` above is
       the k>1 FIXTURE (six qubits); these are the [[4350,1224,≤20]] memory block and
       the [[1122,148,≤20]] processing block Cain–Xu 2026 actually specifies. *)
  ; { bname = "lp20"; bmake = (fun _ -> Lazy.force lp20); bparam = false }
  ; { bname = "lpproc"; bmake = (fun _ -> Lazy.force lpproc); bparam = false } ]

let registry_names () : string = String.concat " | " (List.map (fun b -> b.bname) registry)

(** Resolve a declared code name.  ⚠ NEVER a silent default: an unknown name is an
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
