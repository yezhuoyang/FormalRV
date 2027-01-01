(* A code block is well formed: commutation, ranks and logical operators, on packed bit vectors. *)

open Pauli_operator
open Code_block

(* A6c — the declared code is checked, not assumed. *)

type wf_report = { wf_ok : bool; wf_notes : string list }

(** Rank over GF(2) of the symplectic rows of [ops] — X half at bit `q`, Z half at bit `n + q`, a `Y` in both
    — using machine-word XOR rows. Dependent or repeated rows are permitted; repeated qubits within a row are
    rejected by `check_wf` before reaching this helper. For a CSS declaration this is `rank(Hx) + rank(Hz)`,
    and that is exactly the number `k = n - rank` needs. *)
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
    !value land 1
  in
  List.iter
    (fun o ->
      (* Canonical form i^phase X^x Z^z. Each Y contributes iXZ, so phase
       must travel through elimination; binary rank alone misses -I. *)
      let x = Array.make words 0 and z = Array.make words 0 in
      let phase = ref (if o.negative then 2 else 0) in
      let set row q = row.(q / word) <- row.(q / word) lor (1 lsl (q mod word)) in
      List.iter
        (fun (q, p) ->
          if q >= 0 && q < n then begin
            if p <> PZ then set x q;
            if p <> PX then set z q;
            if p = PY then phase := (!phase + 1) land 3
          end)
        o.sites;
      let q = ref (width - 1) and inserted = ref false in
      while !q >= 0 && not !inserted do
        let row, bit = if !q < n then (x, !q) else (z, !q - n) in
        if row.(bit / word) land (1 lsl (bit mod word)) <> 0 then begin
          match pivots.(!q) with
          | None ->
              pivots.(!q) <- Some (x, z, !phase);
              incr rank;
              inserted := true
          | Some (px, pz, pp) ->
              let crossings = ref 0 in
              for j = 0 to words - 1 do
                crossings := !crossings lxor parity (z.(j) land px.(j));
                x.(j) <- x.(j) lxor px.(j);
                z.(j) <- z.(j) lxor pz.(j)
              done;
              phase := (!phase + pp + (2 * !crossings)) land 3
        end;
        decr q
      done;
      if (not !inserted) && !phase <> 0 then consistent := false)
    ops;
  (!rank, !consistent)

let symplectic_rank (n : int) (ops : oper list) : int = fst (symplectic_analysis n ops)

(** Symplectic commutation of two rows: they commute iff the number of sites on which both act with different
    letters is even. This is the general test; "same type, therefore fine" is its CSS corollary, not its
    definition. *)
let commutes (a : oper) (b : oper) : bool =
  let clashes =
    List.fold_left
      (fun acc (q, p) -> match letter_at b q with Some p' when p' <> p -> acc + 1 | _ -> acc)
      0 a.sites
  in
  clashes mod 2 = 0

(** Every row is CSS-shaped: nonempty, one letter, and that letter X or Z. The consumers that need this — the
    CSS encoder, the transversal readout, the CNOT-only extraction schedule — ask it and refuse by name
    otherwise. *)
let is_css (b : block) : bool =
  List.for_all
    (fun o -> match uniform_kind o with Some PX | Some PZ -> true | _ -> false)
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

let has (m : Bytes.t) (q : int) : bool = Char.code (Bytes.unsafe_get m (q lsr 3)) land (1 lsl (q land 7)) <> 0

(** `commutes`, with the dense operand pre-expanded: O(|sparse|) per pair. *)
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
  (Z.of_bits (Bytes.to_string h.hx), Z.of_bits (Bytes.to_string h.hz))

let commutes_packed (ax, az) (bx, bz) =
  Z.popcount (Z.logand ax bz) land 1 lxor (Z.popcount (Z.logand az bx) land 1) = 0

(** A6c, general: every row well-formed, the checks pairwise commuting, `k` equal to `n - rank` of the
    symplectic check matrix, the declared logicals commuting with every check, and the logicals forming a
    symplectic basis — `X̄ᵢ` anticommuting with `Z̄ᵢ` and commuting with every other `Z̄ⱼ`. The last one is what
    makes `k` declared pairs into `k` independent qubits. No CSS clause. A mixed or signed row is a row; a
    code that is CSS is one whose rows happen to be uniform. The consumers that need CSS ask `is_css`.
    Reported, never repaired. A code that fails this is the user's to fix — the compiler does not adjust it.
*)
let check_wf (b : block) : wf_report =
  let notes = ref [] in
  let ok = ref true in
  let reject fmt =
    Printf.ksprintf
      (fun s ->
        ok := false;
        notes := s :: !notes)
      fmt
  in
  if b.n <= 0 || b.k <= 0 || b.k > b.n || b.d <= 0 then
    reject "invalid code parameters [[%d,%d,%d]]" b.n b.k b.d;
  List.iter
    (fun (label, ops) ->
      List.iter
        (fun o ->
          if o.sites = [] then reject "%s is the empty operator" label;
          let qs = support o in
          if List.length (List.sort_uniq compare qs) <> List.length qs then
            reject "%s repeats a physical qubit in %s" label (oper_pretty o);
          List.iter
            (fun q ->
              if q < 0 || q >= b.n then reject "%s names data qubit %d outside block length %d" label q b.n)
            qs)
        ops)
    [ ("check", b.stabs); ("logical X", b.log_x); ("logical Z", b.log_z) ];
  (* Check phases (P1): named by unique identifiers, tiling `[0, |stabs|)` in declared order,
     each with a period of at least one round when the period is a literal.  `[]` is the
     single implicit phase and needs no check. *)
  if b.phases <> [] then begin
    let ident s =
      s <> ""
      && (not (s.[0] >= '0' && s.[0] <= '9'))
      && String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) s
    in
    let names = List.map (fun ph -> ph.pname) b.phases in
    List.iter (fun nm -> if not (ident nm) then reject "check phase name `%s` is not an identifier" nm) names;
    if List.length (List.sort_uniq compare names) <> List.length names then
      reject "check phase names are not unique: %s" (String.concat ", " names);
    let checks = List.length b.stabs in
    let ends =
      List.fold_left
        (fun at ph ->
          if ph.lo <> at then
            reject "check phase `%s` starts at check %d, but the previous phase ends at %d" ph.pname ph.lo at;
          if ph.hi <= ph.lo then reject "check phase `%s` has the empty range [%d,%d)" ph.pname ph.lo ph.hi;
          (match ph.period with
          | Gexpr.Lit p when p < 1 ->
              reject "check phase `%s` has period %d; a period is at least 1 round" ph.pname p
          | _ -> ());
          ph.hi)
        0 b.phases
    in
    if ends <> checks then reject "check phases cover [0,%d), but the code declares %d checks" ends checks
  end;
  if not !ok then { wf_ok = false; wf_notes = List.rev !notes }
  else
    (* The same predicate, indexed.  `commutes` scans one row with `assoc` over
     the other, which is O(|a|·|b|) — right, and quadratic in the weight.  At the
     surface patch (weight 4) nothing notices; at Cain–Xu's `lp20` a logical
     averages 560 data qubits and there are 2448 of them against 3150 checks, so
     part (3) below is 4·10^10 list steps and A6c stops being a gate anyone runs.
     `commutes_dense` answers the identical question against the dense operand's
     X/Z halves in O(|sparse|). *)
    let width = b.n in
    let budget = ref 8 in
    let note fmt =
      Printf.ksprintf
        (fun s ->
          ok := false;
          if !budget > 0 then (
            decr budget;
            notes := s :: !notes))
        fmt
    in
    (* (1) every pair of checks commutes — the symplectic condition, of which
     `Hx . Hz^T = 0` is the CSS special case. *)
    let dense = List.map (fun s -> (s, halves width s)) b.stabs in
    let rec pairs = function
      | [] -> ()
      | (s1, _) :: rest ->
          List.iter
            (fun (s2, m2) ->
              if not (commutes_dense width s1 m2) then
                note "checks anticommute: %s and %s" (oper_pretty s1) (oper_pretty s2))
            rest;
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
     logical rather than detectable. *)
    List.iter
      (fun l ->
        let ml = halves width l in
        List.iter
          (fun s ->
            if not (commutes_dense width s ml) then
              note "logical %s anticommutes with check %s" (oper_pretty l) (oper_pretty s))
          b.stabs)
      (b.log_x @ b.log_z);
    (* (4) k logicals of each type are declared. *)
    if List.length b.log_x <> b.k || List.length b.log_z <> b.k then
      note "declares k=%d but %d logX and %d logZ representatives" b.k (List.length b.log_x)
        (List.length b.log_z);
    (* (5) **the logicals pair — a list of logicals is not a basis.**
     `X̄ᵢ` must anticommute with `Z̄ᵢ` and commute with `Z̄ⱼ` for `j <> i` — the
     symplectic form must be the identity.  A block with the all-zero
     matrix passes clauses (1)-(4), and its `codes:` block has no faithful
     reading as independent qubits.  Guarded on (4). *)
    if List.length b.log_x = b.k && List.length b.log_z = b.k then begin
      let same_axis label ops =
        let uniform =
          match ops with
          | [] -> true
          | first :: _ -> (
              match uniform_kind first with
              | None -> false
              | Some kind -> List.for_all (fun row -> uniform_kind row = Some kind) ops)
        in
        let rec pairs = function
          | [] -> ()
          | (a, _) :: rest ->
              List.iter
                (fun (b, dense) ->
                  if not (commutes_dense width a dense) then
                    note "logical %s representatives anticommute: %s and %s" label (oper_pretty a)
                      (oper_pretty b))
                rest;
              pairs rest
        in
        if not uniform then pairs (List.map (fun row -> (row, halves width row)) ops)
      in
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
                  "logical basis is not symplectic: %s and %s %s, and a basis needs them to %s (X-bar_%d \
                   against Z-bar_%d)"
                  (oper_pretty lx)
                  (oper_pretty (List.nth b.log_z j))
                  (if commute then "COMMUTE" else "ANTICOMMUTE")
                  (if want_commute then "commute" else "anticommute")
                  i j)
            zmaps)
        b.log_x
    end;
    { wf_ok = !ok; wf_notes = List.rev !notes }

(* Logical representatives belong to the declared base code. Canonical-product
   merged types are dependent descriptors in Qec_ast, not guessed [[n,k,d]]
   blocks or partial base-check lists. *)

(** The data qubits a logical operator of the given kind acts on, for logical index [j]. Read off the
    declaration — this is the user's code saying which physical qubits carry the logical operator, and it is
    what makes a logical measurement transversal rather than a syndrome round. *)
let logical_support (b : block) (k : pauli) (j : int) : int list =
  let reps = match k with PX -> b.log_x | PZ -> b.log_z | PY -> b.log_z in
  match List.nth_opt reps j with Some o -> support o | None -> []

(** The declared representative row — sign and per-site letters — of logical [j] on the X or Z side. A general
    code's representative need not be uniform, so a consumer that emits a circuit reads this, not
    `logical_support`. *)
let logical_row (b : block) (k : pauli) (j : int) : oper option =
  List.nth_opt (match k with PX -> b.log_x | PZ -> b.log_z | PY -> b.log_z) j

(** The basis a transversal measurement of this logical uses: 0 = Z, 1 = X. A `Y` logical has no single-basis
    transversal reading on a CSS code — it is `X·Z` up to phase — so it is refused by the caller rather than
    silently measured in Z, which would return the wrong bit with no error anywhere. *)
let logical_basis (k : pauli) : pauli option = match k with PZ -> Some PZ | PX -> Some PX | PY -> None
