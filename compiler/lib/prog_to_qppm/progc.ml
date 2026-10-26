(* ────────────────────────────────────────────────────────────────────────────
   progc.ml — **THE FILE ASSEMBLY AND THE DRIVER.**

   Mirrors  scripts/emitters/EmitQppmExamples.lean       (what the artifact contains)
            FormalRV/QParamSpecPPM/Surface/SourceSpecs.lean  (srcOf / dstOf / the slicers)
            FormalRV/QParamSpec/Core/SourceLoad.lean (`use` expansion)

   ★ THE `resource` LINE IS DERIVED, NEVER TRANSCRIBED.  Every key is COUNTED off
   the parametric program with calls resolved through the gadget memo, so the
   file states what it actually costs rather than what someone believed.

   ⚠ THE SEMANTIC CLAUSES ARE INHERITED VERBATIM, and that is correctness, not
   laziness: the compiler compiles the SAME circuit, so the states a gadget
   assumes and ensures are unchanged by lowering it.  Re-deriving them here
   would be a second statement of the same thing.
   ──────────────────────────────────────────────────────────────────────────── *)

open Gexpr
open Prog
open Ppmc

(* ── §1.  `use` EXPANSION — `SourceLoad.expandUses`. ─────────────────────── *)

let read_file (p : string) : string =
  (* a program stage may be a source folder: its listed members joined (Program_source) *)
  if Program_source.is_stage p && Program_source.is_folder p then Program_source.join p else
  let ic = open_in_bin p in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

let write_file (p : string) (s : string) : unit =
  (* a program stage that is a source folder is rewritten as a folder (Artifact_io swaps it in whole) *)
  if Artifact_io.folder_target p then Artifact_io.write_file p s else
  let oc = open_out_bin p in
  output_string oc s;
  close_out oc

let dir_of (p : string) : string =
  let n = String.length p in
  let rec go i = if i < 0 then 0 else if p.[i] = '/' || p.[i] = '\\' then i + 1 else go (i - 1) in
  String.sub p 0 (go (n - 1))

let is_body_head (l : string) : bool =
  let t = (* trimLeft *)
    let n = String.length l in
    let i = ref 0 in
    while !i < n && l.[!i] = ' ' do incr i done;
    String.sub l !i (n - !i)
  in
  starts_with "gadget " t || starts_with "program" t || starts_with "spec " t

let split_file (ls : string list) : string list * string list =
  let rec go acc = function
    | [] -> (List.rev acc, [])
    | l :: rest -> if is_body_head l then (List.rev acc, l :: rest) else go (l :: acc) rest
  in
  go [] ls

(** ⚠ PATHS RESOLVE RELATIVE TO THE USING FILE'S DIRECTORY FIRST, then the repo
    root.  ⚠ A cycle or a runaway chain is REFUSED, never silently truncated. *)
let rec expand_uses (fuel : int) (seen : string list) (p : string) : string =
  if fuel = 0 then err "`use` chain too deep at `%s` — cycle, or more than 8 files deep" p;
  if List.mem p seen then err "`use` cycle: `%s` is already in scope" p;
  let src = read_file p in
  let dir = dir_of p in
  let lines = split_on "\n" src in
  let is_use l = starts_with "use " (trim l) in
  let targets = List.map (fun l -> trim (drp 4 (trim l))) (List.filter is_use lines) in
  let acc =
    String.concat ""
      (List.map
         (fun t ->
           let sib = dir ^ t in
           let tgt =
             if Sys.file_exists sib then sib
             else if Sys.file_exists t then t
             else err "`use %s` in `%s`: no such file — tried `%s` and `%s`" t p sib t
           in
           expand_uses (fuel - 1) (p :: seen) tgt ^ "\n")
         targets)
  in
  let mine = List.filter (fun l -> not (is_use l)) lines in
  let used_hdr, used_body = split_file (split_on "\n" acc) in
  let my_hdr, my_body = split_file mine in
  String.concat "\n" (used_hdr @ my_hdr @ used_body @ my_body)

let load_prog (p : string) : string = expand_uses 8 [] p

(* ── §2.  THE LOCATION TABLE — `SourceSpecs.srcOf` / `dstOf`.

   ⚠⚠ THEY ARE DUALS AND MUST STAY DUALS.  Restoring only `dstOf` (as happened
   once) leaves the emitter able to WRITE to the right place and unable to READ.
   ─────────────────────────────────────────────────────────────────────────── *)

(** {b THE EXAMPLES SUBJECT FOLDER} — the ONE place that knows which
    [FormalRV/Examples/<Subject>/] folder a unit belongs to.

    [!!!] THE TABLE BELOW WAS STALE FOR THE WHOLE CORPUS.  It fell back to
      [FormalRV/QParamSpec/Corpus/<Subject>/<nm>.prog] and
      [FormalRV/PPM/Examples/<nm>.qppm]; NEITHER directory exists any more --
      [FormalRV/Examples/README.md] moved every example into its own folder.
      Measured 2026-09-02: [progc --check] reported "3 byte-identical, 3 differ,
      16 refused", and 15 of the 16 refusals were this table, not the compiler.
      A stale entry does NOT fail loudly: it reads as a missing source, which the
      emitter reports and SKIPS, so the artifact silently keeps its old contents.

    [!!] [src_of], [dst_of], [qec_of] and [sysprog_of] are now all DERIVED from
      this one function, so the four layers cannot drift apart the way [srcOf]
      and [dstOf] did.  Adding an example means adding ONE line here. *)
let subject_of (nm : string) : string =
  if ends_with "Legacy" nm then drp_r 6 nm
  else
    match nm with
    | "primer" -> "Primer"
    | "DJ" -> "DJ"
    | "Grover" -> "Grover"
    | "MeasAdder" -> "MeasAdder"
    | "Lookup" -> "Lookup"
    | "Shor" -> "Shor"
    | "cuccaro" -> "Cuccaro"
    | "gidney" -> "Gidney"
    | "modmult" -> "ModMult"
    | "Pauli" -> "Pauli"
    | "PauliSeq" -> "PauliSeq"
    | "PauliLoop" -> "PauliLoop"
    | "PauliCond" -> "PauliCond"
    | "PauliCall" -> "PauliCall"
    (* the three PAPERS are a separate lane -- see [is_paper] / [unit_dir] *)
    | "GE2021" -> "GidneyEkera2021"
    | "Gidney2025" -> "Gidney2025"
    | "CainXu2026" -> "CainXu2026"
    | _ -> err "no `Examples/` folder is known for `%s` -- add it to `subject_of`" nm

(** The three PAPER units live under [FormalRV/Audit/<Paper>/] beside the proofs
    that audit them, NOT under [Examples/].  [Examples/README.md]: "FormalRV/Audit/
    is a separate lane and is not part of this tree." *)
let is_paper (nm : string) : bool =
  nm = "GE2021" || nm = "Gidney2025" || nm = "CainXu2026"

(** A unit is a name of the tables in this section, or any `.prog` source given by its path.
    A path has no row: it compiles with the option set of the command line alone
    ([uses_tof] and [uses_ccz] have no entry for it), and its artifacts are named beside it. *)
let is_path (nm : string) : bool = ends_with ".prog" nm

(** [!!] FOUR UNITS' SOURCES LIVE BESIDE THEIR LEAN PROOFS, NOT IN [Examples/].
    [cuccaro], [gidney] and [modmult] are bound by [prog_env ... from "..."] in
    [FormalRV/Arithmetic/Corpus/CorpusArith*.lean], and [Shor] by the whole
    [FormalRV/Audit/Textbook/] lane -- the path string is part of those proofs, so
    the source cannot move without moving them.  Only the DERIVED artifacts land
    in [Examples/<Subject>/]. *)
let src_of (nm : string) : string =
  if is_path nm then nm else
  match nm with
  | "cuccaro" -> "FormalRV/Arithmetic/Cuccaro/cuccaro.prog"
  | "gidney" -> "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"
  | "modmult" -> "FormalRV/Arithmetic/ModMult/modmult.prog"
  | "Shor" -> "FormalRV/Examples/Shor/Shor.prog"
  | "GE2021" -> "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  | "Gidney2025" -> "FormalRV/Audit/Gidney2025/Gidney2025.prog"
  | "CainXu2026" -> "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  | _ ->
      (* [!] AN EXERCISE IS NAMED FOR ITS OLDER SOURCE: `DJLegacy` compiles
         `Examples/DJ/DJLegacy.prog` and writes `Examples/DJ/DJLegacy.qppm`, beside the
         `DJ` pipeline of the same subject. *)
      "FormalRV/Examples/" ^ subject_of nm ^ "/" ^ nm ^ ".prog"

(** The directory every DERIVED artifact of [nm] is written to. *)
let unit_dir (nm : string) : string =
  if is_paper nm then "FormalRV/Audit/" ^ subject_of nm
  else "FormalRV/Examples/" ^ subject_of nm

(** The stage [ext] (".qppm", ".qec", ".sysprog") of unit [nm]: in the unit's directory, or
    beside a source given by its path. *)
let stage_of (ext : string) (nm : string) : string =
  if is_path nm then drp_r 5 nm ^ ext else unit_dir nm ^ "/" ^ nm ^ ext

let dst_of : string -> string = stage_of ".qppm"

(** [!!] THE TWO LOWER LAYERS HAD NO TABLE AT ALL.  [.qec] and [.sysprog] were
    only ever written through an explicit [-o] on the command line, which is why
    ten [Examples/] folders have a [.qppm] and no [.qec]: nothing named where the
    file was supposed to go, so nobody ran the compiler for them. *)
let qec_of : string -> string = stage_of ".qec"
let sysprog_of : string -> string = stage_of ".sysprog"

(** ★★ ONE LIST — `SourceSpecs.corpusUnits`, and every producer reads it. *)
let corpus_units =
  [ "primer"; "DJ"; "Grover"; "MeasAdder"; "Lookup"; "Shor"; "GE2021"
  ; "Gidney2025"; "CainXu2026"; "cuccaro"; "gidney"; "modmult"; "DJLegacy"; "GroverLegacy"
  ; "LookupLegacy"; "MeasAdderLegacy"; "ShorLegacy"; "Pauli"; "PauliSeq"; "PauliLoop"
  ; "PauliCond"; "PauliCall" ]

(* ── §3.  §9.6 SURFACE → PHYSICAL: `resolveRecArgs`. ─────────────────────── *)

(* The record-base formal of a gadget is P1's sort `rec`.  It replaced a bounded
   fixpoint that GUESSED the formal and fell back, silently, to "no record base"
   when a gadget's record indices disagreed; on the 22 corpus units the two tables
   were equal (2026-10-02). *)

let base_var_of = Prog_check.base_var_of
let rec_writes = Prog_check.rec_writes
let rec_reads = Prog_check.rec_reads
let call_arg_sites = Prog_check.call_arg_sites

(** P2a's table is P1's sort `rec` (`Prog_check.rec_sorts`). *)
let rec_base_table (gs : gadget_decl list) : string -> int option =
  let tbl = fst (Prog_check.rec_sorts gs) in
  fun nm -> List.assoc_opt (callee_of nm) tbl

(** ★ `Lit 0` IS SPECIAL-CASED so a surface base of `0` yields the program's
    width EXACTLY, not `w + 0` — which is what keeps the elaborated circuit
    character-identical to the legacy spelling. *)
let rebase_rec_args (rb : string -> int option) (base : gexpr) (c : circ) : circ =
  circ_map_call
    (fun nm args ->
      match rb nm with
      | None -> args
      | Some p ->
          List.mapi
            (fun i a -> if i = p then (match a with Lit 0 -> base | _ -> Add (base, a)) else a)
            args)
    c

(* ── §4.  `#rec` — the record base, resolved per unit. ───────────────────── *)

let drop_rec_base_e (e : gexpr) : gexpr =
  match e with Add (Var v, x) when v = rec_base_var -> x | _ -> e

let rec drop_rec_base (c : circ) : circ =
  match c with
  | CMeasure (q, s) -> CMeasure (q, drop_rec_base_e s)
  | CCif (s, b) -> CCif (drop_rec_base_e s, drop_rec_base b)
  | CCifPar (v, n, s, p, b) -> CCifPar (v, n, drop_rec_base_e s, p, drop_rec_base b)
  | CCtrl (q, b) -> CCtrl (q, drop_rec_base b)
  | CEmbed (o, b) -> CEmbed (o, drop_rec_base b)
  | CIte (p, a, b) -> CIte (p, drop_rec_base a, drop_rec_base b)
  | CSeq (a, b) -> CSeq (drop_rec_base a, drop_rec_base b)
  | CForRange (v, lo, hi, b) -> CForRange (v, lo, hi, drop_rec_base b)
  | CForRangeH (v, lo, hi, b) -> CForRangeH (v, lo, hi, drop_rec_base b)
  | CForRangeDown (v, hi, b) -> CForRangeDown (v, hi, drop_rec_base b)
  | c -> c

let rec subst_circ (s : (string * gexpr) list) (c : circ) : circ =
  let e = subst_e s in
  match c with
  | CSkip -> CSkip
  | CX_ q -> CX_ (e q)
  | CCXg (a, b) -> CCXg (e a, e b)
  | CCCX (a, b, c') -> CCCX (e a, e b, e c')
  | CH q -> CH (e q)
  | CRz (q, k) -> CRz (e q, e k)
  | CCtrl (q, b) -> CCtrl (e q, subst_circ s b)
  | CSeq (a, b) -> CSeq (subst_circ s a, subst_circ s b)
  | CMeasure (q, c') -> CMeasure (e q, e c')
  | CCif (c', b) -> CCif (e c', subst_circ s b)
  | CCifPar (v, n, c', p, b) ->
      let s' = List.filter (fun (name, _) -> name <> v) s in
      let e' = subst_e s' in
      let p' = match p with
        | PIsZero x -> PIsZero (e' x)
        | PNonzero x -> PNonzero (e' x)
        | PTestBit (x, y) -> PTestBit (e' x, e' y) in
      CCifPar (v, e n, e' c', p', subst_circ s' b)
  | CEmbed (o, b) -> CEmbed (e o, subst_circ s b)
  | CForRange (v, lo, hi, b) ->
      CForRange (v, e lo, e hi, subst_circ (List.filter (fun (n, _) -> n <> v) s) b)
  | CForRangeH (v, lo, hi, b) ->
      CForRangeH (v, e lo, e hi, subst_circ (List.filter (fun (n, _) -> n <> v) s) b)
  | CForRangeDown (v, hi, b) ->
      CForRangeDown (v, e hi, subst_circ (List.filter (fun (n, _) -> n <> v) s) b)
  | CIte (p, a, b) ->
      let p' =
        match p with
        | PIsZero x -> PIsZero (e x)
        | PNonzero x -> PNonzero (e x)
        | PTestBit (x, y) -> PTestBit (e x, e y)
      in
      CIte (p', subst_circ s a, subst_circ s b)
  | CCall (nm, args, m) ->
      let sm = List.filter (fun (n, _) -> n <> idx_var) s in
      let m' = match m with
        | MGen x -> MGen (subst_e sm x)
        | MTable xs -> MTable (List.map (subst_e sm) xs)
      in
      CCall (nm, List.map e args, m')

(* Source reversal, matching Circ.reverse. It is used only after reverse_closure_ok.
   Measurement/feedforward PPM instructions are never reversed. *)
let rec reverse_circ = function
  | CSeq (a, b) -> CSeq (reverse_circ b, reverse_circ a)
  | CCall (nm, args, m) ->
      CCall ((if is_reversed nm then callee_of nm else rev_prefix ^ nm), args, m)
  | CCif (c, b) -> CCif (c, reverse_circ b)
  | CCifPar (v, n, c, p, b) -> CCifPar (v, n, c, p, reverse_circ b)
  | CCtrl (q, b) -> CCtrl (q, reverse_circ b)
  | CEmbed (o, b) -> CEmbed (o, reverse_circ b)
  | CIte (p, a, b) -> CIte (p, reverse_circ a, reverse_circ b)
  | CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) ->
      let backwards = Sub (Sub (Add (lo, hi), Lit 1), Var v) in
      CForRange (v, lo, hi, subst_circ [v, backwards] (reverse_circ b))
  | CForRangeDown (v, hi, b) -> CForRange (v, Lit 0, hi, reverse_circ b)
  | c -> c

let rec reverse_body_ok = function
  | CRz _ | CMeasure _ -> false
  | CCif (_, b) | CCifPar (_, _, _, _, b) | CCtrl (_, b) | CEmbed (_, b) -> reverse_body_ok b
  | CSeq (a, b) | CIte (_, a, b) -> reverse_body_ok a && reverse_body_ok b
  | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b) ->
      reverse_body_ok b
  | _ -> true

let rec reverse_closure_ok gs fuel nm =
  if fuel <= 0 then false else
  match List.find_opt (fun (g : gadget_decl) -> g.dname = nm) gs with
  | None -> false
  | Some g -> reverse_body_ok g.dbody &&
      List.for_all (fun (called, _) -> reverse_closure_ok gs (fuel - 1) (callee_of called))
        (call_arg_sites g.dbody)

let erase_dups (l : 'a list) : 'a list =
  List.rev (List.fold_left (fun acc x -> if List.mem x acc then acc else x :: acc) [] l)

let materialize_reverses (f : prog_file) : prog_file =
  let gs = f.fgadgets in
  if List.exists (fun (g : gadget_decl) -> is_reversed g.dname) gs then
    err "source gadget names must not use the reserved reverse marker";
  let roots = List.map (fun p -> p.pbody) f.fprograms @ List.map (fun g -> g.dbody) gs in
  let selected names =
    List.filter_map (fun (g : gadget_decl) ->
      if List.mem (rev_prefix ^ g.dname) names then
        Some {g with dname = rev_prefix ^ g.dname; dbody = reverse_circ g.dbody}
      else None) gs
  in
  let rec close fuel names =
    let bodies = roots @ List.map (fun g -> g.dbody) (selected names) in
    let pending = bodies |> List.concat_map call_arg_sites |> List.map fst
      |> List.filter (fun n -> is_reversed n && not (List.mem n names)) |> erase_dups in
    if pending = [] then selected names else begin
      if fuel <= 0 then err "reverse gadget closure did not stabilize";
      List.iter (fun nm ->
        let key = callee_of nm in
        if not (List.exists (fun (g : gadget_decl) -> g.dname = key) gs) then
          err "reversed call `%s` has no source gadget `%s`" nm key;
        if not (reverse_closure_ok gs (List.length gs + 1) key) then
          err "source gadget `%s` has no supported reversible call closure" key) pending;
      close (fuel - 1) (names @ pending)
    end
  in
  {f with fgadgets = gs @ close (List.length gs + 1) []}

(** ★★ EACH PROGRAM RESOLVES ITS OWN BASE; a GADGET's `c[k]` is `k` in its own
    0-based namespace, so the base is not `0` — it is ABSENT.  ⚠ Substituting
    `0` would leave `0 + e`, a DIFFERENT `GExpr` and so a different circuit. *)
let resolve_bases (f : prog_file) : prog_file =
  { f with
    fprograms =
      List.map
        (fun d ->
          { d with
            pbody = subst_circ [ (rec_base_var, d.pqubits) ] d.pbody
          ; precords = subst_e [ (rec_base_var, d.pqubits) ] d.precords })
        f.fprograms
  ; fgadgets =
      List.map
        (fun d -> { d with dbody = drop_rec_base d.dbody; dcwidth = drop_rec_base_e d.dcwidth })
        f.fgadgets }

(** ⚠ NOT IDEMPOTENT — exactly one application per pipeline, and this is it. *)
let resolve_rec_args (f : prog_file) : prog_file =
  let rb = rec_base_table f.fgadgets in
  { f with
    fprograms =
      List.map (fun d -> { d with pbody = rebase_rec_args rb d.pqubits d.pbody }) f.fprograms }

(* ── §5.  THE MEMO, TO A FIXPOINT — `buildMemo`. ─────────────────────────── *)

type ppm_gadget = { qname : string; qparams : string list; qbody : Qppm_ast.ast }

let memo_pass (gs : ppm_gadget list) (seed : memo) : memo =
  List.fold_left
    (fun m g ->
      let m' = m @ List.filter (fun (k, _) -> not (List.mem_assoc k m)) seed in
      m @ [ (g.qname, (g.qparams, fold_counts (counts_with m' g.qbody))) ])
    [] gs

(** ⚠⚠ ONE PASS IN DECLARATION ORDER IS NOT ENOUGH, AND THE FAILURE IS SILENT.
    `Lookup` declares `unaryQROMCoh` before the `unaryQROMSegCoh` it calls, so
    a single forward pass scored that call `0` and the file's magic count read
    `0` — a plausible number, not an error. *)
let build_memo (gs : ppm_gadget list) : memo =
  let n = min (List.length gs) 8 in
  let rec go k seed = if k <= 0 then seed else go (k - 1) (memo_pass gs seed) in
  go n []

let rec callees_of : Qppm_ast.ast -> string list = function
  (* ⚠ THROUGH `callee_of`, like every other by-name lookup.  A reversed call
     named a gadget the closure could not find, so `recursive_gadgets` and the
     `bound:` label were computed against an incomplete graph.  Byte-neutral on
     this corpus — `mcz` already reaches `andChain` through its FORWARD call — and
     wrong the moment a gadget is only ever reached backwards. *)
  | Call (nm, _, _) -> [ nm ]
  | App (a, b) -> callees_of a @ callees_of b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> callees_of b
  | Ite (_, x, y) -> callees_of x @ callees_of y
  | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) -> callees_of b
  | _ -> []

(** ⚠⚠ `memoGaps` CANNOT FIND THESE.  After the fixpoint a recursive gadget IS
    in the memo — put there by an earlier pass — so no call looks unresolved.
    What the memo holds for it is a BOUNDED UNROLLING.  Recursion has to be
    found in the CALL GRAPH. *)
let recursive_gadgets (gs : ppm_gadget list) : string list =
  let direct = List.map (fun g -> (g.qname, erase_dups (callees_of g.qbody))) gs in
  let step m =
    List.map
      (fun (n, cs) ->
        ( n
        , erase_dups
            (cs
            @ List.concat_map (fun c -> match List.assoc_opt c m with Some cs' -> cs' | None -> []) cs)
        ))
      m
  in
  let rec go k m = if k <= 0 then m else go (k - 1) (step m) in
  let closed = go (min (List.length gs) 8) direct in
  List.filter_map (fun (n, cs) -> if List.mem n cs then Some n else None) closed

(* ── §6.  ★ THE ARTIFACT. ────────────────────────────────────────────────── *)

(** ⚠⚠ PARENTHESISE A COMPOUND ERROR BUDGET: `·` binds tighter than `+`, so
    `7+(n-2-1)·7·epsT` reads as `7 + ((n-3)·7·epsT)` — NOT the budget. *)
let paren_e (e : gexpr) : string =
  let f = fold_e e in
  match f with Lit _ | Var _ -> pretty f | _ -> "(" ^ pretty f ^ ")"

let within_suffix = "  within ||.|| <= "
let probability_suffix = "  within probability <= "

(** ★ THE NORM A ROW STATES.  The verified pass chain (`Descent/Passes`) proves, for the artifact
    it compiles, `‖Tr_anc (ρ' − σ)‖₁ ≤ E`: the output `ρ'` is within `E` in trace norm, after
    tracing out the ancillas and records it allocates, of a state `σ` meeting the source's
    `ensures`; and every outcome probability moves by at most `E`
    (`Descent/Passes/TraceNormSpec.lean`, `TraceNorm.dClose_iff_traceNormLe`).  A row compiled
    through that chain says so: `within ||Tr_anc(.)||_1 <= E`, and its outcome bounds relaxed by
    `E` (`≥ q` to `≥ q - E`, `≤ q` to `≤ q + E`), with no `2^(2*dim)` readout factor.
    ⚠ The operator-norm reading of `within ||.||` is NOT what that chain proves: it compares whole
    states, fresh-resource junk included.  The paper units are compiled through the chain; the
    other units keep the spelling their existing proofs read. *)
let trace_norm_metric = ref false
let trace_norm_suffix = "  within ||Tr_anc(.)||_1 <= "

(** The logical-error term of the unit being printed, `pL * N_L + pT * N_T + pI * N_I`
    (`Noise_count.lterm`).  Set only for a paper program's row: twice it is added to the
    trace-norm bound, and it is subtracted from each outcome bound, as its own term after the
    synthesis error. *)
let logical_term : string option ref = ref None

(* Split on [sep] outside every bracket: `(`, `[` open and `)`, `]` close, so a half-open band
   `c[a, b)` balances too. *)
let split_top (sep : string) (s : string) : string list =
  let n = String.length s and k = String.length sep in
  let parts = ref [] and depth = ref 0 and start = ref 0 and i = ref 0 in
  while !i < n do
    let c = s.[!i] in
    if c = '(' || c = '[' then (incr depth; incr i)
    else if c = ')' || c = ']' then (decr depth; incr i)
    else if !depth = 0 && !i + k <= n && String.sub s !i k = sep then begin
      parts := String.sub s !start (!i - !start) :: !parts;
      i := !i + k;
      start := !i
    end else incr i
  done;
  List.rev (String.sub s !start (n - !start) :: !parts)

(* A bound needs no brackets when it is one number, fraction or name. *)
let simple_bound (q : string) : bool =
  q <> "" && String.for_all (fun c ->
    (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '/'
      || c = '.' || c = '_') q

(** An outcomes clause with every probability bound relaxed by [e]: `Pr[ P ] ≥ q` becomes
    `Pr[ P ] ≥ q - e` and `Pr[ P ] ≤ q` becomes `Pr[ P ] ≤ q + e`, conjunct by conjunct.  This is
    `widen` in `Descent/Passes/TraceNormSpec.lean`, spelled.  `=` and `≠` are refused: `=` would
    need two conjuncts, and a probability known up to `e` refutes no single value. *)
let widen_outcomes (e : string) (outcome : string) : string =
  let widen_one conj =
    let t = trim conj in
    if not (starts_with "Pr[" t) then err "cannot relax outcome `%s`: not a `Pr[…]` bound" t;
    let n = String.length t in
    let rec close depth i =
      if i >= n then err "unbalanced outcome `%s`" t
      else match t.[i] with
        | '(' | '[' -> close (depth + 1) (i + 1)
        | ')' | ']' -> if depth = 1 then i + 1 else close (depth - 1) (i + 1)
        | _ -> close depth (i + 1) in
    let stop = close 0 2 in
    let pr = String.sub t 0 stop and rest = trim (String.sub t stop (n - stop)) in
    let ops = [ ("≥", "-"); (">=", "-"); ("≤", "+"); ("<=", "+"); (">", "-"); ("<", "+") ] in
    let relax op sign q =
      let q = if simple_bound q then q else "(" ^ q ^ ")" in
      let e' = if trim e = "0" then "" else " " ^ sign ^ " " ^ e in
      let l = match !logical_term with Some l -> " " ^ sign ^ " (" ^ l ^ ")" | None -> "" in
      pr ^ "  " ^ op ^ "  " ^ q ^ e' ^ l in
    let after op = trim (String.sub rest (String.length op) (String.length rest - String.length op)) in
    match List.find_opt (fun (op, _) -> starts_with op rest) ops with
    | Some (op, sign) -> relax op sign (after op)
    | None ->
        if starts_with "≠" rest || starts_with "!=" rest then
          err "cannot relax `%s` by an error: a probability known up to an error refutes no single value" t
        else if starts_with "=" rest then
          (* `Pr[P] = q` is `Pr[P] ≥ q ∧ Pr[P] ≤ q`; each side is relaxed. *)
          let q = after "=" in relax "≥" "-" q ^ " ∧ " ^ relax "≤" "+" q
        else err "cannot read the comparison of outcome `%s`" t in
  String.concat " ∧ " (List.map widen_one (split_top "∧" outcome))

(** ⚠⚠ A BUDGET IS PRINTED IN THE SPEC SURFACE, NOT THE BODY SURFACE.  A body index reads `/` as
    FLOOR division (`GExpr`); the spec reader (`QParamParser`) reads `/` as EXACT division over ℂ
    and `//` as floor.  `nA·((m·wExp)/nA)` in a `within` bound therefore meant `m·wExp` — the
    budget of `GE2021` and `CainXu2026` undercounted the synthesis requests of every
    window not aligned to `nA`.  Everything else is `Prog.pretty_p`'s spelling. *)
let rec spec_pretty_p (paren : bool) (e : gexpr) : string =
  let wrap s = if paren then "(" ^ s ^ ")" else s in
  match e with
  | Div (a, b) -> wrap (spec_pretty_p true a ^ "//" ^ spec_pretty_p true b)
  | Mod (a, b) -> wrap (spec_pretty_p true a ^ "%" ^ spec_pretty_p true b)
  | Add (a, b) -> wrap (spec_pretty_p false a ^ "+" ^ spec_pretty_p (is_add_sub b) b)
  | Sub (a, b) -> wrap (spec_pretty_p false a ^ "-" ^ spec_pretty_p (is_add_sub b) b)
  | IfLt (x, y, a, b) ->
      "(if " ^ spec_pretty_p false x ^ " < " ^ spec_pretty_p false y ^ " then "
      ^ spec_pretty_p false a ^ " else " ^ spec_pretty_p false b ^ ")"
  | Mul (a, b) -> wrap (spec_pretty_p true a ^ "\xc2\xb7" ^ spec_pretty_p true b)
  | Pow (a, b) -> spec_pretty_p true a ^ "^(" ^ spec_pretty_p false b ^ ")"
  | Arr (n, i) -> n ^ "[" ^ spec_pretty_p false i ^ "]"
  | RecBand (lo, hi, st) ->
      "c[" ^ spec_pretty_p false lo ^ ", " ^ spec_pretty_p false hi
      ^ (match st with Lit 1 -> "" | _ -> " : " ^ spec_pretty_p false st)
      ^ ")"
  | Sum (v, bd, b) ->
      "(\xce\xa3 " ^ v ^ " < " ^ spec_pretty_p false bd ^ " . " ^ spec_pretty_p false b ^ ")"
  | Var _ | Lit _ -> pretty e
  | TableMax _ -> err "a `tablemax` budget has no spec-surface spelling"

let spec_pretty (e : gexpr) : string = spec_pretty_p false e

let spec_keyword t =
  List.exists (fun k -> starts_with k t)
    ["requires"; "assumes"; "ensures"; "outcomes"; "resource"; "∀"; "∃"]

(* Recognize the same optional inline binder form as Lean's peelBinders. The binder
   remains verbatim in the replacement; unsupported ambiguous heads are refused. *)
let clause_parts name line =
  let t = trim line in
  let drop n = trim (String.sub t n (String.length t - n)) in
  if starts_with name t then Some ("", drop (String.length name))
  else if starts_with "∀" t || starts_with "∃" t then
    match split_on name t with
    | [before; body] when ends_with "." (trim before) -> Some (trim before ^ " ", trim body)
    | _ -> None
  else None

let logical_spec_lines lines =
  let finish acc current = if trim current = "" then acc else acc @ [trim current] in
  let rec go acc current = function
    | [] -> finish acc current
    | line :: rest ->
        let t = trim (List.hd (split_on "#" line)) in
        if t = "" then go acc current rest
        else if spec_keyword t then go (finish acc current) t rest
        else go acc (current ^ " " ^ t) rest in
  go [] "" lines

(* Only collect the selected clause, including its continuations. *)
let clause_text name lines =
  let logical = logical_spec_lines lines in
  List.iter (fun line ->
    let t = trim line in
    if (starts_with "∀" t || starts_with "∃" t) &&
       List.length (split_on name t) > 1 && clause_parts name t = None then
      err "unsupported or ambiguous inline %s clause; place the binder on its own line" name) logical;
  let hits = List.filter_map (fun line -> Option.map snd (clause_parts name line)) logical in
  match hits with [] -> "" | [text] -> text
  | _ -> err "expected exactly one %s clause" name

let replace_logical_clause name body lines =
  let rec go inside = function
    | [] -> []
    | line :: rest ->
        let t = trim line in
        match clause_parts name t with
        | Some (binders, _) -> ("  " ^ binders ^ name ^ " " ^ body) :: go true rest
        | None -> if spec_keyword t then line :: go false rest
          else if inside then go true rest else line :: go false rest in
  go false lines

(* Narrow source basis-writer recognizer. Operators inside a ket's value or band are
   harmless; outer sums/scalars and +/- kets are refused. Normalization is still a
   proof obligation over the actual parsed assumption. *)
let one_band_tail s =
  let rec go square round i =
    if i = String.length s then false else
    match s.[i] with
    | ']' when square = 0 && round = 0 -> i = String.length s - 1
    | ')' when square = 0 && round = 0 -> i = String.length s - 1
    | '[' -> go (square+1) round (i+1)
    | ']' when square > 0 -> go (square-1) round (i+1)
    | '(' -> go square (round+1) (i+1)
    | ')' when round > 0 -> go square (round-1) (i+1)
    | ']' | ')' -> false
    | _ -> go square round (i+1) in
  go 0 0 0
let basis_assumption lines =
  let pre = clause_text "assumes" lines in
  if not (starts_with "{{" pre && ends_with "}}" pre) then false else
  let body = trim (String.sub pre 2 (String.length pre - 4)) in
  List.for_all (fun factor ->
    let f = trim factor in
    match split_on "⟩_q[" f with
    | [value; band] ->
        starts_with "|" value && String.length value > 1 &&
        not (List.mem (trim (String.sub value 1 (String.length value - 1))) ["+"; "−"; "-"]) &&
        List.length (split_on "|" value) = 2 &&
        one_band_tail band && List.length (split_on "⟩" band) = 1 &&
        List.length (split_on "|" band) = 1
    | _ -> false) (split_on "⊗" body)

(* Numeric SExpr syntax is owned by the Lean specification parser. Preserve authored
   expressions (including sums and spec functions) verbatim, with an early delimiter
   check; the strict same-file reader validates their full grammar before proving them. *)
let balanced_budget s =
  let rec go stack i =
    if i = String.length s then stack = [] else
    match s.[i], stack with
    | ('(' | '[' as ch), _ -> go (ch :: stack) (i+1)
    | ')', ('(' | '[') :: rest -> go rest (i+1)
    | ']', '[' :: rest -> go rest (i+1)
    | (')' | ']'), _ -> false
    | _, _ -> go stack (i+1) in
  trim s <> "" && go [] 0
(* The `.qppm` printer's hook, the twin of `Qec_print.render_normalizer`: every DERIVED
   expression — a resource column, an error budget, a declared width — is spelled through the
   shared normal form (docs/design/SYMBOLIC_ARITHMETIC_PLAN.md §3.7); `Canon_emit.enable`
   installs it unconditionally since 2026-09-24.  Never applied to authored spec text. *)
let render_normalizer : (gexpr -> gexpr) option ref = ref None
let norm_e (e : gexpr) : gexpr =
  match !render_normalizer with Some f -> f (fold_e e) | None -> fold_e e
let pretty_col (e : gexpr) : string = pretty (norm_e e)

(** The noise block's fault-free obligations (`Noise_count.fault_lines`) of a paper program's row,
    read off its printed outcome `Pr[ P ]  ≥  b - (L)`, `L` the logical-error term: one lower bound
    on one event, which a fault-free branch keeps; a row with no outcome states none. *)
let fault_obligations (outcome : string) : string list =
  let t = trim outcome in
  if t = "" || t = "none" then [] else begin
    if List.length (split_top "∧" t) <> 1 then
      err "a fault-free bound needs one outcome bound, not a conjunction: `%s`" t;
    let suffix = " - (" ^ Noise_count.lterm ^ ")" in
    if not (ends_with suffix t) then
      err "the program's outcome does not end in its logical-error term: `%s`" t;
    let body = String.sub t 0 (String.length t - String.length suffix) in
    match split_on "  ≥  " body with
    | [ pr; b ] when starts_with "Pr[" pr -> Noise_count.fault_lines pr (trim b)
    | _ -> err "a fault-free bound needs one lower bound `Pr[ P ]  ≥  b`: `%s`" t
  end

let annotate_outcomes ?readout_continuity quantum_budget lines =
  let logical = logical_spec_lines lines in
  let outcome = clause_text "outcomes" logical in
  let markers text = List.length (split_on "within probability" text) - 1 in
  let global_markers = List.fold_left (fun n l -> n + markers l) 0 logical in
  if global_markers <> markers outcome then
    err "probability approximation is allowed only on the complete outcomes clause";
  let bare, authored = match split_on "within probability <=" outcome with
    | [bare] when global_markers = 0 -> bare, None
    | [bare; allowance] when global_markers = 1 && trim bare <> "none" && trim bare <> "" ->
        if not (balanced_budget allowance) then err "unbalanced authored probability budget";
        trim bare, Some (trim allowance)
    | _ -> err "expected one `within probability <= E` suffix on nonempty outcomes" in
  if trim quantum_budget = "0" && !logical_term = None then lines
  else if bare = "" || bare = "none" then lines
  else if !trace_norm_metric then begin
    (* ★ Under the trace norm a probability moves by at most the same `E`, whatever the input's
       normalization: the bound itself is relaxed, with no readout factor. *)
    if authored <> None then
      err "an authored `within probability` allowance cannot be restated under the trace norm";
    replace_logical_clause "outcomes" (widen_outcomes quantum_budget bare) lines
  end else
    let increment =
      let factor = match readout_continuity with
        | Some text when balanced_budget text -> "(" ^ text ^ ")"
        | Some _ -> err "malformed explicit readout-continuity bound"
        | None ->
            if not (basis_assumption lines) then
              err "cannot infer input normalization; supply an explicit readout-continuity bound and prove it";
            "2^(2*dim)" in
      "(" ^ factor ^ " * (" ^ quantum_budget ^ "))" in
    let total = match authored with None -> increment
      | Some source -> "(" ^ increment ^ " + (1 * (" ^ source ^ ")))" in
    replace_logical_clause "outcomes" (bare ^ probability_suffix ^ total) lines

(* The error suffix belongs to the complete logical postcondition. In particular,
   a tensor continuation is part of ensures, not part of its numeric error expression.
   Keep the authored expression text; Lean's strict reader owns full SExpr validation. *)
let quantum_source lines =
  let post = clause_text "ensures" lines in
  let markers text = List.length (split_on "within ||.||" text) - 1 in
  let global_markers = List.fold_left (fun n l -> n + markers l) 0 (logical_spec_lines lines) in
  if global_markers <> markers post then
    err "quantum approximation is allowed only on the complete ensures clause";
  let complete_assertion before =
    let t = trim before in
    t = "unspecified" || (starts_with "{{" t && ends_with "}}" t) in
  match split_on "within ||.|| <=" post with
  | [bare] when global_markers = 0 -> (bare, None)
  | [bare; allowance] when global_markers = 1 ->
      if not (complete_assertion bare) then
        err "quantum approximation must follow the closing braces of the complete ensures assertion";
      if not (balanced_budget allowance) ||
         List.exists (fun token -> List.length (split_on token allowance) > 1)
           ["{{"; "}}"; "⊗"; "within"] then
        err "malformed inherited quantum budget; author one complete SExpr after ensures";
      (trim bare, Some (trim allowance))
  | _ -> err "expected one `within ||.|| <= E` suffix on the complete ensures clause"

let annotate_quantum ?continuity quantum_budget lines =
  let bare, source_error = quantum_source lines in
  let compiler = if trim quantum_budget = "0" then None else Some quantum_budget in
  let total = match compiler, source_error with
    | None, None -> None
    | Some e, None -> Some e
    | compiler, Some source ->
        let l = match continuity with
          | Some l when balanced_budget l -> l
          | _ -> err "an inherited source quantum error requires an explicit resource-continuity bound" in
        let inherited = "((" ^ l ^ ") * (" ^ source ^ "))" in
        Some (match compiler with None -> inherited
          | Some e -> "(" ^ e ^ " + " ^ inherited ^ ")") in
  let suffix = if !trace_norm_metric then trace_norm_suffix else within_suffix in
  let total = match total, !logical_term with
    | Some t, Some l when !trace_norm_metric -> Some (t ^ " + 2 * (" ^ l ^ ")")
    | None, Some l when !trace_norm_metric -> Some ("2 * (" ^ l ^ ")")
    | t, _ -> t in
  if !trace_norm_metric && source_error <> None then
    err "an authored `within ||.||` bound cannot be restated under the trace norm";
  match total with
  | None -> lines
  | Some total ->
      let count = List.length (List.filter (fun l -> Option.is_some (clause_parts "ensures" l)) (logical_spec_lines lines)) in
      if count > 1 then err "quantum emission requires exactly one ensures clause";
      if count = 0 then lines @ ["  ensures    unspecified" ^ suffix ^ total]
      else begin
        let t = trim bare in
        (* A record-conditioned readout reads `{{ … }} given c[…] = m`: the conditioning belongs to
           the assertion, and the bound follows it (`TraceNormSurface.cut` parses everything after
           the marker as the bound). *)
        let conditioned = starts_with "{{" t && List.length (split_on "}} given " t) = 2 in
        if not (t = "unspecified" || (starts_with "{{" t && ends_with "}}" t) || conditioned) then
          err "quantum emission requires a complete doubly-braced ensures assertion";
        replace_logical_clause "ensures" (bare ^ suffix ^ total) lines
      end

(** ★ AN EXACT POSTCONDITION CARRIES NO SUFFIX, and that is the COMMON case.

    A spec block holds specification clauses only. A `verify …` line is not specification
    syntax: the verifier's proof obligations are fixed on the Lean side
    (`CompilationChecks.all`), never declared by the artifact. *)
let spec_lines ?continuity ?readout_continuity (c : counts) (inherited : string list) : string list =
  if List.exists (fun l -> starts_with "verify" (trim l)) inherited then
    err "a `verify` line is not specification syntax";
  let e = norm_e c.synth_eps in
  let spec_paren = match e with Lit _ | Var _ -> spec_pretty e | _ -> "(" ^ spec_pretty e ^ ")" in
  (* Under the trace norm `E` is subtracted from an outcome bound, so it is spelled as an atom;
     a `Σ` already carries its brackets. *)
  let atom = match e with Lit _ | Var _ | Sum _ -> spec_pretty e | _ -> spec_paren in
  let inherited =
    annotate_outcomes ?readout_continuity (if !trace_norm_metric then atom else spec_pretty e)
      inherited in
  annotate_quantum ?continuity (if !trace_norm_metric then atom else spec_paren) inherited

(** The simplification pass: every expression of a body, through the installed normaliser. *)
let simplified (b : Qppm_ast.ast) : Qppm_ast.ast =
  match !render_normalizer with Some f -> Qppm_ast.map_exprs f b | None -> b

let render_gadget (g : ppm_gadget) : string list =
  (("gadget " ^ g.qname ^ "(" ^ String.concat ", " g.qparams ^ "):") :: render_body 2 (simplified g.qbody))
  @ [ "" ]

let assemble (f : prog_file) (src_lines : string list) (gs : ppm_gadget list)
    (prog : Qppm_ast.ast) (qubits : gexpr) (cwidth : gexpr) (prog_name : string) : string =
  let m = build_memo gs in
  let c = fold_counts (counts_with m prog) in
  let rec_ = recursive_gadgets gs in
  let is_lib = render_body 2 prog = [] in
  (* ★★★ **THE LABEL FOLLOWS THE COUNTING RULE, NOT THE CALL GRAPH.** [2026-09-04]

     ⚠⚠⚠ IT WAS `exact` FOR EVERY NON-RECURSIVE UNIT, and recursion is not the
       only thing that stops a count being exact.  `counts_with` returns a CEILING
       for `Ite` (both branches summed), for `Cond` (a guarded body charged
       unconditionally) and for a loop column closed at its dominating endpoint —
       and an UNDERCOUNT for a call whose callee is not in the memo.
       `PauliCond` declared `frame: n, bound: exact` for a body that runs one
       frame update per SET BIT of `cst`: zero at `n=4, cst=0`, against a contract
       claiming exactly four.  The transformation was right and its stated
       resource was false.
     ★ FOUR-WAY, IN ONE COMMIT.  Fixing only the `exact` half would leave the
       other direction knowingly wrong: a recursive unit whose count also took a
       ceiling arm is neither a lower bound nor an upper one, and says so. *)
  let bound =
    if is_lib then "library-no-entry-point"
    else
      match (rec_ <> [], c.Ppmc.ceil) with
      | false, false -> "exact"
      | false, true -> "upper"
      | true, false -> "lower-bound"
      | true, true -> "unknown"
  in
  let src_specs = spec_blocks src_lines in
  (* A nonzero inherited source error needs a reviewed continuity bound. Declare it
     explicitly, rather than silently assuming the resource channel is non-expansive. *)
  let prog_inh = match List.assoc_opt prog_name src_specs with
    | Some l -> l
    | None -> (match List.assoc_opt "program" src_specs with Some l -> l | None -> []) in
  let units = List.map (fun g -> (g.qname, fold_counts (counts_with m g.qbody),
      match List.assoc_opt g.qname src_specs with Some l -> l | None -> [])) gs
    @ ["program", c, prog_inh] in
  let source_text = String.concat "\n" src_lines in
  let rec fresh kind i used =
    let name = "ppm0_" ^ kind ^ "Continuity_" ^ string_of_int i in
    if List.mem name used || List.length (split_on name source_text) > 1 then fresh kind (i+1) used
    else name in
  let continuity = List.fold_left (fun acc (unit, _, lines) ->
    match snd (quantum_source lines) with
    | None -> acc
    | Some _ -> acc @ [unit, fresh "Resource" (List.length acc) (List.map snd acc)]) [] units in
  let readout_continuity = if !trace_norm_metric then [] else List.fold_left (fun acc (unit, count, lines) ->
    let outcome = clause_text "outcomes" lines in
    if pretty (norm_e count.synth_eps) = "0" || outcome = "" || outcome = "none"
      || basis_assumption lines then acc
    else acc @ [unit, fresh "Readout" (List.length continuity + List.length acc)
      (List.map snd (continuity @ acc))]) [] units in
  let all_params = f.fparams @ List.map snd (continuity @ readout_continuity) in
  let hdr_params =
    if all_params = [] then [] else [ "params  " ^ String.concat ", " all_params ]
  in
  let hdr_amps = if f.famps = [] then [] else [ "amps    " ^ String.concat ", " f.famps ] in
  let hdr_defs = if f.fdefines = [] then [] else f.fdefines @ [ "" ] in
  let prog_lines =
    if !trace_norm_metric && not is_lib then
      logical_term := Some Noise_count.lterm;
    Fun.protect ~finally:(fun () -> logical_term := None) (fun () ->
      spec_lines ?continuity:(List.assoc_opt "program" continuity)
        ?readout_continuity:(List.assoc_opt "program" readout_continuity) c prog_inh) in
  (* ★ THE GLOBAL NOISE SPECIFICATION of a paper program: the rates, the program's step counts,
     the fault-free obligations of its row and every gadget's count function. *)
  let hdr_noise =
    if !trace_norm_metric then
      let faults = if is_lib then []
        else fault_obligations (clause_text "outcomes" (logical_spec_lines prog_lines)) in
      Noise_count.noise_block ~faults (simplified prog)
        (List.map (fun g -> (g.qname, g.qparams, simplified g.qbody)) gs) @ [ "" ]
    else [] in
  (* [!] THE SOURCE'S `code` / `witness` DECLARATIONS LEAD THE ARTIFACT, verbatim
     and before `params`, which is where all 16 shipped artifacts carry them. *)
  let hdr =
    f.fpreamble
    @ (if hdr_params = [] && hdr_amps = [] then hdr_noise @ hdr_defs
       else hdr_params @ hdr_amps @ [ "" ] @ hdr_noise @ hdr_defs)
  in
  let gs_txt = List.concat_map render_gadget gs in
  let body = render_body 2 (simplified prog) in
  let prog_txt =
    if body = [] then []
    else ("program[q: " ^ pretty_col qubits ^ ", c: " ^ pretty_col cwidth ^ "]:") :: body
  in
  let res_line (x : counts) extra =
    "  resource   { meas: " ^ pretty_col x.meas ^ ", frame: " ^ pretty_col x.frame ^ ", magicT: "
    ^ pretty_col x.magic_t ^ ", synthEps: " ^ pretty_col x.synth_eps ^ extra ^ " }"
  in
  let gadget_specs =
    List.map
      (fun g ->
        let gc = fold_counts (counts_with m g.qbody) in
        let inh = match List.assoc_opt g.qname src_specs with Some l -> l | None -> [] in
        if !trace_norm_metric then logical_term := Some (Noise_count.gadget_lterm g.qname g.qparams);
        let lines =
          Fun.protect ~finally:(fun () -> logical_term := None) (fun () ->
            spec_lines ?continuity:(List.assoc_opt g.qname continuity)
              ?readout_continuity:(List.assoc_opt g.qname readout_continuity) gc inh) in
        (g.qname, lines @ [ res_line gc "" ]))
      gs
  in
  let specs = gadget_specs @ [ ("program", prog_lines @ [ res_line c (", bound: " ^ bound) ]) ] in
  let spec_txt =
    List.concat_map (fun (unit, lines) -> ("" :: ("spec " ^ unit ^ ":") :: lines)) specs
  in
  Artifact_io.without_comments (String.concat "\n" (hdr @ gs_txt @ prog_txt @ spec_txt) ^ "\n")

(* ── §7.  ★ THE COMPILER, END TO END. ────────────────────────────────────── *)

(** P2 — the source-to-source elaboration: record bases, record arguments, control
    elimination (`Shor.prog` wraps its modexp stage in `ctrl j:`, which has no PPM
    image; a file with no control comes back unchanged), then reversal. *)
let elaborate (f : prog_file) : prog_file =
  f |> resolve_bases |> resolve_rec_args |> Ctrl_elim.descend |> materialize_reverses

let compile_path (path : string) : string =
  if not (Filename.check_suffix path ".prog") then err "source must be a `.prog`: `%s`" path;
  if not (Sys.file_exists path) then err "no `.prog` at `%s`" path;
  let src = load_prog path in
  let src_lines = List.map (fun l -> replace "\r" "" l) (split_on "\n" src) in
  let f = parse_file src in
  (* [!!] THE PREAMBLE IS THE ROOT FILE'S, NOT THE `use`-EXPANDED TEXT'S.  `src`
     above is the EXPANDED source, in which a used library's header sits ABOVE
     this file's -- so reading the preamble from it would give `DJ` the `code`
     line of `primer` (which `DJ.qppm` must not carry) and give `modmult`
     both `cuccaro`'s and its own.  Re-read from the root file alone. *)
  let f =
    { f with
      fpreamble =
        header_preamble (List.map (fun l -> replace "
" "" l) (split_on "
" (read_file path))) }
  in
  (* P1.  A source with a well-formedness error is refused, with every error named. *)
  (match Prog_check.errors (Prog_check.check_file ~source:src f) with
   | [] -> ()
   | ds -> err "%s" (String.concat "; " (List.map Prog_check.diag_string ds)));
  let f = elaborate f in
  (* P1 again, on what P2 produced: the control twins and the rewritten program. *)
  (match Prog_check.errors (Prog_check.check_elaborated ~source:src f) with
   | [] -> ()
   | ds -> err "after elaboration: %s" (String.concat "; " (List.map Prog_check.diag_string ds)));
  let gs =
    List.map (fun (g : gadget_decl) -> { qname = g.dname; qparams = g.dparams; qbody = Passes.to_ppm g.dbody }) f.fgadgets
  in
  match f.fprograms with
  | [] -> assemble f src_lines gs Qppm_ast.Nop (Lit 0) (Lit 0) "program"
  | d :: _ -> assemble f src_lines gs (Passes.to_ppm d.pbody) d.pqubits d.precords d.pname

(** ★ THE OPTIONAL PASSES OF EACH UNIT.  A canonical artifact is compiled with exactly the
    options listed here, so its Lean pin states the same option set.  `S-CCZ`
    (`Pass_select.ccz_enabled`) is on for no unit yet. *)
let uses_ccz (_nm : string) : bool = false

(** The Toffoli form (`Pass_select.tof_form`) of each unit, every one taking the open window too
    (owner decisions 2026-10-20: each Toffoli through one CCZ-type state, as the papers count
    them, though a CX on its target after it merged the window's closing quarter):
    `TofPlainOpen` (S-CCX and S-CCX-OPEN, the whole Toffoli through one plain |CCZ>) for
    CainXu2026, whose pins are `compileKW false .plainOpen`; `TofAutoOpen` (S-ACCX and
    S-ACCX-OPEN, the 9-site |AutoCCZ>) for GE2021 and Gidney2025 (owner decision 2026-10-09:
    Gidney2025's corrections by AutoCCZ, the method its paper cites), whose pins are
    `compileKW false .autoOpen`; `TofOff` for every other unit. *)
let uses_tof (nm : string) : Pass_select.tof_form =
  if nm = "CainXu2026" then Pass_select.TofPlainOpen
  else if nm = "GE2021" || nm = "Gidney2025" then Pass_select.TofAutoOpen
  else Pass_select.TofOff

(** `progc --ccz`: compile every named unit with S-CCZ, whatever the table says. *)
let force_ccz = ref false

(** `progc --ccx`: compile every named unit with S-CCX (whole Toffoli via plain |CCZ>). *)
let force_ccx = ref false

(** `progc --accx`: compile every named unit with S-ACCX (whole Toffoli via |AutoCCZ>);
    it wins over `--ccx`. *)
let force_accx = ref false

let compile_unit (nm : string) : string =
  trace_norm_metric := true;
  Pass_select.ccz_enabled := !force_ccz || uses_ccz nm;
  Pass_select.tof_form :=
    if !force_accx then Pass_select.TofAuto
    else if !force_ccx then Pass_select.TofPlain
    else uses_tof nm;
  Fun.protect ~finally:(fun () ->
      trace_norm_metric := false; Pass_select.ccz_enabled := false;
      Pass_select.tof_form := Pass_select.TofOff)
    (fun () -> compile_path (src_of nm))
