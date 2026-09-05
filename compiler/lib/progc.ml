(* ────────────────────────────────────────────────────────────────────────────
   progc.ml — **THE FILE ASSEMBLY AND THE DRIVER.**

   Mirrors  scripts/EmitQppmExamples.lean       (what the artifact contains)
            FormalRV/QParamSpecPPM/SourceSpecs.lean  (srcOf / dstOf / the slicers)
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
  let ic = open_in_bin p in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

let write_file (p : string) (s : string) : unit =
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
  if starts_with "ex_" nm then drp 3 nm
  else
    match nm with
    | "01_primer" -> "Primer"
    | "10_DJ" -> "DJ"
    | "20_Grover" -> "Grover"
    | "30_MeasAdder" -> "MeasAdder"
    | "40_Lookup" -> "Lookup"
    | "50_Shor" -> "Shor"
    | "cuccaro" -> "Cuccaro"
    | "gidney" -> "Gidney"
    | "modmult" -> "ModMult"
    | "90_Pauli" -> "Pauli"
    | "91_PauliSeq" -> "PauliSeq"
    | "92_PauliLoop" -> "PauliLoop"
    | "93_PauliCond" -> "PauliCond"
    | "94_PauliCall" -> "PauliCall"
    (* the three PAPERS are a separate lane -- see [is_paper] / [unit_dir] *)
    | "60_GE2021" -> "GidneyEkera2021"
    | "70_Gidney2025" -> "Gidney2025"
    | "80_CainXu2026" -> "CainXu2026"
    | _ -> err "no `Examples/` folder is known for `%s` -- add it to `subject_of`" nm

(** The three PAPER units live under [FormalRV/Audit/<Paper>/] beside the proofs
    that audit them, NOT under [Examples/].  [Examples/README.md]: "FormalRV/Audit/
    is a separate lane and is not part of this tree." *)
let is_paper (nm : string) : bool =
  nm = "60_GE2021" || nm = "70_Gidney2025" || nm = "80_CainXu2026"

(** [!!] FOUR UNITS' SOURCES LIVE BESIDE THEIR LEAN PROOFS, NOT IN [Examples/].
    [cuccaro], [gidney] and [modmult] are bound by [prog_env ... from "..."] in
    [FormalRV/Arithmetic/Corpus/CorpusArith*.lean], and [50_Shor] by the whole
    [FormalRV/Audit/Vanilla/] lane -- the path string is part of those proofs, so
    the source cannot move without moving them.  Only the DERIVED artifacts land
    in [Examples/<Subject>/]. *)
let src_of (nm : string) : string =
  match nm with
  | "cuccaro" -> "FormalRV/Arithmetic/Cuccaro/cuccaro.prog"
  | "gidney" -> "FormalRV/Arithmetic/RippleCarryAdder/gidney.prog"
  | "modmult" -> "FormalRV/Arithmetic/ModMult/modmult.prog"
  | "50_Shor" -> "FormalRV/Audit/Vanilla/50_Shor.prog"
  | "60_GE2021" -> "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  | "70_Gidney2025" -> "FormalRV/Audit/Gidney2025/70_Gidney2025.prog"
  | "80_CainXu2026" -> "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  | _ ->
      (* [!] AN EXERCISE'S SOURCE DROPS THE `ex_`: `ex_DJ` compiles
         `Examples/DJ/DJ.prog` and writes `Examples/DJ/ex_DJ.qppm`, so the two
         programs of one subject sit side by side without colliding. *)
      let base = if starts_with "ex_" nm then drp 3 nm else nm in
      "FormalRV/Examples/" ^ subject_of nm ^ "/" ^ base ^ ".prog"

(** The directory every DERIVED artifact of [nm] is written to. *)
let unit_dir (nm : string) : string =
  if is_paper nm then "FormalRV/Audit/" ^ subject_of nm
  else "FormalRV/Examples/" ^ subject_of nm

let dst_of (nm : string) : string = unit_dir nm ^ "/" ^ nm ^ ".qppm"

(** [!!] THE TWO LOWER LAYERS HAD NO TABLE AT ALL.  [.qec] and [.sysprog] were
    only ever written through an explicit [-o] on the command line, which is why
    ten [Examples/] folders have a [.qppm] and no [.qec]: nothing named where the
    file was supposed to go, so nobody ran the compiler for them. *)
let qec_of (nm : string) : string = unit_dir nm ^ "/" ^ nm ^ ".qec"
let sysprog_of (nm : string) : string = unit_dir nm ^ "/" ^ nm ^ ".sysprog"

(** ★★ ONE LIST — `SourceSpecs.corpusUnits`, and every producer reads it. *)
let corpus_units =
  [ "01_primer"; "10_DJ"; "20_Grover"; "30_MeasAdder"; "40_Lookup"; "50_Shor"; "60_GE2021"
  ; "70_Gidney2025"; "80_CainXu2026"; "cuccaro"; "gidney"; "modmult"; "ex_DJ"; "ex_Grover"
  ; "ex_Lookup"; "ex_MeasAdder"; "ex_Shor"; "90_Pauli"; "91_PauliSeq"; "92_PauliLoop"
  ; "93_PauliCond"; "94_PauliCall" ]

(* ── §3.  §9.6 SURFACE → PHYSICAL: `resolveRecArgs`. ─────────────────────── *)

let rec base_var_of : gexpr -> string option = function
  | GVar v -> Some v
  | GAdd (a, _) | GSub (a, _) -> base_var_of a
  | _ -> None

let rec rec_writes : circ -> gexpr list = function
  | CMeasure (_, c) -> [ c ]
  | CSeq (a, b) | CIte (_, a, b) -> rec_writes a @ rec_writes b
  | CCif (_, b) | CCtrl (_, b) | CEmbed (_, b) -> rec_writes b
  | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b) -> rec_writes b
  | _ -> []

let rec rec_reads : circ -> gexpr list = function
  | CCif (c, b) -> c :: rec_reads b
  | CSeq (a, b) | CIte (_, a, b) -> rec_reads a @ rec_reads b
  | CCtrl (_, b) | CEmbed (_, b) -> rec_reads b
  | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b) -> rec_reads b
  | _ -> []

let rec call_arg_sites : circ -> (string * gexpr list) list = function
  | CCall (n, args, _) -> [ (n, args) ]
  | CCif (_, b) | CCtrl (_, b) | CEmbed (_, b) -> call_arg_sites b
  | CSeq (a, b) | CIte (_, a, b) -> call_arg_sites a @ call_arg_sites b
  | CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b) -> call_arg_sites b
  | _ -> []

let nth_opt l i = List.nth_opt l i

let rec_base_vars_of (rb : string -> int option) (d : gadget_decl) : string option list =
  let es =
    rec_writes d.dbody @ rec_reads d.dbody
    @ List.filter_map
        (fun (n, args) -> match rb n with Some p -> nth_opt args p | None -> None)
        (call_arg_sites d.dbody)
  in
  List.map
    (fun e -> match base_var_of e with Some v when List.mem v d.dparams -> Some v | _ -> None)
    es

let index_of (x : string) (l : string list) : int option =
  let rec go i = function [] -> None | y :: t -> if y = x then Some i else go (i + 1) t in
  go 0 l

let rec_base_round (gs : gadget_decl list) (tbl : (string * int) list) : (string * int) list =
  let look nm = List.assoc_opt nm tbl in
  List.filter_map
    (fun d ->
      match rec_base_vars_of look d with
      | [] -> None
      | v0 :: vs ->
          if List.for_all (fun x -> x = v0) vs then
            match v0 with
            | Some v -> ( match index_of v d.dparams with Some i -> Some (d.dname, i) | None -> None)
            | None -> None
          else None)
    gs

(** ⚠ A FIXPOINT, NOT A PASS: `unaryQROMSegCoh` calls ITSELF, and
    `gidneyAddMeasured` inherits its base from a gadget declared eight blocks
    LATER — neither declaration order nor a single pass is enough. *)
let rec_base_table (gs : gadget_decl list) : string -> int option =
  let rec go k t = if k <= 0 then t else go (k - 1) (rec_base_round gs t) in
  let tbl = go (List.length gs + 1) [] in
  fun nm -> List.assoc_opt nm tbl

(** ★ `GLit 0` IS SPECIAL-CASED so a surface base of `0` yields the program's
    width EXACTLY, not `w + 0` — which is what keeps the elaborated circuit
    character-identical to the legacy spelling. *)
let rebase_rec_args (rb : string -> int option) (base : gexpr) (c : circ) : circ =
  circ_map_call
    (fun nm args ->
      match rb nm with
      | None -> args
      | Some p ->
          List.mapi
            (fun i a -> if i = p then (match a with GLit 0 -> base | _ -> GAdd (base, a)) else a)
            args)
    c

(* ── §4.  `#rec` — the record base, resolved per unit. ───────────────────── *)

let drop_rec_base_e (e : gexpr) : gexpr =
  match e with GAdd (GVar v, x) when v = rec_base_var -> x | _ -> e

let rec drop_rec_base (c : circ) : circ =
  match c with
  | CMeasure (q, s) -> CMeasure (q, drop_rec_base_e s)
  | CCif (s, b) -> CCif (drop_rec_base_e s, drop_rec_base b)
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
  | CEmbed (o, b) -> CEmbed (e o, subst_circ s b)
  | CForRange (v, lo, hi, b) -> CForRange (v, e lo, e hi, subst_circ s b)
  | CForRangeH (v, lo, hi, b) -> CForRangeH (v, e lo, e hi, subst_circ s b)
  | CForRangeDown (v, hi, b) -> CForRangeDown (v, e hi, subst_circ s b)
  | CIte (p, a, b) ->
      let p' =
        match p with
        | PIsZero x -> PIsZero (e x)
        | PNonzero x -> PNonzero (e x)
        | PTestBit (x, y) -> PTestBit (e x, e y)
      in
      CIte (p', subst_circ s a, subst_circ s b)
  | CCall (nm, args, m) -> CCall (nm, List.map e args, m)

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

let erase_dups (l : 'a list) : 'a list =
  List.rev (List.fold_left (fun acc x -> if List.mem x acc then acc else x :: acc) [] l)

let memo_pass (gs : ppm_gadget list) (seed : memo) : memo =
  List.fold_left
    (fun m g ->
      let m' = m @ List.filter (fun (k, _) -> not (List.mem_assoc k m)) seed in
      m @ [ (g.qname, (g.qparams, fold_counts (counts_with m' g.qbody))) ])
    [] gs

(** ⚠⚠ ONE PASS IN DECLARATION ORDER IS NOT ENOUGH, AND THE FAILURE IS SILENT.
    `40_Lookup` declares `unaryQROMCoh` before the `unaryQROMSegCoh` it calls, so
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
  | Call (nm, _, _) -> [ Prog.callee_of nm ]
  | App (a, b) -> callees_of a @ callees_of b
  | Cond (_, b) | Embed (_, b) -> callees_of b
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
  match f with GLit _ | GVar _ -> pretty f | _ -> "(" ^ pretty f ^ ")"

let within_suffix = "  within ||.|| <= "

(** ★ AN EXACT POSTCONDITION CARRIES NO SUFFIX, and that is the COMMON case. *)
let spec_lines (c : counts) (inherited : string list) : string list =
  let e = fold_e c.synth_eps in
  if pretty e = "0" then inherited
  else
    let bnd = within_suffix ^ paren_e e in
    if List.exists (fun l -> starts_with "ensures" (trim l)) inherited then
      List.map (fun l -> if starts_with "ensures" (trim l) then l ^ bnd else l) inherited
    else inherited @ [ "  ensures    unspecified" ^ bnd ]

let render_gadget (g : ppm_gadget) : string list =
  (("gadget " ^ g.qname ^ "(" ^ String.concat ", " g.qparams ^ "):") :: render_body 2 g.qbody)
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
       `93_PauliCond` declared `frame: n, bound: exact` for a body that runs one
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
  let hdr_params =
    if f.fparams = [] then [] else [ "params  " ^ String.concat ", " f.fparams ]
  in
  let hdr_amps = if f.famps = [] then [] else [ "amps    " ^ String.concat ", " f.famps ] in
  let hdr_defs = if f.fdefines = [] then [] else f.fdefines @ [ "" ] in
  (* [!] THE SOURCE'S `code` / `witness` DECLARATIONS LEAD THE ARTIFACT, verbatim
     and before `params`, which is where all 16 shipped artifacts carry them. *)
  let hdr =
    f.fpreamble
    @ (if hdr_params = [] && hdr_amps = [] then hdr_defs
       else hdr_params @ hdr_amps @ [ "" ] @ hdr_defs)
  in
  let gs_txt = List.concat_map render_gadget gs in
  let body = render_body 2 prog in
  let prog_txt =
    if body = [] then []
    else ("program[q: " ^ pretty qubits ^ ", c: " ^ pretty cwidth ^ "]:") :: body
  in
  let res_line (x : counts) extra =
    "  resource   { meas: " ^ pretty x.meas ^ ", frame: " ^ pretty x.frame ^ ", magicT: "
    ^ pretty x.magic_t ^ ", synthEps: " ^ pretty (fold_e x.synth_eps) ^ extra ^ " }"
  in
  let gadget_specs =
    List.map
      (fun g ->
        let gc = fold_counts (counts_with m g.qbody) in
        let inh = match List.assoc_opt g.qname src_specs with Some l -> l | None -> [] in
        (g.qname, spec_lines gc inh @ [ res_line gc "" ]))
      gs
  in
  let prog_inh =
    match List.assoc_opt prog_name src_specs with
    | Some l -> l
    | None -> ( match List.assoc_opt "program" src_specs with Some l -> l | None -> [])
  in
  let specs = gadget_specs @ [ ("program", spec_lines c prog_inh @ [ res_line c (", bound: " ^ bound) ]) ] in
  let spec_txt =
    List.concat_map (fun (unit, lines) -> ("" :: ("spec " ^ unit ^ ":") :: lines)) specs
  in
  String.concat "\n" (hdr @ gs_txt @ prog_txt @ spec_txt) ^ "\n"

(* ── §7.  ★ THE COMPILER, END TO END. ────────────────────────────────────── *)

let compile_unit (nm : string) : string =
  let path = src_of nm in
  if not (Sys.file_exists path) then err "no `.prog` for `%s`: `%s` does not exist" nm path;
  let src = load_prog path in
  let src_lines = List.map (fun l -> replace "\r" "" l) (split_on "\n" src) in
  let f = parse_file src in
  (* [!!] THE PREAMBLE IS THE ROOT FILE'S, NOT THE `use`-EXPANDED TEXT'S.  `src`
     above is the EXPANDED source, in which a used library's header sits ABOVE
     this file's -- so reading the preamble from it would give `10_DJ` the `code`
     line of `01_primer` (which `10_DJ.qppm` must not carry) and give `modmult`
     both `cuccaro`'s and its own.  Re-read from the root file alone. *)
  let f =
    { f with
      fpreamble =
        header_preamble (List.map (fun l -> replace "
" "" l) (split_on "
" (read_file path))) }
  in
  let f = resolve_bases f in
  let f = resolve_rec_args f in
  (* ★ CONTROL ELIMINATION.  `50_Shor.prog:139` wraps its modexp stage in `ctrl j:`,
     which has no PPM image; `Ctrl_elim.descend` rewrites it and appends the `!ctl!`
     twins it cites.  A file with no control comes back UNCHANGED. *)
  let f = Ctrl_elim.descend f in
  let gs =
    List.map (fun (g : gadget_decl) -> { qname = g.dname; qparams = g.dparams; qbody = to_ppm g.dbody }) f.fgadgets
  in
  match f.fprograms with
  | [] -> assemble f src_lines gs Qppm_ast.Nop (GLit 0) (GLit 0) "program"
  | d :: _ -> assemble f src_lines gs (to_ppm d.pbody) d.pqubits d.precords d.pname
