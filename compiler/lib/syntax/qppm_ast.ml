(* The .qppm AST.  Mirrors FormalRV/QParamPPM/Ast.lean's `QParamPPMAST`.

   Seventeen constructors. Rule table R1 (rules1.ml) must have a row for every one of
   them or a named refusal — a catch-all is what lets a new constructor lower to
   `skip`, costing nothing, the day it is added. *)

open Gexpr

(* Leaves. *)

type pkind = X | Y | Z

let pkind_pretty = function X -> "X" | Y -> "Y" | Z -> "Z"

(** Which register a Pauli factor's index lives in. `anc` is a different register, not a convention on `q`. A
    T-injection's joint measurement names a data qubit and a resource qubit in one product, and only an `anc`
    site survives a call's `@ shift` unmoved. *)
type preg = Q | Anc

(* The standard names, in diagnostics too.  `q`/`anc` are abbreviations for the
   registers the compiled artifacts call `data` and `ancilla`; an error message that
   names a register the reader cannot find in any artifact is worse than terse. *)
let preg_pretty = function Q -> "data" | Anc -> "ancilla"

(** A classical site. `c` is the source program's record register; `m` is PPM's own outcome register. The two
    are not interchangeable. *)
type creg = C | M

let creg_pretty = function C -> "c" | M -> "m"

type csite = { cidx : gexpr; creg : creg }

(* Scratch `sel` (docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A): `Z q[e]^m[k]` is
   present exactly when record m[k] is 1; on one qubit, present factors combine by XOR of their letters. *)

(** One factor of a symbolic Pauli product: `Z q[0]`, `X anc[i]`. *)
type pfactor = { qubit : gexpr; kind : pkind; reg : preg; sel : csite option }

(** Three species; only two are magic. `YPlus` answers false to `isMagic` because |Y+> is a stabiliser state —
    a Clifford makes one from |0> and no factory is involved. Routing it to a factory would inflate the
    corpus's T count by roughly five. *)
type magic_species = TState | CczState | YPlus | AutoCczState

type gate = GateX of gexpr | GateCX of gexpr * gexpr | GateCCX of gexpr * gexpr * gexpr

(** `ppmrot`: a rotation by pi/2^pexp, with its magic count and the ancillas and records it uses. *)
type ppm_rotation = {
  pneg : bool;
  paxis : pfactor list;
  pexp : gexpr;
  pmagic : gexpr;
  anc_lo : gexpr;
  anc_hi : gexpr;
  c_lo : gexpr;
  c_hi : gexpr;
}

type rot_sym = { rneg : bool; rexp : gexpr; raxis : pfactor list }

(** A placement map on a call. Only the identity has a .qec image — see R1.7. *)
type map_expr = MapId | MapShift of gexpr

let map_is_id = function MapId -> true | MapShift _ -> false

let map_pretty = function
  | MapId -> "id"
  | MapShift e -> "shift(" ^ (try pp (of_gexpr e) with Refused _ -> "?") ^ ")"

(* The seventeen constructors. *)

type ast =
  (* structure *)
  | Nop
  | App of ast * ast
  | ForRange of string * gexpr * gexpr * ast
  | ForRangeH of string * gexpr * gexpr * ast
  | ForRangeDown of string * gexpr * ast
  | Ite of gpred * ast * ast
  | Cond of csite * ast
  | Embed of gexpr * ast
  | Call of string * gexpr list * map_expr
  (* measurement *)
  | MeasP of pfactor list * csite
  (* Record parity: write to the last site the XOR over binder < count of
     (record at the family site AND the mask).  The mask reads no record. *)
  | ParityC of string * gexpr * csite * gpred * csite
  | Meas of gexpr * gexpr
  (* resource *)
  | PrepMagic of magic_species * gexpr
  | PpmRot of ppm_rotation
  (* frame *)
  | FrameP of pfactor list
  | FrameC of pfactor list
  (* circuit leaves — refused by R1.16, see rules1.ml *)
  | Gate of gate
  | Rot of rot_sym
  (* A negated record guard — `when !m[k]:` (for the
     |AutoCCZ> delayed choice).  Appended at the end, as in the Lean AST. *)
  | CondNot of csite * ast

(** Right-nested sequencing. Mirrors `QParamPPMAST.seqAll`. *)
let rec seq_all = function [] -> Nop | [ p ] -> p | p :: ps -> App (p, seq_all ps)

(** The parts of a sequence in order, the empty ones left out: what [seq_all] puts together. *)
let items (p : ast) : ast list =
  (* right to left: the right part first, the left part pending *)
  let rec go acc pending = function
    | App (a, b) -> go acc (a :: pending) b
    | Nop -> next acc pending
    | p -> next (p :: acc) pending
  and next acc = function [] -> acc | q :: rest -> go acc rest q in
  go [] [] p

(** [p] with [f] applied to each body directly inside it: both halves of a sequence, the body of a loop, a
    guard or a placement, the two arms of a test. *)
let map_bodies (f : ast -> ast) (p : ast) : ast =
  match p with
  | App (a, b) -> App (f a, f b)
  | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, f b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, lo, hi, f b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, hi, f b)
  | Ite (c, a, b) -> Ite (c, f a, f b)
  | Cond (s, b) -> Cond (s, f b)
  | CondNot (s, b) -> CondNot (s, f b)
  | Embed (e, b) -> Embed (e, f b)
  | Nop | Call _ | MeasP _ | ParityC _ | Meas _ | PrepMagic _ | PpmRot _ | FrameP _ | FrameC _ | Gate _
  | Rot _ ->
      p

(** [f] over [p] and every body inside it, outermost first and in the order of the text; a call is not
    entered. *)
let rec fold_prog (f : 'a -> ast -> 'a) (acc : 'a) (p : ast) : 'a =
  let acc = f acc p in
  match p with
  | App (a, b) | Ite (_, a, b) -> fold_prog f (fold_prog f acc a) b
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      fold_prog f acc b
  | Nop | Call _ | MeasP _ | ParityC _ | Meas _ | PrepMagic _ | PpmRot _ | FrameP _ | FrameC _ | Gate _
  | Rot _ ->
      acc

(** What [f] reads of [p] and of every body inside it, in the order of the text. *)
let collect (f : ast -> 'a list) (p : ast) : 'a list =
  List.rev (fold_prog (fun acc p -> List.rev_append (f p) acc) [] p)

(** Whether [p] or a body inside it is as [test] asks. *)
let exists (test : ast -> bool) (p : ast) : bool = fold_prog (fun found p -> found || test p) false p

(** The statements of [p] without the sequences, loops, tests, guards and placements around them. *)
let statements : ast -> ast list =
  collect (function
    | Nop | App _ | Ite _ | ForRange _ | ForRangeH _ | ForRangeDown _ | Cond _ | CondNot _ | Embed _ -> []
    | p -> [ p ])

(** The calls of [p], each with its arguments. *)
let calls : ast -> (string * gexpr list) list =
  collect (function Call (name, args, _) -> [ (name, args) ] | _ -> [])

(** The names that [p] binds: of its loops and of its parity statements. *)
let binders : ast -> string list =
  collect (function
    | ForRange (v, _, _, _) | ForRangeH (v, _, _, _) | ForRangeDown (v, _, _) | ParityC (v, _, _, _, _) ->
        [ v ]
    | _ -> [])

(* The file. *)

type gadget = { gname : string; gparams : string list; gbody : ast }

type qppm_file = {
  params : string list;
  gadgets : gadget list;
  prog_qubits : gexpr option (* `program[nq, nc]:` header *);
  prog_bits : gexpr option;
  prog_body : ast option;
      (* The code this source is compiled against, declared by the source itself:
     `code surface d=3`.  `None` means the file does not say, and the driver's
     default applies - reported, never guessed silently. *)
  code_decl : (string * int) option;
      (* The user's own code declarations, when the source carries a `codes:` block
     in exactly the `.qec` grammar (`Code.oper_parse`): signed, mixed-letter rows
     included.  `code <Name> d=<d>` then resolves here before the registry
     (`Code.resolve`).  Empty for a source that names a registry code. *)
  codes_decl : Code.block list;
      (* The witness point the SSA/resource checks ground at, declared by the source
     itself: `witness m=4, bits=3, N=3, a=2, ainv=2, rec=19`.  Same principle as
     `code_decl` - the source knows its own legal parameter setting, the driver
     does not.  `None` means the driver's default list applies.
     A witness that violates the block's own `requires` grounds the check at a
     point the spec excludes; the driver's global default does exactly that for
     Shor (`2N <= 2^bits` reads `10 <= 8`). *)
  witness_decl : (string * int) list option;
}

let empty_file =
  {
    params = [];
    gadgets = [];
    prog_qubits = None;
    prog_bits = None;
    prog_body = None;
    code_decl = None;
    codes_decl = [];
    witness_decl = None;
  }

let find_gadget (f : qppm_file) (nm : string) : gadget option =
  List.find_opt (fun g -> String.equal g.gname nm) f.gadgets

(* Dependency-order lowering must never choose between two source definitions
   sharing a name. Source execution selects the first, independently of whether
   its callees have already been lowered. *)
let duplicate_gadget (gadgets : gadget list) : string option =
  let seen = Hashtbl.create (List.length gadgets) in
  List.find_map
    (fun g ->
      if Hashtbl.mem seen g.gname then Some g.gname
      else (
        Hashtbl.add seen g.gname ();
        None))
    gadgets

(* Census — used by the driver's report, and by the anti-vacuity
   guards.  A count is not a proof, but a count that moves when the compiler
   changes is how a silent drop becomes visible. *)

type census = {
  c_nop : int;
  c_app : int;
  c_for : int;
  c_forh : int;
  c_fordown : int;
  c_ite : int;
  c_cond : int;
  c_embed : int;
  c_call : int;
  c_measp : int;
  c_meas : int;
  c_prep : int;
  c_ppmrot : int;
  c_framep : int;
  c_framec : int;
  c_gate : int;
  c_rot : int;
}

let census_zero =
  {
    c_nop = 0;
    c_app = 0;
    c_for = 0;
    c_forh = 0;
    c_fordown = 0;
    c_ite = 0;
    c_cond = 0;
    c_embed = 0;
    c_call = 0;
    c_measp = 0;
    c_meas = 0;
    c_prep = 0;
    c_ppmrot = 0;
    c_framep = 0;
    c_framec = 0;
    c_gate = 0;
    c_rot = 0;
  }

let rec census (acc : census) (p : ast) : census =
  match p with
  | Nop -> { acc with c_nop = acc.c_nop + 1 }
  | App (a, b) -> census (census { acc with c_app = acc.c_app + 1 } a) b
  | ForRange (_, _, _, b) -> census { acc with c_for = acc.c_for + 1 } b
  | ForRangeH (_, _, _, b) -> census { acc with c_forh = acc.c_forh + 1 } b
  | ForRangeDown (_, _, b) -> census { acc with c_fordown = acc.c_fordown + 1 } b
  | Ite (_, x, y) -> census (census { acc with c_ite = acc.c_ite + 1 } x) y
  | Cond (_, b) -> census { acc with c_cond = acc.c_cond + 1 } b
  | CondNot (_, b) -> census { acc with c_cond = acc.c_cond + 1 } b
  | Embed (_, b) -> census { acc with c_embed = acc.c_embed + 1 } b
  | Call _ -> { acc with c_call = acc.c_call + 1 }
  | MeasP _ -> { acc with c_measp = acc.c_measp + 1 }
  | ParityC _ -> { acc with c_cond = acc.c_cond + 1 }
  | Meas _ -> { acc with c_meas = acc.c_meas + 1 }
  | PrepMagic _ -> { acc with c_prep = acc.c_prep + 1 }
  | PpmRot _ -> { acc with c_ppmrot = acc.c_ppmrot + 1 }
  | FrameP _ -> { acc with c_framep = acc.c_framep + 1 }
  | FrameC _ -> { acc with c_framec = acc.c_framec + 1 }
  | Gate _ -> { acc with c_gate = acc.c_gate + 1 }
  | Rot _ -> { acc with c_rot = acc.c_rot + 1 }

let census_file (f : qppm_file) : census =
  let a = List.fold_left (fun a g -> census a g.gbody) census_zero f.gadgets in
  match f.prog_body with None -> a | Some b -> census a b

(** Rewrite every expression of a body with [f] — the simplification pass the emitter runs before it prints
    anything (docs/design/SYMBOLIC_ARITHMETIC_PLAN.md). Loop binders, register names and predicates keep their
    structure; only the expressions inside them change, and [f] is value-preserving (`canon_eval`). *)
let rec map_exprs (f : gexpr -> gexpr) (p : ast) : ast =
  let cs (s : csite) = { s with cidx = f s.cidx } in
  let pf (x : pfactor) = { x with qubit = f x.qubit; sel = Option.map cs x.sel } in
  let mp = function MapId -> MapId | MapShift e -> MapShift (f e) in
  match p with
  | Nop -> Nop
  | App (a, b) -> App (map_exprs f a, map_exprs f b)
  | ForRange (v, lo, hi, b) -> ForRange (v, f lo, f hi, map_exprs f b)
  | ForRangeH (v, lo, hi, b) -> ForRangeH (v, f lo, f hi, map_exprs f b)
  | ForRangeDown (v, hi, b) -> ForRangeDown (v, f hi, map_exprs f b)
  | Ite (p, x, y) -> Ite (map_pred f p, map_exprs f x, map_exprs f y)
  | Cond (c, b) -> Cond (cs c, map_exprs f b)
  | CondNot (c, b) -> CondNot (cs c, map_exprs f b)
  | Embed (off, b) -> Embed (f off, map_exprs f b)
  | Call (nm, args, m) -> Call (nm, List.map f args, mp m)
  | MeasP (axis, dst) -> MeasP (List.map pf axis, cs dst)
  | ParityC (v, n, src, p, dst) -> ParityC (v, f n, cs src, map_pred f p, cs dst)
  | Meas (q, c) -> Meas (f q, f c)
  | PrepMagic (sp, d) -> PrepMagic (sp, f d)
  | PpmRot r ->
      PpmRot
        {
          r with
          paxis = List.map pf r.paxis;
          pexp = f r.pexp;
          pmagic = f r.pmagic;
          anc_lo = f r.anc_lo;
          anc_hi = f r.anc_hi;
          c_lo = f r.c_lo;
          c_hi = f r.c_hi;
        }
  | FrameP axis -> FrameP (List.map pf axis)
  | FrameC axis -> FrameC (List.map pf axis)
  | Gate (GateX a) -> Gate (GateX (f a))
  | Gate (GateCX (a, b)) -> Gate (GateCX (f a, f b))
  | Gate (GateCCX (a, b, c)) -> Gate (GateCCX (f a, f b, f c))
  | Rot r -> Rot { r with rexp = f r.rexp; raxis = List.map pf r.raxis }
