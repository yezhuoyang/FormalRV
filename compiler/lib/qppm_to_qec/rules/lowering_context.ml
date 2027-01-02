(* R1, the context of a lowering: wires and blocks, the ancillas and records in scope, and every cost decision by name. *)

open Gexpr
open Qec_ast

exception Refuse1 of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refuse1 s)) fmt

(* Why a call cannot be lowered, for the two passes that resolve calls. *)
let undeclared_gadget (name : string) : string =
  if Prog.is_reversed name then
    Printf.sprintf
      "`uncompute %s(..)`: no gadget is declared as the inverse of `%s`; only `.prog` derives one"
      (Prog.callee_of name) (Prog.callee_of name)
  else Printf.sprintf "call `%s`: no gadget of that name is declared" name

let cyclic_gadget (name : string) : string =
  Printf.sprintf
    "call `%s`: the gadget calls itself, directly or through others; a `.qec` program has no recursion, so \
     unroll the calls to a fixed depth"
    name

let refused_callee (name : string) (why : string) : string = Printf.sprintf "in the gadget `%s`: %s" name why

(* Bands — the flat-wire → family[block][logical] bridge. *)

(** A flat wire range belonging to one code family. At k=1, wire i is family[i][0]. At larger k, block and
    logical indices use quotient and remainder. *)
type band_map = {
  fam : string; (* the family name, e.g. "LogicData" *)
  base : idx; (* where this family's patches start *)
  per_block : int; (* logical qubits per block — k *)
}

(** A5a/A5d: resolve a flat index into (block, logical). Both literal and symbolic indices support k>1 codes
    through the QEC index language's division/modulo forms. *)
let band_resolve (b : band_map) (reg : string) (e : idx) : idx * idx =
  if b.per_block = 1 then (e, Lit 0)
  else
    match fold e with
    | Lit v -> (Lit (v / b.per_block), Lit (v mod b.per_block))
    (* A symbolic index in a k>1 family resolves: the split is (e / k, e mod k), and the
       index language has `Div` and `Mod`, so it is simply written out.
       `reg` stays in the signature because a family whose per-block layout is not
         a flat quotient needs it to refuse by name. *)
    | e' ->
        ignore reg;
        (fold (Div (e', Lit b.per_block)), fold (Mod (e', Lit b.per_block)))

(* `prepare_qec --wires-per-block N`: a data block holds N wires, on its labels 0 .. N - 1, and its
   labels from N up hold no wire.  For a code whose last labels are not to be used: the residual
   pairs of a lifted-product code (Lp_canonical), which a surgery window on a column or row also
   measures.  Unset: every label, the code's k. *)
let wires_per_block : int option ref = ref None

let data_per_block (code : Code.block) : int =
  let k = Code.logical_per_block code in
  match !wires_per_block with
  | None -> k
  | Some n when n >= 1 && n <= k -> n
  | Some n ->
      failwith (Printf.sprintf "--wires-per-block %d: a block of `%s` has %d labels" n code.Code.name k)

(* The lowering context — every floorplan and cost decision, named. *)

(** One outcome a unit produces, in the form a later reader can match against.

    [esrc] is the source slot index the producing statement wrote, in the names visible where the export is
    held — a gadget's own formals while it is being lowered, the caller's expressions once a call site has
    instantiated it. [ebnd] is the loop binder it varies over, if any, with that loop's range. [eband] is the
    `.qec` band the outcome actually landed in, and [edepth] the loop depth its writer was bound at — which is
    what `shift_rec` needs, and tagging a resolved selector with the reader's depth instead double-shifts it.
*)
type cexport = {
  esrc : idx;
  esrc_reg : Qppm_ast.creg;
  emaybe_written : bool;
  eopaque : bool;
  eunsupported_escape : string option;
  ebnd : (string * idx * idx) option;
  eband : band;
  edepth : int;
}

(* Source ancilla names are global across calls. Entries are newest first;
   an uncertain writer prevents a later read from falling back to an old port. *)
type aexport = PreparedPort of idx * idx * int | UncertainPort of idx option * string

and ctx = {
  code : Code.block;
      (* The user's code.  Every derived number
                                    below is a function of this.        [A6] *)
  q_band : band_map;
  layout : Code_layout.t option;
      (* The encoded-ancilla register.  It has a code, like `q_band` does - a magic port
     is a code block and a reader must be told which code the factory emits into.
     The physical ancilla has no `band_map` because it is not addressed by block: it
     is raw space, named only by band. *)
  lanc_band : band_map;
  emit_corridor : bool; (* request/release around a merge *)
  free_after_y_prep : bool;
  (* see R1.12 *)
  (* Symbolic, not `int`.  A call inside `for v in lo..hi` must advance the
     caller's cursor by `(hi - lo) * W` — a number no `int` can hold.  With an
     int cursor every trip of a loop writes the same band, an SSA defect
     (MeasAdder shows it). *)
  (* Two classical cursors, because there are two registers.  `syndrome[i]`
     is decoder input; `c[i]` is the algorithm's answers.  One shared cursor
     would keep them apart only by accident of ordering; separate registers are
     separate index spaces and each is SSA in its own. *)
  mutable syn_next : idx; (* syndrome[] - A8c/A8d *)
  mutable c_next : idx;
  (* c[] - the upper layer's own register *)
  (* **Where each `.qppm` outcome slot landed in the `.qec`.**

      Keyed by the source slot's printed form (`m[0]`, `c[cb]`), valued by the `.qec` selector the
      measurement that wrote it produced.  Last writer wins, and it must: 6,122 slots in the
      corpus are rewritten within one unit — `m[0]`/`m[1]` are scratch names reused every loop
      trip — so this is SSA renaming, not a table built once.
      A loop body gets a copy, which is the right scope: a binding made inside a trip does not
        escape it, and `{ c with … }` gives that for free. *)
  mutable c_slots : (string * Qec_ast.csel) list;
      (* **Where every outcome this unit produces can be found by a later
      reader — including one in another gadget.**

      `c_slots` is keyed on the printed source slot and starts empty in every
        gadget, so through it alone a consumer in gadget B cannot find a producer in
        gadget A: `of_csite` would fall through to its unbound arm and name a one-bit
        selector at the raw source index, which `shift_rec` rebases by the consumer's
        own output cursor.  For example `mxDescending(1,0,1,40)` then
        `ventCorrectAt(40,1,1,1,1)`, both naming source `c[40]`, would produce
        `c[9,12)` and read `c[52]`, a bit nothing writes.  `Gidney2025` and
        `CainXu2026` have 96 such sites.

      This is the other half: the source index expression a producer wrote, kept
        beside the `.qec` band it landed in, so a call site can instantiate it in
        the caller's own names.  `c_slots` answers "did this unit write this exact slot";
        this answers "did anything it called write a slot that this expression
        denotes", which is the question a cross-gadget read asks.
      A list, most recent first — last writer wins, exactly as `c_slots` does. *)
  mutable c_exports : cexport list;
      (** The loop binders this context is lowering inside, with their ranges. Used only to discharge "the
          solved binder value is inside the producer's range": an export match that cannot be shown in range
          is refused and the slot stays counted. Under-resolving is safe; over-resolving is a silent wrong
          band. *)
  mutable c_binders : (string * idx * idx) list;
      (* Two cursors, because two registers.  One shared cursor would make a surgery corridor
     and a T-port consecutive in a single space, so `merge … with LogicalAncilla[1,6)` and
     `magic |T> -> LogicalAncilla[0,1)` would read as neighbours in one register when they
     are not in the same register at all. *)
  mutable anc_next : idx; (* Physical ancilla: corridors, syndrome space *)
  mutable lanc_next : idx; (* Logical ancilla: encoded ancilla blocks *)
  mutable src_next : idx; (* Source cells for host-input selection bits (`mask=input`), relative *)
  src_base : idx;
  (* where those cells start: `rv_srcbase` in a gadget, 0 in the program *)
  (* The source's ancilla-slot namespace, mapped into the allocator's. [M2]

     Without the mapping the two are one register with no coordination, and they collide.
       `.qppm` writes `prepare |T> -> anc[0+6]` and then
       `measure Z q[a] Z anc[0+6]`, so `anc[6]` is a logical helper patch named
       by the user.  Meanwhile the local plan hands out `anc[1,9)` as a
       merge's routing chain from the same cursor and the same register.  In
       primer both are live at once: the chain occupying tiles 1..8 is, by
       index, the helper patch `anc[1]` .. `anc[8]` that three merges measure
       against.  Nor would anything allocate the helper: the magic would name no
       destination, the only `alloc` would be the merge's chain, and `anc[6]` would be
       measured without being brought online.

     The mapping is a binding, not a convention.  The only reusable resource is data
       qubits; everything else follows SSA.  So the compiler owns the `anc` index space:
       a `prepare` allocates a fresh 1-tile patch and binds the source's slot to it, and
       every later factor naming that slot resolves through the binding.  A
       re-`prepare` of the same source slot allocates a fresh patch and rebinds
       - which is exactly what SSA renaming means. *)
  (* The wire offset an `@ shift(e)` block is under.  A shift is an operation on the
     source's flat index, applied before `band_resolve` turns it into
     `family[block][logical]`. *)
  mutable wire_off : idx;
      (* Each binding remembers the loop depth it was made at (`lfactor.bound_depth`):
     the loop rule shifts a factor's patch by exactly the loops its `prepare` sat
     inside, which its value cannot say. *)
  mutable anc_env : aexport list;
  effects : Qppm_effects.table;
  call_signatures : (string * Call_summary.signature) list;
      (* How many loop bodies this context is inside.  0 at a unit's top level; each
     loop rule lowers its body in a sub-context one deeper.  Not a cursor: nothing
     advances it, and `if` branches (R1.6) stay at their parent's depth because
     their separate source-binding contexts keep the same depth and are never shifted. *)
  depth : int; (* A field of the printed report, always 0: unprepared ports are refused. *)
  mutable anc_unprepared : int;
  mutable blk_next : int; (* merged-block names: T0, T1, ...  *)
}

(* A code block is `LogicData`.

   At the QEC layer every code block is named after `LogicData`: the family is
   `LogicData` and a block is `LogicData[i]`.  The type stays the user's: it comes from the
   `codes:` declaration (`Surface`, `merged2`, whatever the file declares), never from
   the compiler.

   This is not the `.sysprog`'s `data`, and the difference is the point.  At the QEC
     layer the thing being addressed is a logical code block - `LogicData[a][0]` is
     block `a`'s logical qubit 0, an encoded qubit made of `n` physical ones.  At the
     system layer `data[i]` is one physical data qubit.  They are two different objects,
     so they do not share a name. *)
(* `LogicalAncilla` at the QEC layer.

   Every ancilla at this layer is a `LogicalAncilla`, not only the magic port: the `.qec`
   has no physical qubits in it at all.  An `alloc` of ancilla tiles allocates whole
   code blocks used as a routing chain; a `Z` factor on an ancilla is a logical operator on
   an encoded ancilla; the destination of a `magic |T>` names the code block the factory's
   state lands on.  Every one of those is a logical ancilla.

   So the layers separate four things:

       .qec       LogicData[i]        an encoded data qubit (a code block)
                  LogicalAncilla[i]   an encoded ancilla    (a code block)
       .sysprog   data[i]             one physical data qubit
                  ancilla[i]          one physical ancilla qubit

   `ancilla` unqualified means exactly one thing - a physical ancilla qubit - and
   it appears only in the listing, where that is the only kind there is. *)
let ctx_of_code ?(fam = "LogicData") (code : Code.block) : ctx =
  {
    code;
    layout = None;
    q_band =
      { fam; base = Lit 0; per_block = data_per_block code }
      (* The family a helper patch is addressed under.  `Z[ancilla[42][0]]`, not
     `Z[anc[42][0]]` - the same register, spelled the same way everywhere. *);
    lanc_band = { fam = "LogicalAncilla"; base = Lit 0; per_block = 1 };
    emit_corridor = true;
    free_after_y_prep = false;
    syn_next = Lit 0;
    c_next = Lit 0;
    c_slots = [];
    c_exports = [];
    c_binders = [];
    anc_next = Lit 0;
    lanc_next = Lit 0;
    src_next = Lit 0;
    src_base = Lit 0;
    wire_off = Lit 0;
    anc_env = [];
    effects = [];
    call_signatures = [];
    depth = 0;
    anc_unprepared = 0;
    blk_next = 0;
  }

let resource_cursors (c : ctx) : Resource_frame.t =
  {
    syndrome = c.syn_next;
    physical = c.anc_next;
    logical = c.lanc_next;
    records = c.c_next;
    source = c.src_next;
  }

let set_resource_cursors (c : ctx) (r : Resource_frame.t) =
  c.syn_next <- r.syndrome;
  c.anc_next <- r.physical;
  c.lanc_next <- r.logical;
  c.c_next <- r.records;
  c.src_next <- r.source

(* The lowering of a statement inside another.  It takes the serial number of the next fresh name, and gives
   the program, what it drops, and the next serial number. *)
type lower = ctx -> int -> Qppm_ast.ast -> prog * Drops.t * int
