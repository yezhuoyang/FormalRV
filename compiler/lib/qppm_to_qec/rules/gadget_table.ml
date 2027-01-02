(* R1, the lowered gadgets, and the evidence that the walk leaves for the plan. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context

(* The lowered gadget table. *)

type lowered = {
  lname : string;
  lsummary : Call_summary.t;
  lbody : prog;
  ldrops : Drops.t;
      (** The outcomes this gadget produces, in its own names. A caller instantiates them with the call's
          arguments and its own record base, so a later read in the caller resolves to the band the callee
          actually wrote. Invisible to the artifact: `lowered` is a private OCaml record; nothing in
          `qec_print` or in either Lean reader sees this field. *)
  lcmap : cexport list;
  lamap : aexport list;
      (* Only a self-recursion stub has this caller-scope rank. Its calls are admitted
     solely in a positive-rank branch; at rank zero they reserve no resources. *)
  lself_rank : string option;
  lrecursion : Recursive_contract.report option;
}

type lenv = lowered list

(* The finite interface used while lowering a recursive body. It contains no
   recursive body or guessed output bindings. Keep the four widths separate:
   the probe uses zero widths, and the real pass uses the solved resource frame. *)
let recursive_stub (contract : Recursive_contract.t) ~data_family ~ancilla_family
    (effects : Qppm_effects.flags) (widths : Recursive_contract.resources) : lowered =
  {
    lname = Recursive_contract.name contract;
    lsummary =
      Call_summary.create
        (Call_summary.with_source
           (Call_summary.signature
              ~parameters:(Recursive_contract.formals contract)
              ~data_family ~logical_family:ancilla_family)
           (Gexpr.fold widths.source <> Gexpr.Lit 0))
        widths;
    lbody = Skip;
    ldrops = Drops.zero;
    lself_rank = Some (Recursive_contract.rank contract);
    lrecursion = None;
    lcmap =
      List.filter_map
        (fun (reg, written) ->
          if not written then None
          else
            Some
              {
                esrc = Lit 0;
                esrc_reg = reg;
                emaybe_written = true;
                eopaque = true;
                eunsupported_escape =
                  Some "recursive call source record writes require a fixed-point record-binding analysis";
                ebnd = None;
                eband = { lo = Lit 0; hi = Lit 0 };
                edepth = 0;
              })
        [ (C, effects.c); (M, effects.m) ];
    lamap =
      (if effects.ports then
         [
           UncertainPort
             (None, "recursive call source ancilla writes require a fixed-point port-binding analysis");
         ]
       else []);
  }

let lenv_find (e : lenv) (nm : string) : lowered option = List.find_opt (fun l -> String.equal l.lname nm) e

(* Does the lowered callee take the source-frame base (`rv_srcbase`)? For moving its argument with a loop. *)
let has_source_in (e : lenv) (nm : string) : bool =
  match lenv_find e nm with Some l -> Call_summary.has_source l.lsummary | None -> false

(* Immutable evidence from the actual lowering walk. These are inputs for an
   independent checker, not proof certificates. Keep source-visible bindings
   distinct from reservation counters, particularly at guarded exits. *)
type plan_state = {
  resources : Recursive_contract.resources;
  record_slots : (string * Qec_ast.csel) list;
  record_exports : cexport list;
  ports : aexport list;
  binders : (string * idx * idx) list;
  wire_offset : idx;
  depth : int;
  block_next : int;
}

type lowering_plan = {
  source_node : Qppm_ast.ast;
  target_node : Qec_ast.prog;
  before : plan_state;
  after : plan_state;
  serial_before : int;
  serial_after : int;
  losses : Drops.t;
  children : lowering_plan list;
  loop_pitch : Recursive_contract.resources option;
  callee : lowered option;
}

let plan_state (c : ctx) : plan_state =
  {
    resources = resource_cursors c;
    record_slots = c.c_slots;
    record_exports = c.c_exports;
    ports = c.anc_env;
    binders = c.c_binders;
    wire_offset = c.wire_off;
    depth = c.depth;
    block_next = c.blk_next;
  }

(** Why a gadget did not lower — its own reason, kept by name.

    Without this table the caller reports a cause that does not exist. `DJ`'s program calls `djOracle`, a leaf
    gadget refused for `testBit`. The call site can see only "declared, but not in the environment" and would
    conclude CYCLIC — naming a cycle in a call graph that has none, and hiding the one fact a reader needs.

    A cycle is what is left after every concrete reason is accounted for: a gadget whose only obstacle is a
    call to another gadget that is itself still missing. *)
let failed : (string, string) Hashtbl.t = Hashtbl.create 16

let note_failure (nm : string) (why : string) : unit = Hashtbl.replace failed nm why
let failure_of (nm : string) : string option = Hashtbl.find_opt failed nm

(** The gadgets that are not [lowered], each with its reason. [lower] lowers a gadget again, against the final
    environment and in a context of its own: a refused gadget would leave the cursors of the program part way
    through it. The reason of a caller quotes that of its callee, which during the lowering may have been a
    temporary one, so the reasons are noted and derived again until they settle. *)
let refusals ~(name : 'g -> string) ~(lowered : string -> bool) ~(lower : 'g -> unit) (gadgets : 'g list) :
    (string * string) list =
  let reason g =
    if lowered (name g) then None
    else
      match lower g with
      | () -> Some (name g, "not reached by the fixpoint (internal)")
      | exception (Refuse1 why | Gexpr.Refused why) -> Some (name g, why)
  in
  let derive () = List.filter_map reason gadgets in
  let rec settle found fuel =
    if fuel <= 0 then found
    else begin
      List.iter (fun (name, why) -> note_failure name why) found;
      let again =
        Compile_profile.stage
          (Printf.sprintf "qec settle round, %d refused, fuel %d" (List.length found) fuel)
          derive
      in
      if again = found then found else settle again (fuel - 1)
    end
  in
  settle (derive ()) (List.length gadgets + 1)

(* The walk.  Structurally recursive; no fuel, no `partial`.

   `n` is a fresh-binder counter: the derived forms name their binders `#g<n>`,
   `#d<n>`, and the .qec reader strips everything from `#` to end of line, so no
   source line can name one and no user index can capture one.        [A3e] *)

(* Every pitch that is not the trip's own width is on record.  A header laid
   out at the widest trip's pitch over-declares, and a reader who takes the
   `.qec` resource line as tight must be told where it is not.  Keyed by text so
   the fixpoint's repeated lowerings of one gadget record one line; cleared per
   compile like `failed`. *)
let pitched : (string, unit) Hashtbl.t = Hashtbl.create 8

type bound_obligation = {
  binder : string;
  lower : idx;
  upper : idx;
  demand : idx;
  ceiling : idx;
  register : string;
}

(* Preserve the actual successful bound queries for independent parametric checking. *)
let bound_obligations : bound_obligation list ref = ref []
let clip (n : int) (s : string) : string = if String.length s <= n then s else String.sub s 0 n ^ " ..."

let note_pitch ~(v : string) ~(hi : idx) (what : string) (w : idx) (b : idx) : unit =
  Hashtbl.replace pitched
    (Printf.sprintf "`for %s < %s` %s: `%s` laid out at `%s`" v
       (clip 40 (Gexpr.pp hi))
       what
       (clip 100 (Gexpr.pp w))
       (clip 100 (Gexpr.pp b)))
    ()

(* The binder-free slot width of one cursor for a loop `for v in [lo,hi)`, or a
    refusal that names the loop, the register and the width.  One helper for
    the three loop arms (R1.3/R1.4/R1.5) and all four cursors. *)
let slot_width ~(v : string) ~(lo : idx) ~(hi : idx) (what : string) (w : idx) : idx =
  match Gexpr.bound_over ~v ~lo ~hi w with
  | Some b ->
      bound_obligations :=
        { binder = v; lower = lo; upper = hi; demand = w; ceiling = b; register = what } :: !bound_obligations;
      if Gexpr.mentions v w then note_pitch ~v ~hi what w b;
      b
  | None ->
      refuse
        "loop `for %s < %s`: per-trip %s width `%s` varies with the binder and no endpoint of the range is \
         known to bound the others; the loop rule lays trips at `base + (%s - lo)*W` and will not guess a \
         pitch"
        v (Gexpr.pp hi) what (Gexpr.pp w) v

(* An imported binding may have been replaced by the previous iteration. Until
   this iteration establishes a new binding, resolving that import needs a phi
   value. Keep barriers at loop entry instead of reusing the pre-loop writer. *)
let loop_entry (c : ctx) (_lg : lenv) ~v:_ lo hi body : ctx =
  match fold (Sub (hi, lo)) with
  | Lit n when n <= 1 -> c
  | _ ->
      (* A recursive lowering stub has no record exports yet. An empty lcmap is
         therefore not evidence that the source call cannot write a register. *)
      let writes = Qppm_effects.body (Qppm_effects.lookup c.effects) body in
      let anc, creg, mreg = (writes.ports, writes.c, writes.m) in
      let why = "loop-carried overwrite requires previous-iteration state selection" in
      {
        c with
        anc_env =
          (if not anc then c.anc_env
           else
             List.map
               (function
                 | PreparedPort (source, _, _) as entry ->
                     if (Qppm_effects.body ~port:source (Qppm_effects.lookup c.effects) body).ports then
                       UncertainPort (Some source, why)
                     else entry
                 | UncertainPort _ as e -> e)
               c.anc_env);
        c_exports =
          List.map
            (fun e ->
              if (e.esrc_reg = C && creg) || (e.esrc_reg = M && mreg) then
                { e with eunsupported_escape = Some why }
              else e)
            c.c_exports;
      }
