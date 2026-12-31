(* `root-inline` (.qppm -> .qppm, optional): the program body's calls become their gadgets' bodies.

   Why.  The resource VM's idle cadence (`idle_period` on `spec maintenance`, Zhou2025 F30, storage rounds every 8 ms)
   finds a block idle only between the busy intervals of the program frame's own actions, and a call is one interval
   per block, from its first use to its last.  With the program's calls inlined, each phase of a call (a lookup, an
   addition, an unlookup) is a statement of the program frame, and a block that a phase does not name is idle across
   that phase.  Nothing else changes: the same gadgets run in the same order.

   What.  A statement `g(args) @ m` of the program body becomes g's body with each formal replaced by its argument,
   under `Embed sh` when m is `shift(sh)`.  That is the call's meaning (a call is its body with the formals bound, its
   wires placed by the map), so the program is the same one.  `depth` levels are inlined, one level per round over the
   new program body.

   A call stays a call, with the reason reported, when
   - its gadget has no definition, or calls itself (directly);
   - its body has a loop or parity binder that its arguments mention or that is one of its formals (substitution would
     capture it);
   - its body names an ancilla (`anc`) or a scratch record (`m`) directly: those are the frame's own, and two inlined
     bodies would share them.
   Test: compiler/test/qppm_passes/root_inline_tests.ml. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.root_inline.cell)

(* levels, from FORMALRV_ROOT_INLINE_DEPTH (default 1) *)
let depth () =
  match Sys.getenv_opt "FORMALRV_ROOT_INLINE_DEPTH" with
  | Some s -> ( match int_of_string_opt (String.trim s) with Some n when n >= 1 -> n | _ -> 1)
  | None -> 1

type report = { inlined : string list; kept : (string * string) list }

let rec binders acc = function
  | ForRange (v, _, _, b) | ForRangeH (v, _, _, b) | ForRangeDown (v, _, b) -> binders (v :: acc) b
  | App (a, b) | Ite (_, a, b) -> binders (binders acc a) b
  | Cond (_, b) | CondNot (_, b) | Embed (_, b) -> binders acc b
  | ParityC (v, _, _, _, _) -> v :: acc
  | _ -> acc

(* a direct use of the frame's ancillas or scratch records *)
let rec own_frame = function
  | App (a, b) | Ite (_, a, b) -> own_frame a || own_frame b
  | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) | Embed (_, b) -> own_frame b
  | Cond (s, b) | CondNot (s, b) -> s.creg = M || own_frame b
  | MeasP (axis, dst) -> dst.creg = M || List.exists (fun (f : pfactor) -> f.reg = Anc) axis
  | ParityC (_, _, src, _, dst) -> src.creg = M || dst.creg = M
  | FrameP axis | FrameC axis -> List.exists (fun (f : pfactor) -> f.reg = Anc) axis
  | PpmRot r -> List.exists (fun (f : pfactor) -> f.reg = Anc) r.paxis
  | PrepMagic _ | Meas _ -> true
  | Nop | Call _ | Gate _ | Rot _ -> false

let rec calls_self name = function
  | Call (n, _, _) -> n = name
  | App (a, b) | Ite (_, a, b) -> calls_self name a || calls_self name b
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Embed (_, b)
  | Cond (_, b)
  | CondNot (_, b) ->
      calls_self name b
  | _ -> false

let apply_once (f : qppm_file) (inl : string list ref) (kept : (string * string) list ref) (body : ast) : ast
    =
  let inline name args map =
    match find_gadget f name with
    | None -> Error "no definition"
    | Some g when calls_self name g.gbody -> Error "it calls itself"
    | Some g when List.length g.gparams <> List.length args -> Error "its arguments do not match its formals"
    | Some g when own_frame g.gbody -> Error "its body names the frame's ancillas or scratch records"
    | Some g -> (
        let bs = binders [] g.gbody in
        match List.find_opt (fun v -> List.mem v g.gparams || List.exists (mentions v) args) bs with
        | Some v -> Error (Printf.sprintf "its binder %s would capture an argument" v)
        | None ->
            let env = List.combine g.gparams args in
            let b = map_exprs (fun e -> fold (subst_env env e)) g.gbody in
            Ok (match map with MapId -> b | MapShift sh -> Embed (sh, b)))
  in
  let rec go = function
    | App (a, b) -> App (go a, go b)
    | Call (name, args, map) as c -> (
        match inline name args map with
        | Ok b ->
            inl := name :: !inl;
            b
        | Error why ->
            kept := (name, why) :: !kept;
            c)
    | p -> p
  in
  go body

let apply (f : qppm_file) : qppm_file * report =
  match f.prog_body with
  | None -> (f, { inlined = []; kept = [] })
  | Some body ->
      let inl = ref [] and kept = ref [] in
      let rec rounds n body = if n = 0 then body else rounds (n - 1) (apply_once f inl kept body) in
      let body = rounds (depth ()) body in
      ({ f with prog_body = Some body }, { inlined = List.rev !inl; kept = List.rev !kept })
