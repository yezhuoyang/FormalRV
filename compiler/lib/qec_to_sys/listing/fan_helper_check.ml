(* L1b and L1d: the representative and fan helpers of a listing, and their callers. *)

open Gexpr
module S = Sys_ast
module M = Sysc_machine
open Listing_walk

(* L1b: representative helpers *)

(* an index's literal offset from a formal, read as written where it is `f` or `f + c` (a helper
   has millions of operands), else by the linear forms *)
let offset_from (f : string) (e : idx) : int option =
  match e with
  | Var x when x = f -> Some 0
  | (Add (Var x, Lit c) | Add (Lit c, Var x)) when x = f -> Some c
  | Var _ | Add (Var _, Lit _) | Add (Lit _, Var _) -> None
  | e -> lit_diff e (Var f)

let block_offset what ~(port : bool) (q : qubit) : int =
  if q.reg <> if port then "ancilla" else "data" then
    refusal "%s: the target %s[%s] is outside the block's register" what q.reg (pp q.index);
  match offset_from "dbase" q.index with
  | Some c -> c
  | None -> refusal "%s: the target %s[%s] is not dbase + a literal site" what q.reg (pp q.index)

(* the cells each fan helper's arms use, as L1 found them (for the callers' rule) *)
let fan_cells : (string, int) Hashtbl.t = Hashtbl.create 8

let check_dispatch (m : M.t) (code : Code.block) (g : S.gadget) (body : S.prog) : int =
  let name = g.S.gname in
  (* a multi-code file's helper names its code (`...__<Code>`) *)
  let code = Expand_env.tagged_code code name in
  let kind, port =
    try Dispatch_templates.dispatch_kind name with Fragment_simulation.Mismatch msg -> refusal "%s" msg
  in
  let ladder = Expand_env.has_prefix Expand_env.ladder_prefix name in
  let fan = Expand_env.has_prefix Expand_env.fan_prefix name in
  let cover = Expand_env.has_prefix Expand_env.cover_prefix name in
  (* the check qubit's key, once (not for every gate of every arm) *)
  let cq_key = "ancilla:" ^ Polynomial_forms.canon_key (Var "cq") in
  let arms =
    match body with
    | S.Case (Var "sel", arms) -> arms
    | _ -> refusal "%s: a representative helper must be one dispatch on its selector" name
  in
  if List.map fst arms <> List.init code.Code.k Fun.id then
    refusal "%s: the alternatives must be the representatives 0..%d, once each" name (code.Code.k - 1);
  List.iter
    (fun (j, arm) ->
      let what = Printf.sprintf "%s alternative %d in the listing" name j in
      let sites, negative =
        try Dispatch_templates.declared_row code kind j
        with Fragment_simulation.Mismatch msg -> refusal "%s" msg
      in
      let gates = ref [] and signs = ref 0 and frames = ref [] in
      let conjugated = ref 0 and plain = ref 0 in
      if cover then begin
        (* the rule of Dispatch_templates.check_dispatch for a covering layer, on the listing: one CNOT
         between ancilla[cw + i] and the row's i-th site of data[dbase + ..], and nothing else *)
        let letter = match kind with Qppm_ast.X -> Code.PX | _ -> Code.PZ in
        if kind = Qppm_ast.Y || negative || List.exists (fun (_, p) -> p <> letter) sites then
          refusal "%s: the row is not a positive product of X alone or of Z alone" what;
        let cell (q : qubit) =
          match if q.reg = "ancilla" then offset_from "cw" q.index else None with
          | Some c when c >= 0 -> c
          | _ -> refusal "%s: %s[%s] is not ancilla[cw + a covering qubit]" what q.reg (pp q.index)
        in
        let pairs = ref [] in
        walk_line m what (flatten what arm) (fun (u : use) ->
            List.iter
              (fun (_, inst) ->
                if inst <> None then
                  refusal "%s: an operation on an ancilla the alternative requests itself" what)
              u.operands;
            match (u.ev.op.S.kind, u.operands) with
            | S.Gate2q "CNOT", [ (c, _); (t, _) ] ->
                pairs :=
                  (if letter = Code.PX then (cell c, block_offset what ~port:false t)
                   else (cell t, block_offset what ~port:false c))
                  :: !pairs
            | S.Route, _ -> ()
            | k, _ -> refusal "%s: unexpected `%s`" what (S.opkind_pretty k));
        if List.sort compare !pairs <> List.mapi (fun i (q, _) -> (i, q)) sites then
          refusal "%s: the layer is not the declared row, covering qubit i on its i-th site" what
      end
      else if fan then begin
        (* the arm rule of Dispatch_templates.fan_arm, on the arm's operations in time order (`hold`
         refuses two overlapping uses of one qubit, so the order is the execution order) *)
        let ctl (q : qubit) =
          if q.reg <> "ancilla" then None
          else if q.key = cq_key then Some Dispatch_templates.FCq
          else
            match offset_from "cw" q.index with
            | Some c when c >= 0 -> Some (Dispatch_templates.FCw c)
            | _ -> None
        in
        let ops = ref [] in
        walk_line m what (flatten what arm) (fun (u : use) ->
            List.iter
              (fun (_, inst) ->
                if inst <> None then
                  refusal "%s: an operation on an ancilla the alternative requests itself" what)
              u.operands;
            let op =
              match (u.ev.op.S.kind, u.operands) with
              | S.Gate2q gate, [ (c, _); (t, _) ] -> (
                  match (ctl c, if gate = "CNOT" then ctl t else None) with
                  | Some cc, Some ct -> Dispatch_templates.FCopy (cc, ct)
                  | Some cc, None ->
                      let letter =
                        match gate with
                        | "CNOT" -> Code.PX
                        | "CY" -> Code.PY
                        | "CZ" -> Code.PZ
                        | _ -> refusal "%s: gate %s is not a controlled Pauli" what gate
                      in
                      Dispatch_templates.FCtrl (cc, (block_offset what ~port t, letter))
                  | None, _ -> refusal "%s: unexpected `%s`" what (S.opkind_pretty u.ev.op.S.kind))
              | S.Gate1q "Z", [ (c, _) ] -> (
                  match ctl c with
                  | Some cc -> Dispatch_templates.FSign cc
                  | None -> refusal "%s: unexpected `%s`" what (S.opkind_pretty u.ev.op.S.kind))
              | k, _ -> refusal "%s: unexpected `%s`" what (S.opkind_pretty k)
            in
            ops := op :: !ops);
        let w =
          try Dispatch_templates.fan_arm what sites negative (List.rev !ops)
          with Fragment_simulation.Mismatch msg -> refusal "%s" msg
        in
        Hashtbl.replace fan_cells name (max w (Option.value ~default:0 (Hashtbl.find_opt fan_cells name)))
      end
      else
        walk_line m what (flatten what arm) (fun (u : use) ->
            List.iter
              (fun (_, inst) ->
                if inst <> None then
                  refusal "%s: an operation on an ancilla the alternative requests itself" what)
              u.operands;
            match (u.ev.op.S.kind, u.operands) with
            (* `cat-gates`: a Z ladder conjugated on its check qubit, CZ(cq, q) as CNOT(q, cq) and the
         sign as X on cq (`Sysc_cat_gates.conjugate_ladder`) *)
            | S.Gate2q "CNOT", [ (c, _); (t, _) ]
              when ladder && kind = Qppm_ast.Z && t.key = cq_key && c.key <> cq_key ->
                incr conjugated;
                gates := (block_offset what ~port c, Code.PZ) :: !gates
            | S.Gate1q "X", [ (c, _) ] when ladder && kind = Qppm_ast.Z && c.key = cq_key ->
                incr conjugated;
                incr signs
            | S.Gate2q gate, [ (c, _); (t, _) ] when ladder ->
                if c.key <> cq_key then refusal "%s: %s is not controlled by ancilla[cq]" what gate;
                incr plain;
                let letter =
                  match gate with
                  | "CNOT" -> Code.PX
                  | "CY" -> Code.PY
                  | "CZ" -> Code.PZ
                  | _ -> refusal "%s: gate %s is not a controlled Pauli" what gate
                in
                gates := (block_offset what ~port t, letter) :: !gates
            | S.Gate1q "Z", [ (c, _) ] when ladder && c.key = cq_key ->
                incr plain;
                incr signs
            | (S.PauliFrameUpdate | S.PauliFrameTable), _ when not ladder -> frames := u.ev.op :: !frames
            | k, _ -> refusal "%s: unexpected `%s`" what (S.opkind_pretty k));
      if fan || cover then ()
      else if ladder then begin
        if !conjugated > 0 && !plain > 0 then
          refusal "%s: gates from the check qubit beside gates onto it" what;
        let got = List.sort compare !gates in
        if List.length (List.sort_uniq compare (List.map fst got)) <> List.length got then
          refusal "%s: a site is targeted twice" what;
        if got <> sites then refusal "%s: the ladder is not the declared row" what;
        if !signs <> if negative then 1 else 0 then
          refusal "%s: %d Z on cq for a %s row" what !signs (if negative then "negative" else "positive")
      end
      else begin
        match !frames with
        | [ o ] ->
            let ax = function S.PaX -> Code.PX | S.PaY -> Code.PY | S.PaZ -> Code.PZ in
            let got =
              List.sort compare
                (List.map
                   (fun (s : S.site) ->
                     if s.S.shi <> None then refusal "%s: a frame operand range" what;
                     match s.S.spauli with
                     | Some a -> (block_offset what ~port (qubit_of what s.S.sreg s.S.sidx), ax a)
                     | None -> refusal "%s: a frame operand without its axis" what)
                   o.S.sites)
            in
            if got <> sites then refusal "%s: the frame update is not the declared row" what;
            (* its condition is the bands the caller passes: read i is [r_i, r_i + n_i), or the
             source cell r_i; in a helper without the formal n_i (`frame-widths`), [r_i, r_i + w) with w a
             number *)
            List.iteri
              (fun i (r : S.rec_band) ->
                let base = Var ("r" ^ string_of_int i) in
                let ok =
                  fold r.S.rbase = base
                  &&
                  match r.S.rreg with
                  | S.CSrc _ -> fold r.S.rlen = Lit 1
                  | _ -> (
                      if List.mem ("n" ^ string_of_int i) g.S.gformals then
                        fold r.S.rlen = Var ("n" ^ string_of_int i)
                      else match fold r.S.rlen with Lit w -> w >= 1 | _ -> false)
                in
                if not ok then refusal "%s: read %d is not the band the caller passes" what i)
              o.S.reads;
            let passed =
              List.length
                (List.filter
                   (fun f ->
                     String.length f > 1
                     && f.[0] = 'r'
                     && String.for_all (fun c -> c >= '0' && c <= '9') (String.sub f 1 (String.length f - 1)))
                   g.S.gformals)
            in
            if List.length o.S.reads <> passed then
              refusal "%s: the frame update reads %d bands, the helper is passed %d" what
                (List.length o.S.reads) passed
        | _ -> refusal "%s: a frame alternative must be one frame update" what
      end)
    arms;
  List.length arms

(* L1d: the callers of the fan helpers

   The callers' rule of `Dispatch_templates.check_fan_callers`, on the listing: in a body that
   calls a fan helper, its `cw` argument is the first cell of a `request_ancilla` of literal
   count at least the cells the helper uses (`fan_cells`), made earlier in the same scope or an
   enclosing one, not yet released, and released (if at all) in the scope of its request; no
   other operation or call names a cell of that range by a literal offset from its base.  A
   request is fresh |0>, each call returns it to |0>, so it is |0> at every call.  A cell named
   by an index not comparable with the base is the allocation's to keep apart (C5).  Returns
   the fan calls checked. *)
let check_fan_callers (what : string) (body : S.prog) : int =
  let is_fan n = Expand_env.has_prefix Expand_env.fan_prefix n in
  (* a request or release of a range, alone or batched by the ancilla bandwidth: a loop of
     literal trips whose trip k names the literal count c_k at base + c_0 + ... + c_(k-1); the
     range [base, base + total) *)
  let ranged0 (p : S.prog) : (bool * idx * idx) option =
    match p with
    | S.Op { S.kind = (S.RequestAncilla n | S.ReleaseAncilla n) as k; S.sites = [ site ]; _ } ->
        Some ((match k with S.RequestAncilla _ -> true | _ -> false), fold site.S.sidx, fold n)
    | S.ForRange
        (v, lo, hi, _, S.Op { S.kind = (S.RequestAncilla n | S.ReleaseAncilla n) as k; S.sites = [ site ]; _ })
      -> (
        match (fold lo, fold hi) with
        | Lit lo, Lit hi when hi > lo ->
            let at i e = fold (subst_idx [ (v, Lit i) ] e) in
            let base = at lo site.S.sidx in
            let rec tile i off =
              if i = hi then Some off
              else
                match (at i n, lit_diff (at i site.S.sidx) base) with
                | Lit c, Some d when d = off && c >= 1 -> tile (i + 1) (off + c)
                | _ -> None
            in
            Option.map
              (fun total -> ((match k with S.RequestAncilla _ -> true | _ -> false), base, Lit total))
              (tile lo 0)
        | _ -> None)
    | _ -> None
  in
  let bases = ref [] in
  let rec collect (p : S.prog) =
    match p with
    | S.Seq (a, b) ->
        collect a;
        collect b
    | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> collect b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> collect b) arms
    | S.Call (n, [ _; _; _; cw ], _) when is_fan n -> bases := fold cw :: !bases
    | S.Call (n, _, _) when is_fan n -> refusal "%s: a call of %s without its four arguments" what n
    | _ -> ()
  in
  collect body;
  if !bases = [] then 0
  else begin
    (* one representative per workspace base: two writings of one address (the same linear
       form) are one base.  A request written `a + (b + c)` where the call passes `(a + b) + c`
       is otherwise read as another operation naming the workspace (F54). *)
    (* the printer's value-preserving normal form (Sys_ast.fold_pr) as a last test: two
       spellings of one large base that the prover cannot decide (F61) *)
    let same a b =
      a = b
      || lit_diff a b = Some 0
      || (try Sysc_prove.equal a b with _ -> false)
      || S.pp (S.fold_pr a) = S.pp (S.fold_pr b)
    in
    let ws =
      List.fold_left
        (fun acc b -> if List.exists (same b) acc then acc else b :: acc)
        [] (List.sort_uniq compare !bases)
    in
    let canon (b : idx) : idx = match List.find_opt (same b) ws with Some w -> w | None -> b in
    let ranged (p : S.prog) = Option.map (fun (req, b, n) -> (req, canon b, n)) (ranged0 p) in
    (* the widest request at each workspace base: the range no other operation may name *)
    let width : (idx, int) Hashtbl.t = Hashtbl.create 4 in
    let rec widths (p : S.prog) =
      match p with
      | S.Seq (a, b) ->
          widths a;
          widths b
      | S.Guard (_, b) | S.GuardNot (_, b) -> widths b
      | S.Case (_, arms) -> List.iter (fun (_, b) -> widths b) arms
      | p when match ranged p with Some (true, b, _) -> List.mem b ws | _ -> false -> (
          match ranged p with
          | Some (_, b, Lit n) ->
              Hashtbl.replace width b (max n (Option.value ~default:0 (Hashtbl.find_opt width b)))
          | Some (_, b, n) ->
              refusal "%s: the fan workspace ancilla[%s] is requested with the symbolic count %s" what (pp b)
                (pp n)
          | None -> ())
      | S.ForRange (_, _, _, _, b) -> widths b
      | _ -> ()
    in
    widths body;
    let inside (e : idx) =
      List.exists
        (fun b ->
          match (lit_diff e b, Hashtbl.find_opt width b) with
          | Some c, Some n -> c >= 0 && c < n
          | Some c, None -> c = 0
          | None, _ -> false)
        ws
    in
    let touches (ss : S.site list) =
      List.exists
        (fun (s : S.site) ->
          s.S.sreg <> S.RData
          && (inside s.S.sidx
             ||
             match s.S.shi with
             | None -> false
             | Some h ->
                 inside h
                 || List.exists
                      (fun b ->
                        match (lit_diff s.S.sidx b, lit_diff h b, Hashtbl.find_opt width b) with
                        | Some lo, Some hi, Some n -> lo < n && hi >= 0
                        | _ -> false)
                      ws))
        ss
    in
    let calls = ref 0 in
    (* live: the requested workspaces (base -> count); local: those requested in this scope *)
    let rec go (live : (idx * int) list) (local : idx list) (p : S.prog) : (idx * int) list * idx list =
      match p with
      | S.Skip -> (live, local)
      | S.Seq (a, b) ->
          let live, local = go live local a in
          go live local b
      | p when match ranged p with Some (_, b, _) -> List.mem b ws | None -> false -> (
          match ranged p with
          | Some (true, b, n) -> (
              if List.mem_assoc b live then
                refusal "%s: the fan workspace ancilla[%s] is requested twice" what (pp b);
              match n with Lit n -> ((b, n) :: live, b :: local) | _ -> assert false)
          | Some (false, b, n) -> release live local b n
          | None -> assert false)
      | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) ->
          ignore (go live [] b);
          (live, local)
      | S.Case (_, arms) ->
          List.iter (fun (_, b) -> ignore (go live [] b)) arms;
          (live, local)
      | S.Op o ->
          if touches o.S.sites then
            refusal "%s: `%s` names a cell of a fan workspace" what (S.opkind_pretty o.S.kind);
          (live, local)
      | S.Call (n, [ sel; cq; dbase; cw ], _) when is_fan n -> fan_call live local n sel cq dbase cw
      | S.Call (n, args, _) ->
          if List.exists inside args then refusal "%s: a call of %s names a cell of a fan workspace" what n;
          (live, local)
    and release live local b n =
      (match List.assoc_opt b live with
      | None -> refusal "%s: the fan workspace ancilla[%s] is released and was not requested" what (pp b)
      | Some k ->
          if not (List.mem b local) then
            refusal "%s: the fan workspace ancilla[%s] is released in a scope inside its request's" what
              (pp b);
          if fold n <> Lit k then refusal "%s: the fan workspace ancilla[%s] is released partly" what (pp b));
      (List.remove_assoc b live, List.filter (( <> ) b) local)
    and fan_call live local n sel cq dbase cw =
      if List.exists inside [ sel; cq; dbase ] then
        refusal "%s: a call of %s names a cell of a fan workspace outside `cw`" what n;
      let need =
        match Hashtbl.find_opt fan_cells n with
        | Some k -> k
        | None -> refusal "%s: the fan helper %s was not checked" what n
      in
      (match List.assoc_opt (canon (fold cw)) live with
      | None ->
          if Sys.getenv_opt "SYSC_FAN_DEBUG" <> None then begin
            Printf.eprintf "[fan] call cw %s\n  canon %s\n" (pp (fold cw)) (pp (canon (fold cw)));
            List.iter
              (fun (b, k) ->
                Printf.eprintf "  live %d: %s\n  diff %s\n" k (pp b)
                  (match lit_diff b (fold cw) with Some d -> string_of_int d | None -> "none"))
              live;
            List.iter (fun b -> Printf.eprintf "  ws: %s\n" (pp b)) ws
          end;
          refusal "%s: the workspace ancilla[%s] of a call of %s is not requested before it" what (pp cw) n
      | Some k when k < need ->
          refusal "%s: the workspace ancilla[%s] of %d cells is narrower than the %d cells %s uses" what
            (pp cw) k need n
      | Some _ -> incr calls);
      (live, local)
    in
    ignore (go [] [] body);
    !calls
  end

let reset () = Hashtbl.reset fan_cells
