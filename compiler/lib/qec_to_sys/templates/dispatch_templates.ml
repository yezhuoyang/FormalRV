(* C2, representative helpers and the arms of the fan helpers. *)

open Gexpr
open Sysc_ir
open Fragment_simulation

(* Representative helpers

   Alternative j of a ladder helper must be, exactly, the controlled Pauli of the
   declared row K[j] from the check qubit `cq`: one CNOT/CY/CZ per site of the row (X/Y/Z)
   onto `dbase + site` in the right register, no site twice, and a Z on `cq` iff the row
   is negative.  Controlled Paulis with one control and distinct targets commute and
   compose to the controlled product, so the alternative is controlled-K[j]; the merge
   round around the call is checked (at representative 0) as an ordinary merge, and its
   correctness uses only that its ladder is a controlled logical of the declared code.
   Alternative j of a frame helper must be one frame update on exactly the sites and
   axes of K[j].  Rows are read here from `Code`, independently of P2; a Y row is the
   product of the X and Z rows with its phase recomputed. *)
let declared_row (code : Code.block) (kind : Qppm_ast.pkind) (j : int) : (int * Code.pauli) list * bool =
  let row k =
    match Code.logical_row code k j with
    | Some r -> r
    | None -> mismatch "code `%s` declares no representative %d" code.Code.name j
  in
  match kind with
  | Qppm_ast.X ->
      let r = row Code.PX in
      (List.sort compare r.Code.sites, r.Code.negative)
  | Qppm_ast.Z ->
      let r = row Code.PZ in
      (List.sort compare r.Code.sites, r.Code.negative)
  | Qppm_ast.Y -> (
      let a = row Code.PX and b = row Code.PZ in
      (* i X Z, site by site: X.Z = -iY, Z.X = iY, X.Y = iZ, ... with the phase counted in quarter turns *)
      let mul p q =
        match (p, q) with
        | Code.PX, Code.PZ -> (Some Code.PY, 3)
        | Code.PZ, Code.PX -> (Some Code.PY, 1)
        | Code.PX, Code.PY -> (Some Code.PZ, 1)
        | Code.PY, Code.PX -> (Some Code.PZ, 3)
        | Code.PY, Code.PZ -> (Some Code.PX, 1)
        | Code.PZ, Code.PY -> (Some Code.PX, 3)
        | p, q when p = q -> (None, 0)
        | _ -> (None, 0)
      in
      let qs = List.sort_uniq compare (List.map fst a.Code.sites @ List.map fst b.Code.sites) in
      let phase = ref (1 + (if a.Code.negative then 2 else 0) + if b.Code.negative then 2 else 0) in
      let ta = Hashtbl.create 64 and tb = Hashtbl.create 64 in
      List.iter (fun (q, p) -> Hashtbl.replace ta q p) a.Code.sites;
      List.iter (fun (q, p) -> Hashtbl.replace tb q p) b.Code.sites;
      let sites =
        List.filter_map
          (fun q ->
            match (Hashtbl.find_opt ta q, Hashtbl.find_opt tb q) with
            | Some p, None | None, Some p -> Some (q, p)
            | Some p, Some p' ->
                let r, k = mul p p' in
                phase := !phase + k;
                Option.map (fun r -> (q, r)) r
            | None, None -> None)
          qs
      in
      match !phase mod 4 with
      | 0 -> (sites, false)
      | 2 -> (sites, true)
      | _ -> mismatch "logical Y of code `%s` at index %d is not Hermitian" code.Code.name j)

let dispatch_kind (name : string) : Qppm_ast.pkind * bool =
  let prefix =
    List.find
      (fun p -> Expand_env.has_prefix p name)
      [ Expand_env.ladder_prefix; Expand_env.fan_prefix; Expand_env.frame_prefix; Expand_env.cover_prefix ]
  in
  let rest = String.sub name (String.length prefix) (String.length name - String.length prefix) in
  let kind =
    match rest.[0] with
    | 'X' -> Qppm_ast.X
    | 'Y' -> Qppm_ast.Y
    | 'Z' -> Qppm_ast.Z
    | _ -> mismatch "%s: unknown Pauli kind" name
  in
  let port = Expand_env.has_prefix "LogicalAncilla" (String.sub rest 1 (String.length rest - 1)) in
  (kind, port)

(* The site of `dbase + q` in the helper's register, as an integer q. *)
let block_offset ~(port : bool) (what : string) (q : qubit) : int =
  let e =
    match (q, port) with
    | QD e, false | QP e, true -> e
    | _ -> mismatch "%s: a target outside the block's register" what
  in
  match e with
  | Add (Var "dbase", Lit c) -> c
  | Var "dbase" -> 0
  | _ -> (
      match Exact_forms.exact (fold e) with
      | [ ("dbase", 1) ], c -> c
      | _ -> mismatch "%s: target `%s` is not dbase + a literal site" what (pp e))

(* Fan-out ladders: the arm rule (C2 and L1)

   An arm of a `fanLadder` helper, as its operations in order, over the controls cq (`FCq`)
   and the workspace cells cw + i (`FCw i`).  The walk keeps, per control x, the bit s(x):
   s(cq) = 1 and every cell 0 on entry (the caller passes a workspace in |0>, its rule).

     CNOT a -> b, both controls, b <> cq    s(b) := s(b) xor s(a)
     C-P a -> block site t                   requires s(a) = 1; collects (t, P)
     Z cq                                    the sign
     anything else                           refused

   and at the end every cell is 0 again, the collected sites are the declared row with no
   site twice, and Z is on cq iff the row is negative.  Why that is controlled-(+-K[j]) on cq
   with the workspace back to |0>: on the controls' computational basis, in the branch
   cq = c every control x holds s(x) * c (a CNOT permutes basis states by xor, and a
   controlled Pauli is diagonal on its control), so a C-P from a control with s = 1 applies
   P^c to its site; the sites are distinct and Paulis on distinct sites commute
   (Ladder.ctrl_list_prod; the sign, Ladder.ctrl_neg); at the end the cells hold 0 * c.  The
   block lies in another register than the controls (data), or, for a LogicalAncilla block,
   apart from them by the caller's allocation (C5), as for cq.  Returns the cells used (the
   workspace width the caller must provide). *)
type fan_ctl = FCq | FCw of int
type fan_op = FCopy of fan_ctl * fan_ctl | FCtrl of fan_ctl * (int * Code.pauli) | FSign of fan_ctl

let fan_arm (what : string) (sites : (int * Code.pauli) list) (negative : bool) (ops : fan_op list) : int =
  let cells : (int, bool) Hashtbl.t = Hashtbl.create 16 in
  let width = ref 0 in
  let get = function
    | FCq -> true
    | FCw i ->
        width := max !width (i + 1);
        Option.value ~default:false (Hashtbl.find_opt cells i)
  in
  let got = ref [] and signs = ref 0 in
  List.iter
    (function
      | FCopy (_, FCq) -> mismatch "%s: a CNOT onto cq" what
      | FCopy (a, (FCw i as b)) ->
          if a = b then mismatch "%s: a CNOT from a cell onto itself" what;
          Hashtbl.replace cells i (get a <> get b)
      | FCtrl (a, site) ->
          if not (get a) then mismatch "%s: a controlled Pauli from a control that does not hold cq" what;
          got := site :: !got
      | FSign FCq -> incr signs
      | FSign _ -> mismatch "%s: the sign is not on cq" what)
    ops;
  Hashtbl.iter (fun i v -> if v then mismatch "%s: workspace cell %d is not returned to |0>" what i) cells;
  let got = List.sort compare !got in
  if List.length (List.sort_uniq compare (List.map fst got)) <> List.length got then
    mismatch "%s: a site is targeted twice" what;
  if got <> sites then mismatch "%s: the ladder is not the declared row" what;
  if !signs <> if negative then 1 else 0 then
    mismatch "%s: %d Z on cq for a %s row" what !signs (if negative then "negative" else "positive");
  !width

(* each checked fan helper's workspace width (the cells its arms use), for the callers' rule *)
let fan_used : (string, int) Hashtbl.t = Hashtbl.create 8

let check_dispatch (code : Code.block) (u : unit_) : int =
  (* a multi-code file's helper names its code (`...__<Code>`) *)
  let code = Expand_env.tagged_code code u.uname in
  let kind, port = dispatch_kind u.uname in
  let ladder = Expand_env.has_prefix Expand_env.ladder_prefix u.uname in
  let fan = Expand_env.has_prefix Expand_env.fan_prefix u.uname in
  let cover = Expand_env.has_prefix Expand_env.cover_prefix u.uname in
  let alts =
    match u.ubody with
    | Cases (Var "sel", alts) -> alts
    | _ -> mismatch "%s: a representative helper must be one case on its selector" u.uname
  in
  if List.map fst alts <> List.init code.Code.k Fun.id then
    mismatch "%s: the alternatives must be the representatives 0..%d, once each" u.uname (code.Code.k - 1);
  List.iter
    (fun (j, body) ->
      let what = Printf.sprintf "%s alternative %d" u.uname j in
      let sites, negative = declared_row code kind j in
      let ops =
        List.map (function Op o -> o | _ -> mismatch "%s: a non-operation" what) (Sysc_ir.items body)
      in
      if fan then begin
        (* a control: cq, or cw + a literal (read syntactically where it is written so; an arm has
         thousands of gates and a helper over a thousand arms) *)
        let ctl = function
          | QP (Var "cq") -> Some FCq
          | QP (Var "cw") -> Some (FCw 0)
          | (QP (Add (Var "cw", Lit c)) | QP (Add (Lit c, Var "cw"))) when c >= 0 -> Some (FCw c)
          | QP (Add (Var "dbase", Lit _)) | QP (Var "dbase") -> None
          | QP e -> (
              match Exact_forms.exact (fold e) with [ ("cw", 1) ], c when c >= 0 -> Some (FCw c) | _ -> None)
          | _ -> None
        in
        let letter = function
          | "CNOT" -> Code.PX
          | "CY" -> Code.PY
          | "CZ" -> Code.PZ
          | g -> mismatch "%s: gate %s is not a controlled Pauli" what g
        in
        let fops =
          List.map
            (fun o ->
              match o with
              | G2 (g, a, b) -> (
                  match (ctl a, if g = "CNOT" then ctl b else None) with
                  | Some ca, Some cb -> FCopy (ca, cb)
                  | Some ca, None -> FCtrl (ca, (block_offset ~port what b, letter g))
                  | None, _ -> mismatch "%s: unexpected %s" what (op_pretty o))
              | G1 ("Z", a) -> (
                  match ctl a with
                  | Some ca -> FSign ca
                  | None -> mismatch "%s: unexpected %s" what (op_pretty o))
              | o -> mismatch "%s: unexpected %s" what (op_pretty o))
            ops
        in
        let w = fan_arm what sites negative fops in
        Hashtbl.replace fan_used u.uname (max w (Option.value ~default:0 (Hashtbl.find_opt fan_used u.uname)))
      end
      else if cover then begin
        (* the layer that lays the block at `cw` over the row: its sites q_0 < q_1 < .., one CNOT
         between `cw + i` and `dbase + q_i`, the cover the control for an X row and the target for
         a Z row, and nothing else (`Expand_states.cover_helper`) *)
        let letter =
          match kind with
          | Qppm_ast.X -> Code.PX
          | Qppm_ast.Z -> Code.PZ
          | Qppm_ast.Y -> mismatch "%s: a covering layer of Y rows" what
        in
        if negative || List.exists (fun (_, p) -> p <> letter) sites then
          mismatch "%s: the row is not a positive product of its letter alone" what;
        let cell q =
          match q with
          | QP e -> (
              match Exact_forms.exact (fold e) with
              | [ ("cw", 1) ], c when c >= 0 -> c
              | _ -> mismatch "%s: `%s` is not cw + a covering qubit" what (pp e))
          | _ -> mismatch "%s: a covering qubit outside the ancilla register" what
        in
        let got =
          List.map
            (function
              | G2 ("CNOT", a, b) ->
                  if letter = Code.PX then (cell a, block_offset ~port:false what b)
                  else (cell b, block_offset ~port:false what a)
              | o -> mismatch "%s: unexpected %s" what (op_pretty o))
            ops
        in
        if List.sort compare got <> List.mapi (fun i (q, _) -> (i, q)) sites then
          mismatch "%s: the layer is not the declared row, covering qubit i on its i-th site" what
      end
      else if ladder then begin
        let letter = function
          | "CNOT" -> Code.PX
          | "CY" -> Code.PY
          | "CZ" -> Code.PZ
          | g -> mismatch "%s: gate %s is not a controlled Pauli" what g
        in
        let is_cq = function QP (Var "cq") -> true | _ -> false in
        let gates, rest = List.partition (function G2 _ -> true | _ -> false) ops in
        let got =
          List.map
            (function
              | G2 (g, c, t) when is_cq c -> (block_offset ~port what t, letter g)
              | o -> mismatch "%s: %s is not controlled by cq" what (op_pretty o))
            gates
        in
        let got = List.sort compare got in
        if List.length (List.sort_uniq compare (List.map fst got)) <> List.length got then
          mismatch "%s: a site is targeted twice" what;
        if got <> sites then mismatch "%s: the ladder is not the declared row" what;
        match rest with
        | [] -> if negative then mismatch "%s: the row is negative and no Z corrects the sign" what
        | [ G1 ("Z", c) ] when is_cq c ->
            if not negative then mismatch "%s: a Z on cq for a positive row" what
        | _ -> mismatch "%s: unexpected operations besides the ladder" what
      end
      else begin
        match ops with
        | [ Frame (_, fs) ] ->
            let ax = function Sys_ast.PaX -> Code.PX | Sys_ast.PaY -> Code.PY | Sys_ast.PaZ -> Code.PZ in
            let got = List.sort compare (List.map (fun (q, a) -> (block_offset ~port what q, ax a)) fs) in
            if got <> sites then mismatch "%s: the frame update is not the declared row" what
        | _ -> mismatch "%s: a frame alternative must be one frame update" what
      end)
    alts;
  List.length alts

(* The callers' rule of the fan helpers: a fan call's workspace argument `cw` is the base
   `rv_base_g` of a group g that this unit defines before the call, in scope at the call (a
   group defined in a loop body or an arm is fresh per trip and visible there only), of literal
   width at least the cells the helper's arms use (`fan_used`), and that nothing else in the
   unit touches: no operation on g's qubits and no index mentioning its base but the `cw`
   arguments of fan calls.  A defined group is fresh, so |0> (P4 requests it); each fan call
   returns it to |0> (the arm rule); so by induction it is |0> at every call.  Its
   disjointness from cq and the blocks is the allocation's (C5), as cq's is. *)
let check_fan_callers (u : unit_) : unit =
  if Expand_env.is_dispatch_helper u.uname then ()
  else
    let what = u.uname in
    let is_fan name = Expand_env.has_prefix Expand_env.fan_prefix name in
    (* the fan workspaces: the groups whose base a fan call passes as `cw` *)
    let bases : (string, string) Hashtbl.t = Hashtbl.create 8 in
    ignore
      (fold_prog
         (fun () -> function Def (g, _, GPhys) -> Hashtbl.replace bases (Expand_env.base_var g) g | _ -> ())
         () u.ubody);
    let fans : (string, unit) Hashtbl.t = Hashtbl.create 4 in
    ignore
      (fold_prog
         (fun () -> function
           | Call (name, [ _; _; _; cw ]) when is_fan name -> (
               match fold cw with
               | Var v when Hashtbl.mem bases v -> Hashtbl.replace fans (Hashtbl.find bases v) ()
               | cw ->
                   mismatch
                     "%s: the workspace `%s` of a call of %s is not the base of a group the unit defines" what
                     (pp cw) name)
           | Call (name, _) when is_fan name ->
               mismatch "%s: a call of %s without its four arguments" what name
           | _ -> ())
         () u.ubody);
    if Hashtbl.length fans > 0 then begin
      let named e =
        List.filter_map
          (fun v ->
            match Hashtbl.find_opt bases v with Some g when Hashtbl.mem fans g -> Some g | _ -> None)
          (expr_vars e)
      in
      let unnamed where e =
        match named e with
        | [] -> ()
        | g :: _ -> mismatch "%s: the fan workspace %s is named in %s" what g where
      in
      (* the place is printed only for a refusal: printing every operation of a unit for each of
       its indices takes 50 minutes on a large program (F56) *)
      let unnamed_at (where : unit -> string) e =
        match named e with
        | [] -> ()
        | g :: _ -> mismatch "%s: the fan workspace %s is named in %s" what g (where ())
      in
      let defined : (string, idx) Hashtbl.t = Hashtbl.create 8 in
      let rec go (p : prog) =
        match p with
        | Skip | IDef _ -> ()
        | Def (g, w, _) ->
            unnamed "a group width" w;
            Hashtbl.replace defined g w
        | Seq _ -> List.iter go (Sysc_ir.items p)
        | Op o ->
            List.iter
              (function
                | QG (g, _) when Hashtbl.mem fans g ->
                    mismatch "%s: an operation on the fan workspace %s: %s" what g (op_pretty o)
                | _ -> ())
              (op_qubits o);
            ignore
              (Unit_rewrites.map_idx_prog
                 (fun e ->
                   unnamed_at (fun () -> "`" ^ op_pretty o ^ "`") e;
                   e)
                 p)
        | For (_, lo, hi, b) ->
            unnamed "a loop bound" lo;
            unnamed "a loop bound" hi;
            scoped b
        | Guard (bs, b) ->
            ignore
              (Unit_rewrites.map_idx_prog
                 (fun e ->
                   unnamed "a guard" e;
                   e)
                 (Guard (bs, Skip)));
            scoped b
        | GuardNot (bs, b) ->
            ignore
              (Unit_rewrites.map_idx_prog
                 (fun e ->
                   unnamed "a guard" e;
                   e)
                 (GuardNot (bs, Skip)));
            scoped b
        | Cases (sel, arms) ->
            unnamed "a selector" sel;
            List.iter (fun (_, b) -> scoped b) arms
        | Call (name, [ sel; cq; dbase; cw ]) when is_fan name -> (
            List.iter (unnamed ("a call of " ^ name ^ " outside `cw`")) [ sel; cq; dbase ];
            let g = match fold cw with Var v -> Hashtbl.find bases v | _ -> assert false in
            let w =
              match Hashtbl.find_opt defined g with
              | Some w -> w
              | None ->
                  mismatch "%s: the workspace %s of a call of %s is not defined before it, in its scope" what
                    g name
            in
            let need =
              match Hashtbl.find_opt fan_used name with
              | Some n -> n
              | None -> mismatch "%s: the fan helper %s was not checked" what name
            in
            match fold w with
            | Lit n when n >= need -> ()
            | w ->
                mismatch "%s: the workspace %s of width %s is narrower than the %d cells %s uses" what g
                  (pp w) need name)
        | Call (name, args) -> List.iter (unnamed ("a call of " ^ name)) args
      and scoped b =
        let saved = Hashtbl.copy defined in
        go b;
        Hashtbl.reset defined;
        Hashtbl.iter (Hashtbl.replace defined) saved
      in
      go u.ubody
    end

let reset () = Hashtbl.reset fan_used
