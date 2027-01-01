(* Translation validation of the system-call judgement: export each unit's VSC as a
   Lean term of `FormalRV.Compile.SysPasses.Syscall.Prog`, with a theorem that the Lean
   checker `check` accepts it and ends with no live group.  With `Syscall.check_runs`
   and `check_unit_no_leak` this makes the discipline a theorem about the actual
   compiler output, not only a property of the OCaml checker.

   Each two-qubit gate names its licensing route: the most recent live route that
   covers both operands, found exactly as `Sysc_check.syscalls` finds it. *)

open Sysc_ir

(* Names become numbers: the kernel evaluates natural-number equality, not strings.
   The tables are printed into the module's documentation. *)
let ids : (string, int) Hashtbl.t = Hashtbl.create 256
let order : string list ref = ref []

let id (s : string) : int =
  match Hashtbl.find_opt ids s with
  | Some i -> i
  | None ->
      let i = Hashtbl.length ids in
      Hashtbl.replace ids s i;
      order := s :: !order;
      i

let str s = string_of_int (id s)

let qubit = function
  | QG (g, e) ->
      Printf.sprintf "(.grp %s %s)" (str ("group " ^ g)) (str ("element " ^ Gexpr.pp (Gexpr.fold e)))
  | q -> Printf.sprintf "(.data %s)" (str ("qubit " ^ Sysc_syscall.qubit_key q))

let qlist qs = "[" ^ String.concat ", " (List.map qubit qs) ^ "]"

(* The groups whose base a call passes (physical groups only). *)
let call_reads (kinds : (string * gkind) list) (args : Gexpr.idx list) : string list =
  List.sort_uniq compare
    (List.filter_map
       (fun v ->
         if Expand_env.is_base_var v then
           let g = Expand_env.group_of_base_var v in
           match List.assoc_opt g kinds with Some GPhys -> Some g | _ -> None
         else None)
       (List.concat_map expr_vars args))

let export_unit (u : unit_) : string =
  let kinds = Sysc_check.defs_of u.ubody in
  let buf = Buffer.create 4096 in
  (* The live routes, most recent first, as C4 tracks them. *)
  let routes : qubit list list ref = ref [] in
  let key = Sysc_syscall.qubit_key in
  let meets r qs = List.exists (fun q -> List.exists (fun q' -> key q = key q') qs) r in
  let touches r g = List.exists (fun q -> group_of q = Some g) r in
  let rec go (p : prog) : string =
    match p with
    | Skip | Def _ | IDef _ -> ".skip"
    | Seq _ ->
        (* A balanced tree of the block's statements: `seq` is associative for both
           the traces and the checker, and a balanced tree keeps the term shallow. *)
        let parts = List.map go (Sysc_ir.items p) in
        let rec balance = function
          | [] -> ".skip"
          | [ x ] -> x
          | xs ->
              let n = List.length xs / 2 in
              let l = List.filteri (fun i _ -> i < n) xs and r = List.filteri (fun i _ -> i >= n) xs in
              Printf.sprintf "(.seq %s %s)" (balance l) (balance r)
        in
        balance parts
    | For (_, _, _, b) ->
        let saved = !routes in
        routes := [];
        let b = go b in
        routes := [];
        ignore saved;
        Printf.sprintf "(.loop %s)" b
    | Guard (_, b) | GuardNot (_, b) ->
        routes := [];
        let b = go b in
        routes := [];
        Printf.sprintf "(.guard %s)" b
    | Cases (_, alts) ->
        let parts =
          List.map
            (fun (_, b) ->
              routes := [];
              let r = go b in
              routes := [];
              Printf.sprintf "(.guard %s)" r)
            alts
        in
        let rec balance = function
          | [] -> ".skip"
          | [ x ] -> x
          | xs ->
              let n = List.length xs / 2 in
              let l = List.filteri (fun i _ -> i < n) xs and r = List.filteri (fun i _ -> i >= n) xs in
              Printf.sprintf "(.seq %s %s)" (balance l) (balance r)
        in
        balance parts
    | Call (_, args) ->
        routes := [];
        Printf.sprintf "(.op (.call [%s]))"
          (String.concat ", " (List.map (fun g -> str ("group " ^ g)) (call_reads kinds args)))
    | Op o -> "(.op " ^ op o ^ ")"
  and op = function
    | Req g ->
        routes := List.filter (fun r -> not (touches r g)) !routes;
        "(.req " ^ str ("group " ^ g) ^ ")"
    | Rel g ->
        routes := List.filter (fun r -> not (touches r g)) !routes;
        "(.rel " ^ str ("group " ^ g) ^ ")"
    | Route qs ->
        routes := qs :: List.filter (fun r -> not (meets r qs)) !routes;
        "(.route " ^ qlist qs ^ ")"
    | G2 (_, a, b) ->
        let r =
          match List.find_opt (fun r -> meets r [ a ] && meets r [ b ]) !routes with
          | Some r -> r
          | None -> []
        in
        Printf.sprintf "(.gate2 %s %s %s)" (qubit a) (qubit b) (qlist r)
    | Magic (_, out, work) ->
        let w = match List.sort_uniq compare (List.filter_map group_of work) with [ w ] -> w | _ -> "" in
        routes := List.filter (fun r -> not (touches r w)) !routes;
        Printf.sprintf "(.magic %s %s)" (qlist out) (str ("group " ^ w))
    | Decode _ | Parity _ -> ".classical"
    | (G1 _ | Meas _ | Frame _ | Rotate _ | Premise _) as o -> "(.use " ^ qlist (op_qubits o) ^ ")"
    | ReqA _ | RelA _ -> invalid_arg "an allocated request in a VSC export"
  in
  Buffer.add_string buf (go u.ubody);
  Buffer.contents buf

let lean_ident s =
  String.map
    (fun c -> if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') then c else '_')
    s

(* A Lean module with one definition and one theorem per unit. *)
let export_file ~(module_doc : string) (units : unit_ list) : string =
  Hashtbl.reset ids;
  order := [];
  let body = Buffer.create 65536 in
  List.iter
    (fun u ->
      let uid = "unit_" ^ lean_ident u.uname in
      let term = export_unit u in
      Buffer.add_string body (Printf.sprintf "def %s : Prog :=\n  %s\n\n" uid term);
      Buffer.add_string body
        (Printf.sprintf
           "/-- `%s`: the system-call judgement accepts the emitted unit, and it releases every group. -/\n\
           \       theorem %s_wc : (check ⟨∅, ∅⟩ %s).map St.live = some ∅ := by decide +kernel\n\n"
           u.uname uid uid))
    units;
  let b = Buffer.create 65536 in
  Buffer.add_string b "import FormalRV.Compile.SysPasses.Syscall\n\n";
  Buffer.add_string b ("/-! " ^ module_doc ^ "\n\nNames (group names are unit-local):\n\n");
  List.iter
    (fun s -> Buffer.add_string b (Printf.sprintf "* %d: `%s`\n" (Hashtbl.find ids s) s))
    (List.rev !order);
  Buffer.add_string b "-/\n\nset_option maxRecDepth 100000\n\nopen FormalRV.Compile.SysPasses.Syscall\n\n";
  Buffer.add_buffer b body;
  Buffer.contents b
