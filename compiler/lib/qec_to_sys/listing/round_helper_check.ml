(* L1a: the round helpers of a listing. *)

open Gexpr
module S = Sys_ast
module M = Sysc_machine
open Listing_walk

let lit_diff = Exact_forms.lit_diff

(* L1a: round helpers *)

(* The listing operation as the template simulator reads it. *)
let ir_qubit (q : qubit) : Sysc_ir.qubit = if q.reg = "data" then Sysc_ir.QD q.index else Sysc_ir.QA q.index

(* The Pauli a gate applies to operand i (control: Z); 'O' when it is not a Pauli action. *)
let pauli_class (g : string) (i : int) : char =
  match (g, i) with
  | ("CNOT" | "CZ" | "CY"), 0 -> 'Z'
  | "CNOT", 1 -> 'X'
  | "CZ", 1 -> 'Z'
  | "CY", 1 -> 'Y'
  | _ -> 'O'

(* `local-rounds`: the operands of round helper [name]'s own patch extraction, read from the
   listing: an ancilla its body requested (and has not released), or `dbase + i`, i < the size
   of the helper's code, in its block register; and only when every check the helper measures
   is a face of one planar patch of its block (Expand_checks.local_round, from the declaration and
   the helper's phase).  L1 passes a gate between two such operands without a route; L2b reads
   the calls of every helper with such a gate. *)
let round_local ~(local_rounds : bool) (code : Code.block) (name : string) : qubit -> int option -> bool =
  let port = match Expand_env.round_helper_info name with Some k -> k.Expand_env.hport | None -> false in
  let own = Expand_env.helper_code code name in
  let size = own.Code.n in
  let local_rounds = local_rounds && Expand_checks.local_round code name in
  let block_reg = if port then "ancilla" else "data" in
  fun (q : qubit) (inst : int option) ->
    local_rounds
    && (inst <> None
       || q.reg = block_reg
          && match lit_diff q.index (Var "dbase") with Some i -> i >= 0 && i < size | None -> false)

let check_round ?(local_rounds = false) (m : M.t) (code : Code.block) (g : S.gadget) (body : S.prog) : int =
  let what = g.S.gname in
  (* the helper's register, code and phase are read from its name alone; the rows it must
     measure are the declared code's (`Code.phase_checks`), never P2's *)
  let port =
    match Expand_env.round_helper_info g.S.gname with
    | Some k -> k.Expand_env.hport
    | None -> refusal "%s: not a round helper" what
  in
  let stabs =
    Array.of_list
      (try Expand_env.helper_checks code g.S.gname
       with Failure msg | Invalid_argument msg -> refusal "%s: %s" what msg)
  in
  let n = Array.length stabs in
  (* `local-rounds`: a gate needs no route when both operands lie in this helper's own patch
     extraction (round_local) *)
  let local = round_local ~local_rounds code g.S.gname in
  (* each check is the operations on one requested ancilla *)
  let chunks : (int, qubit * S.op list) Hashtbl.t = Hashtbl.create ((2 * n) + 1) in
  (* per input qubit and Pauli, the checks that acted on it so far *)
  let seen : (string * char, int list) Hashtbl.t = Hashtbl.create 1024 in
  let before : (int * int, unit) Hashtbl.t = Hashtbl.create 1024 in
  (* `contact-rounds`: a variant's contacts, from ancilla[kbase + j] onto a site of the block, each before every
     operation of a check on its qubit; the rest is checked as the base round *)
  let contacts = Option.map snd (Hashtbl.find_opt Expand_env.contact_variants g.S.gname) in
  let touched : (string, unit) Hashtbl.t = Hashtbl.create 256 in
  let met = ref 0 in
  let is_contact (u : use) =
    contacts <> None
    &&
    match (u.ev.op.S.kind, u.operands) with
    | S.Gate2q _, [ ((k : qubit), None); _ ] -> k.reg = "ancilla" && lit_diff k.index (Var "kbase") <> None
    | _ -> false
  in
  walk_line ~local m what (flatten what body) (fun (u : use) ->
      if is_contact u then begin
        (match u.operands with
        | [ _; ((q : qubit), _) ] ->
            if Hashtbl.mem touched q.key then
              refusal "%s: a contact at %d ns comes after a check's operation on %s[%s]" what u.ev.at q.reg
                (pp q.index)
        | _ -> ());
        incr met
      end
      else begin
        List.iter (fun ((q : qubit), inst) -> if inst = None then Hashtbl.replace touched q.key ()) u.operands;
        let gate =
          match u.ev.op.S.kind with
          | S.Gate1q g | S.Gate2q g -> g
          | S.Measure _ -> "measure"
          | k -> refusal "%s: `%s` inside a round" what (S.opkind_pretty k)
        in
        let owner =
          match List.sort_uniq compare (List.filter_map snd u.operands) with
          | [ i ] -> i
          | _ -> refusal "%s: %s at %d ns must act on exactly one check ancilla" what gate u.ev.at
        in
        let anc = fst (List.find (fun (_, i) -> i = Some owner) u.operands) in
        let _, ops = Option.value ~default:(anc, []) (Hashtbl.find_opt chunks owner) in
        Hashtbl.replace chunks owner (anc, u.ev.op :: ops);
        List.iteri
          (fun i ((q : qubit), inst) ->
            if inst = None then begin
              let c = pauli_class gate i in
              if c = 'O' then
                refusal "%s: %s at %d ns acts on the input qubit %s[%s]" what gate u.ev.at q.reg (pp q.index);
              List.iter
                (fun c' ->
                  if c' <> c then
                    List.iter
                      (fun earlier -> if earlier <> owner then Hashtbl.replace before (earlier, owner) ())
                      (Option.value ~default:[] (Hashtbl.find_opt seen (q.key, c'))))
                [ 'X'; 'Y'; 'Z' ];
              let l = Option.value ~default:[] (Hashtbl.find_opt seen (q.key, c)) in
              if not (List.mem owner l) then Hashtbl.replace seen (q.key, c) (owner :: l)
            end)
          u.operands
      end);
  (match contacts with
  | Some cs when !met <> List.length cs ->
      refusal "%s: %d contacts in the listing for %d registered" what !met (List.length cs)
  | _ -> ());
  (* The timed round is the checks run one after another in some order exactly when the
     relation "an operation of A precedes a non-commuting operation of B on a shared qubit"
     has no cycle (operations of one Pauli on a qubit commute). *)
  let ids = Hashtbl.fold (fun i _ acc -> i :: acc) chunks [] in
  let indeg = Hashtbl.create 64 and succ = Hashtbl.create 64 in
  List.iter (fun i -> Hashtbl.replace indeg i 0) ids;
  Hashtbl.iter
    (fun (a, b) () ->
      Hashtbl.replace indeg b (1 + Hashtbl.find indeg b);
      Hashtbl.replace succ a (b :: Option.value ~default:[] (Hashtbl.find_opt succ a)))
    before;
  let ready = ref (List.filter (fun i -> Hashtbl.find indeg i = 0) ids) and done_ = ref 0 in
  while !ready <> [] do
    let i = List.hd !ready in
    ready := List.tl !ready;
    incr done_;
    List.iter
      (fun b ->
        let d = Hashtbl.find indeg b - 1 in
        Hashtbl.replace indeg b d;
        if d = 0 then ready := b :: !ready)
      (Option.value ~default:[] (Hashtbl.find_opt succ i))
  done;
  if !done_ <> List.length ids then
    refusal "%s: the checks' operations interleave in no order of the checks (non-commuting gates cross)" what;
  if List.length ids <> n then refusal "%s: %d checks emitted for %d declared" what (List.length ids) n;
  let written = Array.make n false in
  let block_reg = if port then "ancilla" else "data" in
  Hashtbl.iter
    (fun _ ((anc : qubit), ops) ->
      let ops = List.rev ops in
      let band = ref None in
      let ir =
        List.map
          (fun (o : S.op) ->
            let qs = List.map ir_qubit (site_qubits what o.S.sites) in
            match (o.S.kind, qs) with
            | S.Gate1q g, [ q ] -> Sysc_ir.G1 (g, q)
            | S.Gate2q g, [ a; b ] -> Sysc_ir.G2 (g, a, b)
            | S.Measure b, [ q ] -> (
                match o.S.writes with
                | [ ({ S.rreg = S.CSyn; _ } as w) ] when fold w.S.rlen = Lit 1 ->
                    if !band <> None then refusal "%s: a check ancilla is measured twice" what;
                    band := Some w.S.rbase;
                    Sysc_ir.Meas (b, q, Sysc_ir.BA (Sysc_ir.Syn, w.S.rbase, Lit 1))
                | _ -> refusal "%s: a check measurement must write exactly one syndrome bit" what)
            | _ -> refusal "%s: an operation of a check has the wrong operand count" what)
          ops
      in
      let j =
        match !band with
        | None -> refusal "%s: the check on ancilla[%s] is never measured" what (pp anc.index)
        | Some b -> (
            match lit_diff b (Var "cbase") with
            | Some j when j >= 0 && j < n -> j
            | _ -> refusal "%s: a check writes syndrome[%s], not a declared bit cbase + j" what (pp b))
      in
      if written.(j) then refusal "%s: syndrome bit %d is written by two checks" what j;
      written.(j) <- true;
      let h = stabs.(j) in
      let key _ (q : Sysc_ir.qubit) =
        match q with
        | Sysc_ir.QD e -> "d:data:" ^ Polynomial_forms.canon_key (fold e)
        | Sysc_ir.QA e ->
            if Polynomial_forms.canon_key (fold e) = Polynomial_forms.canon_key (fold anc.index) then "anc"
            else "d:ancilla:" ^ Polynomial_forms.canon_key (fold e)
        | _ -> assert false
      in
      let is_data k = String.length k > 2 && String.sub k 0 2 = "d:" in
      let label = Printf.sprintf "%s check %d (%s) in the listing" what j (Code.oper_pretty h) in
      try
        let sim = Fragment_simulation.simulate ~key ~is_data (List.map (fun o -> (o, [])) ir) in
        let out =
          match List.of_seq (Hashtbl.to_seq_values sim.Fragment_simulation.outs) with
          | [ o ] -> o
          | _ -> refusal "%s: not exactly one outcome" label
        in
        if List.length sim.Fragment_simulation.data <> List.length h.Code.sites then
          refusal "%s: the circuit touches %d input qubits, the row has weight %d" label
            (List.length sim.Fragment_simulation.data)
            (List.length h.Code.sites);
        let site i = "d:" ^ block_reg ^ ":" ^ Polynomial_forms.canon_key (fold (Add (Var "dbase", Lit i))) in
        Fragment_simulation.against ~what:label sim
          (List.map (fun (i, p) -> (site i, p)) h.Code.sites)
          h.Code.negative out
      with
      | Fragment_simulation.Mismatch msg -> refusal "%s" msg
      | Invalid_argument msg -> refusal "%s: %s" label msg)
    chunks;
  n
