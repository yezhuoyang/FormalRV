(* Specialisation by residue (`--opt split-residues`), a .qppm -> .qppm rewrite before lowering
   (FormalRV/Audit/CainXu2026/Resource/Reports/plan_2026_10_06_parallel_surgery/PLACEMENT_O6.md 7.1; owner
   decisions of 2026-10-07: placement chosen by the compiler, at-the-point specialisation in R1).

   A gadget whose body computes `e mod k` (k a literal) on its formals makes a choice by residue: CainXu's
   `cxMultiplyAdd` adds into the register `pBase + (wBase - pBase)·((m + pass) mod 2)`. When the residue of
   the arguments is known at a call site, the choice is a literal there. The pass makes that literal visible:
   - FACTS. A clone of gadget g carries facts on its formals: `x = v` (the call site passes the literal v) or
     `x ≡ r (mod k)`. Its formals are unchanged; its body is g's body with every `x = v` substituted and every
     `e mod k` reduced where the facts decide it (`e` read as a natural polynomial whose opaque subterms are
     atoms; a monomial whose coefficient is a multiple of k contributes nothing, every other one needs atoms
     of known residue). The clone's spec is g's (`Code_layout.pre_clone_origin`): its formals and its
     `requires` are g's, and the facts hold at every call that reaches it.
   - RELEVANCE. A formal is relevant to k when it occurs in the dividend of an `e mod k` in the body, or is
     passed (as part of an argument) to a relevant formal of a callee; a fixpoint over the call graph.
   - CALLS. A call `g(.., a, ..)` whose arguments for relevant formals have known facts (a literal, or a
     residue computed from the caller's facts) calls the clone of g for those facts; other calls stay.
   - LOOPS. `for v in [lo, hi): B` whose variable reaches a relevant formal of a callee, with lo of known
     residue, is unrolled by k IN ORDER: `for j < (hi - lo) / k: B[v := lo + k j]; ..; B[v := lo + k j + k - 1]`
     then the tail `for t < (hi - lo) mod k: B[v := lo + k ((hi - lo) / k) + t]`. Each copy's v has a known
     residue; the tail keeps calling the unspecialised gadgets. The trips run in the same order.
   CLONE BY VALUE (`--opt clone-by-value`, placement piece 2 and 3): a formal that reaches a data-qubit address
   is relevant too, and a call whose argument for it is a closed expression of the parameters (`pBase`,
   `pBase + (wBase - pBase)`, a literal) calls the copy for that expression, the formal substituted. A loop of at
   most 16 literal trips whose variable reaches such a formal is unrolled completely, so each call has a closed
   argument. Each copy's addresses are then expressions of the parameters that a layout can place.
   Soundness: unrolling a loop in order, substituting a formal by the literal every caller passes, and reducing
   `e mod k` by residues that hold at every call of the clone are identities of the program. A program with no
   `e mod k` on a formal comes back unchanged. *)
open Gexpr
open Qppm_ast

exception Refused of string

let enabled () = !(Optional_passes.split_residues.cell) || !(Optional_passes.clone_by_value.cell)
let value_mode () = !(Optional_passes.clone_by_value.cell)
let max_unroll = 16
(* budgets: a pass that copies and unrolls must not grow without bound on a paper program; beyond them it
   refuses by name (lesson of 2026-10-08: a first run reached 27 GB) *)
let budget name default = match Option.bind (Sys.getenv_opt name) int_of_string_opt with Some n -> n | None -> default
let max_copies () = budget "FORMALRV_SPLIT_MAX_COPIES" 256
let max_unrolled () = budget "FORMALRV_SPLIT_MAX_UNROLLED" 2048

type fact = Val of int | Res of int * int | Eq of Gexpr.expr
  (* x = v ; x ≡ r (mod k) ; x = a closed expression of the parameters *)
type facts = (string * fact) list                  (* sorted by name, one fact per formal *)

let max_modulus = 8

(* fold, or the expression as it is when folding overflows (`2^bits` at a specialised point) *)
let fold e = try Gexpr.fold e with Gexpr.Refused _ -> e

(* ── expressions ─────────────────────────────────────────────────────────── *)

(* residue of [e] modulo k under facts on variables; None when not decided *)
let rec residue_closed k e = residue [] k e
and residue (facts : (string * fact) list) k (e : expr) : int option =
  let ctx = new_poly_ctx () in
  match poly_of ctx (fun _ -> false) (fold e) with
  | None -> None
  | Some p ->
      let atom_res i = match Hashtbl.find ctx.terms i with
        | Lit n -> Some (n mod k)
        | Var v -> (match List.assoc_opt v facts with
            | Some (Val n) -> Some (n mod k)
            | Some (Res (k', r)) when k' mod k = 0 -> Some (r mod k)
            | Some (Eq e) -> residue_closed k e
            | _ -> None)
        | _ -> None in
      Mono.fold (fun mono c acc -> match acc with
          | None -> None
          | Some s ->
              let c = ((c mod k) + k) mod k in
              if c = 0 then Some s
              else
                let rs = List.map atom_res mono in
                if List.mem None rs then None
                else Some ((s + List.fold_left (fun a r -> a * Option.get r mod k) c rs) mod k))
        p (Some 0)

(* substitute literal facts and reduce decided residues *)
let rec simp (facts : facts) (e : expr) : expr =
  let s = simp facts in
  match e with
  | Lit _ -> e
  | Var v -> (match List.assoc_opt v facts with Some (Val n) -> Lit n | Some (Eq x) -> x | _ -> e)
  | Mod (a, b) ->
      let a' = s a and b' = s b in
      (match fold b' with
       | Lit k when k >= 2 && k <= max_modulus -> (match residue facts k a' with
           | Some r -> Lit r | None -> Mod (a', b'))
       | _ -> Mod (a', b'))
  | Add (a, b) -> Add (s a, s b) | Sub (a, b) -> Sub (s a, s b) | Mul (a, b) -> Mul (s a, s b)
  | Pow (a, b) -> Pow (s a, s b) | Div (a, b) -> Div (s a, s b)
  | Arr (n, a) -> Arr (n, s a) | TableMax (n, a) -> TableMax (n, s a)
  | IfLt (a, b, c, d) -> IfLt (s a, s b, s c, s d)
  | RecBand (a, b, c) -> RecBand (s a, s b, s c)
  | Sum (v, n, body) -> Sum (v, s n, simp (List.remove_assoc v facts) body)

let rec mentions v = function
  | Var x -> String.equal x v
  | Lit _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> mentions v a || mentions v b
  | Arr (_, a) | TableMax (_, a) -> mentions v a
  | IfLt (a, b, c, d) -> mentions v a || mentions v b || mentions v c || mentions v d
  | RecBand (a, b, c) -> mentions v a || mentions v b || mentions v c
  | Sum (w, n, b) -> mentions v n || (not (String.equal w v) && mentions v b)

(* the moduli under which a variable occurs in a dividend *)
let rec mod_sites v (e : expr) : int list =
  match e with
  | Mod (a, b) ->
      (match fold b with Lit k when k >= 2 && k <= max_modulus && mentions v a -> [ k ] | _ -> [])
      @ mod_sites v a @ mod_sites v b
  | Lit _ | Var _ -> []
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) -> mod_sites v a @ mod_sites v b
  | Arr (_, a) | TableMax (_, a) -> mod_sites v a
  | IfLt (a, b, c, d) -> mod_sites v a @ mod_sites v b @ mod_sites v c @ mod_sites v d
  | RecBand (a, b, c) -> mod_sites v a @ mod_sites v b @ mod_sites v c
  | Sum (w, n, b) -> mod_sites v n @ (if String.equal w v then [] else mod_sites v b)

(* the data-qubit address expressions of a body: a `q` factor, a gate operand, a measured qubit, an offset *)
let rec addr_exprs (b : ast) : expr list =
  let pf (f : pfactor) = if f.reg = Q then [ f.qubit ] else [] in
  match b with
  | Nop -> []
  | App (a, c) -> addr_exprs a @ addr_exprs c
  | ForRange (_, _, _, x) | ForRangeH (_, _, _, x) | ForRangeDown (_, _, x) | Cond (_, x) -> addr_exprs x
  | Ite (_, x, y) -> addr_exprs x @ addr_exprs y
  | Embed (off, x) -> off :: addr_exprs x
  | Call (_, _, MapShift e) -> [ e ]
  | Call (_, _, MapId) -> []
  | MeasP (fs, _) | FrameP fs | FrameC fs -> List.concat_map pf fs
  | PpmRot r -> List.concat_map pf r.paxis
  | Meas (q, _) -> [ q ]
  | Gate (GateX a) -> [ a ]
  | Gate (GateCX (a, c)) -> [ a; c ]
  | Gate (GateCCX (a, c, d)) -> [ a; c; d ]
  | ParityC _ | PrepMagic _ | Rot _ -> []

(* every expression of a body, in order *)
let exprs_of (b : ast) : expr list =
  let acc = ref [] in
  ignore (map_exprs (fun e -> acc := e :: !acc; e) b);
  List.rev !acc

let rec calls (b : ast) : (string * expr list) list =
  match b with
  | Call (nm, args, _) -> [ (nm, args) ]
  | App (a, c) -> calls a @ calls c
  | ForRange (_, _, _, x) | ForRangeH (_, _, _, x) | ForRangeDown (_, _, x) | Cond (_, x) | Embed (_, x) -> calls x
  | Ite (_, x, y) -> calls x @ calls y
  | _ -> []

(* ── relevance: (gadget, formal) -> moduli, a fixpoint over the call graph ────── *)
let relevance (file : qppm_file) : (string, (string * int list) list) Hashtbl.t =
  let rel = Hashtbl.create 32 in
  let get g = Option.value ~default:[] (Hashtbl.find_opt rel g) in
  let add g x ks =
    let cur = get g in
    let old = Option.value ~default:[] (List.assoc_opt x cur) in
    let nw = List.sort_uniq compare (old @ ks) in
    if nw <> old then (Hashtbl.replace rel g ((x, nw) :: List.remove_assoc x cur); true) else false in
  List.iter (fun g ->
      let es = exprs_of g.gbody in
      List.iter (fun x -> let ks = List.concat_map (mod_sites x) es in if ks <> [] then ignore (add g.gname x ks)) g.gparams;
      (* modulus 0 stands for "reaches a data-qubit address" (clone by value) *)
      if value_mode () then begin
        let ad = addr_exprs g.gbody in
        List.iter (fun x -> if List.exists (mentions x) ad then ignore (add g.gname x [ 0 ])) g.gparams
      end)
    file.gadgets;
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter (fun g ->
        List.iter (fun (callee, args) ->
            match List.find_opt (fun c -> c.gname = callee) file.gadgets with
            | None -> ()
            | Some c ->
                List.iteri (fun i y -> match List.assoc_opt y (get callee), List.nth_opt args i with
                    | Some ks, Some a ->
                        List.iter (fun x -> if mentions x a && add g.gname x ks then changed := true) g.gparams
                    | _ -> ()) c.gparams)
          (calls g.gbody)) file.gadgets
  done;
  rel

(* ── the rewrite ─────────────────────────────────────────────────────────── *)
let apply (file : qppm_file) : qppm_file * string list =
  let rel = relevance file in
  if Hashtbl.length rel = 0 then (file, [])
  else begin
    let log = ref [] in
    let say fmt = Printf.ksprintf (fun s -> log := s :: !log) fmt in
    let by_name = Hashtbl.create 64 in
    List.iter (fun g -> Hashtbl.replace by_name g.gname g) file.gadgets;
    let clones = Hashtbl.create 32 and order = ref [] and work = Queue.create () in
    let fresh = ref 0 and unrolled = ref 0 in
    let fact_name (x, f) = match f with
      | Val v -> Printf.sprintf "%s_v%d" x v
      | Res (k, r) -> Printf.sprintf "%s_r%dm%d" x r k
      | Eq e -> Printf.sprintf "%s_e%x" x (Hashtbl.hash (Gexpr.pp e) land 0xffffff) in
    let params = file.params in
    let rec closed = function
      | Var v -> List.mem v params
      | Lit _ -> true
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> closed a && closed b
      | Arr (_, a) | TableMax (_, a) -> closed a
      | IfLt (a, b, c, d) -> closed a && closed b && closed c && closed d
      | RecBand _ | Sum _ -> false in
    (* the facts a call establishes on the callee's relevant formals *)
    let call_facts (env : facts) callee args : facts =
      let relf = Option.value ~default:[] (Hashtbl.find_opt rel callee) in
      match Hashtbl.find_opt by_name callee with
      | None -> []
      | Some c ->
          List.sort compare (List.concat (List.mapi (fun i y -> match List.assoc_opt y relf, List.nth_opt args i with
              | Some ks, Some a ->
                  let a = fold (simp env a) in
                  (match a with
                   | Lit n -> [ (y, Val n) ]
                   | _ when List.mem 0 ks && closed a -> [ (y, Eq a) ]
                   | _ ->
                       (* the largest modulus among those decided *)
                       (match List.filter_map (fun k -> if k < 2 then None else Option.map (fun r -> (k, r)) (residue env k a)) (List.rev ks) with
                        | (k, r) :: _ -> [ (y, Res (k, r)) ]
                        | [] -> []))
              | _ -> []) c.gparams)) in
    let clone_of callee (fs : facts) =
      if fs = [] then callee
      else
        let key = (callee, fs) in
        match Hashtbl.find_opt clones key with
        | Some n -> n
        | None ->
            let base = Code_layout.origin_of_pre callee in
            if Hashtbl.length clones >= max_copies () then
              raise (Refused (Printf.sprintf "split-residues: more than %d copies (FORMALRV_SPLIT_MAX_COPIES); last asked: %s with %s"
                                (max_copies ()) callee (String.concat ", " (List.map fact_name fs))));
            let n = callee ^ "__" ^ String.concat "_" (List.map fact_name fs) in
            Hashtbl.replace clones key n;
            Code_layout.pre_clone_origin := (n, base) :: !Code_layout.pre_clone_origin;
            Code_layout.clone_origin := (n, base) :: !Code_layout.clone_origin;
            order := n :: !order;
            Queue.push (n, callee, fs) work;
            say "%s called with %s: copy %s" callee (String.concat ", " (List.map fact_name fs)) n;
            n in
    (* a body under facts: substitute, unroll loops that reach relevant formals, redirect calls *)
    let rec body (env : facts) (b : ast) : ast =
      match b with
      | Call (nm, args, m) ->
          let args = List.map (fun a -> fold (simp env a)) args in
          Call (clone_of nm (call_facts env nm args), args, m)
      | App (a, c) -> App (body env a, body env c)
      | ForRange (v, lo, hi, x) ->
          let env' = List.remove_assoc v env in
          let lo = fold (simp env lo) and hi = fold (simp env hi) in
          (* the moduli under which v reaches a relevant formal of a call in the body *)
          let ks = List.sort_uniq compare (List.concat_map (fun (callee, args) ->
              let relf = Option.value ~default:[] (Hashtbl.find_opt rel callee) in
              match Hashtbl.find_opt by_name callee with
              | None -> []
              | Some c -> List.concat (List.mapi (fun i y -> match List.assoc_opt y relf, List.nth_opt args i with
                  | Some ks, Some a when mentions v a -> ks | _ -> []) c.gparams)) (calls x)) in
          let k = List.fold_left max 0 ks in
          let trips = match lo, hi with Lit a, Lit b -> Some (b - a) | _ -> None in
          if List.mem 0 ks && (match trips with Some t -> t >= 0 && t <= max_unroll | None -> false) then begin
            (* a short literal loop reaching an address: unrolled completely, in order *)
            let a = match lo with Lit a -> a | _ -> 0 in
            unrolled := !unrolled + Option.get trips;
            if !unrolled > max_unrolled () then
              raise (Refused (Printf.sprintf "split-residues: more than %d unrolled trips (FORMALRV_SPLIT_MAX_UNROLLED), at the loop over %s"
                                (max_unrolled ()) v));
            say "loop over %s unrolled completely (%d trips; its variable reaches an address)" v (Option.get trips);
            seq_all (List.init (Option.get trips) (fun t -> body env' (subst_body v (Lit (a + t)) x)))
          end
          else if k < 2 || residue env' k lo = None then ForRange (v, lo, hi, body env' x)
          else begin
            incr fresh;
            let j = Printf.sprintf "%s__u%d" v !fresh and t = Printf.sprintf "%s__t%d" v !fresh in
            let span = fold (Sub (hi, lo)) in
            let copies = List.init k (fun s ->
                body env' (subst_body v (fold (Add (lo, Add (Mul (Lit k, Var j), Lit s)))) x)) in
            let tail = ForRange (t, Lit 0, fold (Mod (span, Lit k)),
                                 body env' (subst_body v (fold (Add (lo, Add (Mul (Lit k, Div (span, Lit k)), Var t)))) x)) in
            say "loop over %s unrolled by %d in order (its variable reaches a residue choice)" v k;
            App (ForRange (j, Lit 0, fold (Div (span, Lit k)), seq_all copies), tail)
          end
      | ForRangeH (v, lo, hi, x) -> ForRangeH (v, fold (simp env lo), fold (simp env hi), body (List.remove_assoc v env) x)
      | ForRangeDown (v, hi, x) -> ForRangeDown (v, fold (simp env hi), body (List.remove_assoc v env) x)
      | Ite (p, x, y) -> map_exprs (fun e -> fold (simp env e)) (Ite (p, Nop, Nop)) |> (function
          | Ite (p', _, _) -> Ite (p', body env x, body env y) | other -> other)
      | Cond (c, x) -> (match map_exprs (fun e -> fold (simp env e)) (Cond (c, Nop)) with
          | Cond (c', _) -> Cond (c', body env x) | other -> other)
      | Embed (off, x) -> Embed (fold (simp env off), body env x)
      | leaf -> map_exprs (fun e -> fold (simp env e)) leaf
    and subst_body v e x = map_exprs (fun a -> fold (subst_idx [ (v, e) ] a)) x in
    let gadgets = List.map (fun g -> { g with gbody = body [] g.gbody }) file.gadgets in
    let prog_body = Option.map (body []) file.prog_body in
    let made = ref [] in
    while not (Queue.is_empty work) do
      let n, src, fs = Queue.pop work in
      let g = Hashtbl.find by_name src in
      made := { g with gname = n; gbody = body fs g.gbody } :: !made
    done;
    let made = List.rev !made in
    let file' = { file with gadgets = gadgets @ made; prog_body } in
    (file', List.rev !log)
  end
