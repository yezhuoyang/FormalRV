(* Specialisation by residue (`--opt split-residues`), a .qppm -> .qppm rewrite before lowering
   (placement chosen by the compiler, at-the-point specialisation in R1).

   A gadget whose body computes `e mod k` (k a literal) on its formals makes a choice by residue: CainXu's
   `cxMultiplyAdd` adds into the register `pBase + (wBase - pBase)·((m + pass) mod 2)`. When the residue of
   the arguments is known at a call site, the choice is a literal there. The pass makes that literal visible:
   - facts. A clone of gadget g carries facts on its formals: `x = v` (the call site passes the literal v) or
     `x ≡ r (mod k)`. Its formals are unchanged; its body is g's body with every `x = v` substituted and every
     `e mod k` reduced where the facts decide it (`e` read as a natural polynomial whose opaque subterms are
     atoms; a monomial whose coefficient is a multiple of k contributes nothing, every other one needs atoms
     of known residue). The clone's spec is g's (`Code_layout.pre_clone_origin`): its formals and its
     `requires` are g's, and the facts hold at every call that reaches it.
   - relevance. A formal is relevant to k when it occurs in the dividend of an `e mod k` in the body, or is
     passed (as part of an argument) to a relevant formal of a callee; a fixpoint over the call graph.
   - calls. A call `g(.., a, ..)` whose arguments for relevant formals have known facts (a literal, or a
     residue computed from the caller's facts) calls the clone of g for those facts; other calls stay.
   - loops. `for v in [lo, hi): B` whose variable reaches a relevant formal of a callee, with lo of known
     residue, is unrolled by k in order: `for j < (hi - lo) / k: B[v := lo + k j]; ..; B[v := lo + k j + k - 1]`
     then the tail `for t < (hi - lo) mod k: B[v := lo + k ((hi - lo) / k) + t]`. Each copy's v has a known
     residue; the tail keeps calling the unspecialised gadgets. The trips run in the same order.
   Clone by value (`--opt clone-by-value`, placement piece 2 and 3): a formal that reaches a data-qubit address
   is relevant too, and a call whose argument for it is a closed expression of the parameters (`pBase`,
   `pBase + (wBase - pBase)`, a literal) calls the copy for that expression, the formal substituted. A loop of at
   most 16 literal trips whose variable reaches such a formal is unrolled completely, so each call has a closed
   argument. Bounds of caller loops whose variables reach an address-relevant formal are relevant too.
   Each copy's addresses are then expressions of the parameters that a layout can place.
   Window copies (`--opt window-copies`, with `prepare_qec --point FILE`; CainXu variant A, the surgery-windows
   pass's literal contexts): a formal that reaches the data address of a window product (one data factor of letter
   Z or X, Surgery_windows.window_letters, ancillas beside it) inside a loop, or the bounds of such a loop, is
   relevant too, through calls as above. A call whose arguments for such formals take literal values at the parameter point calls a copy for those
   values, when the census (Surgery_windows.census, products in complete orbit sets) finds whole-orbit windows
   in that context; otherwise the call stays. A loop of at most 16 literal trips whose variable reaches such a
   formal is unrolled completely, an ascending loop or a descending one (`for v descending from hi`), each in
   its own order. The copy's values hold only at the point, so each is pinned: the copy carries
   `requires x = v` for every value it was made for (`pins`; `attach_pins` writes them on the lowered copies),
   which the staged compiler assumes and check_qec_requires evaluates at the point.
   Soundness: unrolling a loop in order, substituting a formal by the literal every caller passes, and reducing
   `e mod k` by residues that hold at every call of the clone are identities of the program. A window copy is the
   same identity under its pins. A program with no `e mod k` on a formal comes back unchanged. *)
open Gexpr
open Qppm_ast

exception Refused of string

let enabled () =
  !(Optional_passes.split_residues.cell)
  || !(Optional_passes.clone_by_value.cell)
  || !(Optional_passes.clone_fan_widths.cell)
  || !(Optional_passes.window_copies.cell)

let value_mode () = !(Optional_passes.clone_by_value.cell) || !(Optional_passes.clone_fan_widths.cell)
let window_mode () = !(Optional_passes.window_copies.cell)

(* window copies: the parameter point they are made at, the orbits of the data code (its declared symmetry), and
   the pins made: copy name -> (formal, value) *)
let point : (string * int) list ref = ref []
let orbits : Surgery_windows.orbits option ref = ref None
let pins : (string * (string * int) list) list ref = ref [] (* per copy: the union over every call of it *)

let add_pins n vs =
  let old = Option.value ~default:[] (List.assoc_opt n !pins) in
  pins := (n, List.sort_uniq compare (old @ vs)) :: List.remove_assoc n !pins

let window_k =
  -1 (* the relevance mark of a formal that reaches a window product's address or its loop's bounds *)

let max_unroll = 16

(* budgets: a pass that copies and unrolls must not grow without bound on a paper program; beyond them it
   refuses by name (without them a run reaches 27 GB) *)
let budget name default =
  match Option.bind (Sys.getenv_opt name) int_of_string_opt with Some n -> n | None -> default

let max_copies () = budget "FORMALRV_SPLIT_MAX_COPIES" 256
let max_unrolled () = budget "FORMALRV_SPLIT_MAX_UNROLLED" 2048

type fact = Val of int | Res of int * int | Eq of Gexpr.expr
(* x = v ; x ≡ r (mod k) ; x = a closed expression of the parameters *)

type facts = (string * fact) list (* sorted by name, one fact per formal *)

let max_modulus = 8

(* the least common multiple of the moduli (>= 2) of [ks], when at most [max_common]; else the largest *)
let max_common = 24

let common_modulus (ks : int list) : int =
  let rec gcd a b = if b = 0 then a else gcd b (a mod b) in
  let ms = List.filter (fun k -> k >= 2) ks in
  let l = List.fold_left (fun l k -> if l > max_common then l else l / gcd l k * k) 1 ms in
  if ms = [] then List.fold_left max 0 ks else if l <= max_common then l else List.fold_left max 0 ms

(* fold, or the expression as it is when folding overflows (`2^bits` at a specialised point) *)
let fold e = try Gexpr.fold e with Gexpr.Refused _ -> e

(* Expressions *)

(* the literal ranges [lo, hi] of the loops around the body being rewritten *)
let loop_ranges : (string * (int * int)) list ref = ref []

(* [b <= a] at every trip of [loop_ranges]: then `a - b` does not truncate *)
let untruncated a b =
  let ranges = List.map (fun (v, (lo, hi)) -> (v, (Lit lo, Lit (hi + 1)))) !loop_ranges in
  match
    ( (try Code_layout.interval ranges a with Gexpr.Refused _ -> None),
      try Code_layout.interval ranges b with Gexpr.Refused _ -> None )
  with
  | Some (alo, _), Some (_, bhi) -> bhi <= alo
  | _ -> false

(* residue of [e] modulo k under facts on variables; None when not decided.  A difference that does not
   truncate over the loops around it is the difference of the residues (the GCD's descending group
   `134 - (2u + s + 2)` of a loop unrolled by 2) *)
let rec residue_closed k e = residue [] k e

and residue (facts : (string * fact) list) k (e : expr) : int option =
  let ctx = new_poly_ctx () in
  match poly_of ctx (fun _ -> false) (fold e) with
  | None -> None
  | Some p ->
      let atom_res i =
        match Hashtbl.find ctx.terms i with
        | Lit n -> Some (n mod k)
        | Var v -> (
            match List.assoc_opt v facts with
            | Some (Val n) -> Some (n mod k)
            | Some (Res (k', r)) when k' mod k = 0 -> Some (r mod k)
            | Some (Eq e) -> residue_closed k e
            | _ -> None)
        | Sub (a, b) when untruncated a b -> (
            match (residue facts k a, residue facts k b) with
            | Some ra, Some rb -> Some ((((ra - rb) mod k) + k) mod k)
            | _ -> None)
        | _ -> None
      in
      Mono.fold
        (fun mono c acc ->
          match acc with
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
  | Var v -> ( match List.assoc_opt v facts with Some (Val n) -> Lit n | Some (Eq x) -> x | _ -> e)
  | Mod (a, b) -> (
      let a' = s a and b' = s b in
      match fold b' with
      | Lit k when k >= 2 && k <= max_modulus -> (
          match residue facts k a' with Some r -> Lit r | None -> Mod (a', b'))
      | _ -> Mod (a', b'))
  | Add (a, b) -> Add (s a, s b)
  | Sub (a, b) -> Sub (s a, s b)
  | Mul (a, b) -> Mul (s a, s b)
  | Pow (a, b) -> Pow (s a, s b)
  | Div (a, b) -> Div (s a, s b)
  | Arr (n, a) -> Arr (n, s a)
  | TableMax (n, a) -> TableMax (n, s a)
  | IfLt (a, b, c, d) -> IfLt (s a, s b, s c, s d)
  | RecBand (a, b, c) -> RecBand (s a, s b, s c)
  | Sum (v, n, body) -> Sum (v, s n, simp (List.remove_assoc v facts) body)

(* substitute and fold; an expression the substitution makes overflow (a literal 2^2086 in a copy made at the
   paper point) keeps its formals: the facts hold at every call of the copy, so it is the same value *)
let sfold (facts : facts) (e : expr) : expr =
  let e' = simp facts e in
  match Gexpr.fold e' with r -> r | exception Gexpr.Refused _ -> e

let rec mentions v = function
  | Var x -> String.equal x v
  | Lit _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      mentions v a || mentions v b
  | Arr (_, a) | TableMax (_, a) -> mentions v a
  | IfLt (a, b, c, d) -> mentions v a || mentions v b || mentions v c || mentions v d
  | RecBand (a, b, c) -> mentions v a || mentions v b || mentions v c
  | Sum (w, n, b) -> mentions v n || ((not (String.equal w v)) && mentions v b)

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
  | Sum (w, n, b) -> mod_sites v n @ if String.equal w v then [] else mod_sites v b

(* the data-qubit address expressions of a body: a `q` factor, a gate operand, a measured qubit, an offset *)
let rec addr_exprs (b : ast) : expr list =
  let pf (f : pfactor) = if f.reg = Q then [ f.qubit ] else [] in
  match b with
  | Nop -> []
  | App (a, c) -> addr_exprs a @ addr_exprs c
  | ForRange (_, _, _, x) | ForRangeH (_, _, _, x) | ForRangeDown (_, _, x) | Cond (_, x) | CondNot (_, x) ->
      addr_exprs x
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

(* the expressions of a body that reach a window product inside a loop: its data address and the bounds of every
   loop around it (a measurement with exactly one data factor, of a letter in Surgery_windows.window_letters; the
   others ancillas) *)
let window_sites (b : ast) : expr list =
  let out = ref [] in
  (* a window product with one data factor directly in this body (not in a nested loop) *)
  let rec has_candidate b =
    match b with
    | MeasP (fs, _) -> (
        match List.filter (fun (f : pfactor) -> f.reg = Q) fs with
        | [ f ] -> List.mem f.kind Surgery_windows.window_letters
        | _ -> false)
    | App (x, y) | Ite (_, x, y) -> has_candidate x || has_candidate y
    | Cond (_, x) | CondNot (_, x) | Embed (_, x) -> has_candidate x
    | _ -> false
  in
  (* in a loop around such a product, every data address of the loop's body counts too: the surgery-windows pass
     splits the loop by its statements only when it can tell every operand of a trip from every other's *)
  let rec go bounds inloop b =
    match b with
    | MeasP (fs, _) -> (
        match List.filter (fun (f : pfactor) -> f.reg = Q) fs with
        | [ f ] when List.mem f.kind Surgery_windows.window_letters && inloop ->
            out := (f.qubit :: bounds) @ !out
        | _ -> ())
    | App (x, y) | Ite (_, x, y) ->
        go bounds inloop x;
        go bounds inloop y
    | ForRange (_, lo, hi, x) | ForRangeH (_, lo, hi, x) ->
        if has_candidate x then out := (lo :: hi :: addr_exprs x) @ !out;
        go (lo :: hi :: bounds) true x
    | ForRangeDown (_, hi, x) ->
        if has_candidate x then out := (hi :: addr_exprs x) @ !out;
        go (hi :: bounds) true x
    | Cond (_, x) | CondNot (_, x) -> go bounds inloop x
    | Embed (off, x) -> go (off :: bounds) inloop x
    | _ -> ()
  in
  go [] false b;
  !out

(* every expression of a body, in order *)
let exprs_of (b : ast) : expr list =
  let acc = ref [] in
  ignore
    (map_exprs
       (fun e ->
         acc := e :: !acc;
         e)
       b);
  List.rev !acc

let rec calls (b : ast) : (string * expr list) list =
  match b with
  | Call (nm, args, _) -> [ (nm, args) ]
  | App (a, c) -> calls a @ calls c
  | ForRange (_, _, _, x)
  | ForRangeH (_, _, _, x)
  | ForRangeDown (_, _, x)
  | Cond (_, x)
  | CondNot (_, x)
  | Embed (_, x) ->
      calls x
  | Ite (_, x, y) -> calls x @ calls y
  | _ -> []

(* `clone-fan-widths`: the bounds of the fan-outs of a body, `for v in [lo, hi): if p: <one CX>`, which is what
   `fuse-fanout` fuses.  A fan-out of literal width is a family merge of literal size, which the scheduler can place
   as one item (its cat `seam-layer`, its trips `seam-rounds`). *)
let rec fan_bounds (b : ast) : expr list =
  match b with
  | ForRange (v, lo, hi, Ite (_, body, Nop)) when Fused_fanout.fanout_target v body <> None -> [ lo; hi ]
  | App (x, y) | Ite (_, x, y) -> fan_bounds x @ fan_bounds y
  | ForRange (_, _, _, x)
  | ForRangeH (_, _, _, x)
  | ForRangeDown (_, _, x)
  | Cond (_, x)
  | CondNot (_, x)
  | Embed (_, x) ->
      fan_bounds x
  | _ -> []

(* Relevance: (gadget, formal) -> moduli, a fixpoint over the call graph *)
let relevance (file : qppm_file) : (string, (string * int list) list) Hashtbl.t =
  let rel = Hashtbl.create 32 in
  let get g = Option.value ~default:[] (Hashtbl.find_opt rel g) in
  let add g x ks =
    let cur = get g in
    let old = Option.value ~default:[] (List.assoc_opt x cur) in
    let nw = List.sort_uniq compare (old @ ks) in
    if nw <> old then (
      Hashtbl.replace rel g ((x, nw) :: List.remove_assoc x cur);
      true)
    else false
  in
  List.iter
    (fun g ->
      let es = exprs_of g.gbody in
      List.iter
        (fun x ->
          let ks = List.concat_map (mod_sites x) es in
          if ks <> [] then ignore (add g.gname x ks))
        g.gparams;
      (* modulus 0 stands for "reaches a data-qubit address" (clone by value) *)
      if !(Optional_passes.clone_by_value.cell) then begin
        let ad = addr_exprs g.gbody in
        List.iter (fun x -> if List.exists (mentions x) ad then ignore (add g.gname x [ 0 ])) g.gparams
      end;
      if !(Optional_passes.clone_fan_widths.cell) then begin
        let ws = fan_bounds g.gbody in
        List.iter (fun x -> if List.exists (mentions x) ws then ignore (add g.gname x [ 0 ])) g.gparams
      end;
      if window_mode () then begin
        let ws = window_sites g.gbody in
        List.iter (fun x -> if List.exists (mentions x) ws then ignore (add g.gname x [ window_k ])) g.gparams
      end)
    file.gadgets;
  let changed = ref true in
  (* An argument for an address- or window-relevant formal that mentions a loop variable of the caller makes
     that loop's bounds relevant in the same mode (closed arguments may then specialize those bounds). *)
  let rec window_loops g loops (b : ast) =
    match b with
    | Call (callee, args, _) -> (
        match List.find_opt (fun c -> c.gname = callee) file.gadgets with
        | None -> ()
        | Some c ->
            List.iteri
              (fun i y ->
                match (List.assoc_opt y (get callee), List.nth_opt args i) with
                | Some ks, Some a ->
                    let marks =
                      List.filter (fun k -> (k = 0 && value_mode ()) || (k = window_k && window_mode ())) ks
                    in
                    if marks <> [] then
                      List.iter
                        (fun (v, bounds) ->
                          if mentions v a then
                            List.iter
                              (fun x ->
                                if List.exists (mentions x) bounds && add g.gname x marks then changed := true)
                              g.gparams)
                        loops
                | _ -> ())
              c.gparams)
    | App (x, y) | Ite (_, x, y) ->
        window_loops g loops x;
        window_loops g loops y
    | ForRange (v, lo, hi, x) | ForRangeH (v, lo, hi, x) -> window_loops g ((v, [ lo; hi ]) :: loops) x
    | ForRangeDown (v, hi, x) -> window_loops g ((v, [ hi ]) :: loops) x
    | Cond (_, x) | CondNot (_, x) | Embed (_, x) -> window_loops g loops x
    | _ -> ()
  in
  while !changed do
    changed := false;
    List.iter
      (fun g ->
        List.iter
          (fun (callee, args) ->
            match List.find_opt (fun c -> c.gname = callee) file.gadgets with
            | None -> ()
            | Some c ->
                List.iteri
                  (fun i y ->
                    match (List.assoc_opt y (get callee), List.nth_opt args i) with
                    | Some ks, Some a ->
                        List.iter
                          (fun x -> if mentions x a && add g.gname x ks then changed := true)
                          g.gparams
                    | _ -> ())
                  c.gparams)
          (calls g.gbody);
        if value_mode () || window_mode () then window_loops g [] g.gbody)
      file.gadgets
  done;
  rel

(* The rewrite *)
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
    let fact_name (x, f) =
      match f with
      | Val v -> Printf.sprintf "%s_v%d" x v
      | Res (k, r) -> Printf.sprintf "%s_r%dm%d" x r k
      (* a conditional (`min` of the source) is named through its index image *)
      | Eq e -> Printf.sprintf "%s_e%x" x (Hashtbl.hash (Gexpr.pp (Gexpr.of_gexpr e)) land 0xffffff)
    in
    let params = file.params in
    let rec closed = function
      | Var v -> List.mem v params
      | Lit _ -> true
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> closed a && closed b
      | Arr (_, a) | TableMax (_, a) -> closed a
      | IfLt (a, b, c, d) -> closed a && closed b && closed c && closed d
      | RecBand _ | Sum _ -> false
    in
    (* the facts a call establishes on the callee's relevant formals *)
    (* the formals of the body being rewritten: an argument naming one is not a parameter of the program, whatever
       its name (CainXu's gadgets name their formals after the parameters they are passed) *)
    let current_formals = ref [] and bound = ref [] in
    let closed_here a = closed a && not (List.exists (fun x -> mentions x a) (!current_formals @ !bound)) in
    let under v f =
      let saved = !bound in
      bound := v :: saved;
      Fun.protect ~finally:(fun () -> bound := saved) f
    in
    (* [f] with [v] in [lo, hi) among the loop ranges, when both are numbers *)
    let within v lo hi f =
      match (fold lo, fold hi) with
      | Lit a, Lit h when h > a ->
          let saved = !loop_ranges in
          loop_ranges := (v, (a, h - 1)) :: List.remove_assoc v saved;
          Fun.protect ~finally:(fun () -> loop_ranges := saved) f
      | _ -> f ()
    in
    let call_facts (env : facts) callee args : facts =
      let relf = Option.value ~default:[] (Hashtbl.find_opt rel callee) in
      match Hashtbl.find_opt by_name callee with
      | None -> []
      | Some c ->
          List.sort compare
            (List.concat
               (List.mapi
                  (fun i y ->
                    match (List.assoc_opt y relf, List.nth_opt args i) with
                    | Some ks, Some a -> (
                        let a = fold (simp env a) in
                        let at_point =
                          if List.mem window_k ks && closed_here a then
                            fold (subst_idx (List.map (fun (x, n) -> (x, Lit n)) !point) a)
                          else a
                        in
                        match (a, at_point) with
                        | Lit n, _ -> [ (y, Val n) ]
                        | _, Lit n -> [ (y, Val n) ]
                        | _ when List.mem 0 ks && closed_here a -> [ (y, Eq a) ]
                        | _ -> (
                            (* the residue modulo every modulus at once (their least common multiple) when it is
                          decided, else the largest modulus among those decided *)
                            let l = common_modulus ks in
                            match if l >= 2 then Option.map (fun r -> (l, r)) (residue env l a) else None with
                            | Some (l, r) -> [ (y, Res (l, r)) ]
                            | None -> (
                                match
                                  List.filter_map
                                    (fun k ->
                                      if k < 2 then None else Option.map (fun r -> (k, r)) (residue env k a))
                                    (List.rev ks)
                                with
                                | (k, r) :: _ -> [ (y, Res (k, r)) ]
                                | [] -> [])))
                    | _ -> [])
                  c.gparams))
    in
    (* window copies: a value of a window-relevant formal that holds only at the point is kept when the census
       finds whole-orbit windows under the copy's literal values; the copy is pinned to them *)
    let point_values callee (args : expr list) (fs : facts) : (string * int) list =
      match Hashtbl.find_opt by_name callee with
      | None -> []
      | Some c ->
          List.filter_map
            (fun (y, f) ->
              match
                ( f,
                  List.nth_opt args
                    (let rec ix i = function [] -> -1 | z :: r -> if z = y then i else ix (i + 1) r in
                     ix 0 c.gparams) )
              with
              | Val n, Some a when match fold a with Lit _ -> false | _ -> true -> Some (y, n)
              | _ -> None)
            fs
    in
    let window_gate callee (fs : facts) : bool =
      match !orbits with
      | None -> false
      | Some o ->
          let literal = List.filter_map (fun (y, f) -> match f with Val n -> Some (y, n) | _ -> None) fs in
          let c =
            Surgery_windows.census ~complete:true ~only:Surgery_windows.window_letters ~globals:!point o file
              callee literal
          in
          (* a context the census resolves completely without a window gets no copy; an undecided one does, so
             that the values reach the adder below a long loop the census does not walk *)
          c.in_windows > 0 || c.unresolved > 0
    in
    let window_facts (env : facts) callee (args : expr list) : facts * (string * int) list =
      let args = List.map (fun a -> fold (simp env a)) args in
      let fs = call_facts env callee args in
      let pv = point_values callee args fs in
      if pv = [] then (fs, [])
      else if window_gate (Code_layout.origin_of_pre callee) fs then (fs, pv)
      else (List.filter (fun (y, _) -> not (List.mem_assoc y pv)) fs, [])
    in
    let clone_of ?(pinned = []) callee (fs : facts) =
      if fs = [] then callee
      else
        let key = (callee, fs) in
        match Hashtbl.find_opt clones key with
        | Some n ->
            if pinned <> [] then add_pins n pinned;
            n
        | None ->
            let base = Code_layout.origin_of_pre callee in
            if Hashtbl.length clones >= max_copies () then
              raise
                (Refused
                   (Printf.sprintf
                      "split-residues: more than %d copies (FORMALRV_SPLIT_MAX_COPIES); last asked: %s with \
                       %s"
                      (max_copies ()) callee
                      (String.concat ", " (List.map fact_name fs))));
            let n = callee ^ "__" ^ String.concat "_" (List.map fact_name fs) in
            Hashtbl.replace clones key n;
            Code_layout.pre_clone_origin := (n, base) :: !Code_layout.pre_clone_origin;
            Code_layout.clone_origin := (n, base) :: !Code_layout.clone_origin;
            order := n :: !order;
            Queue.push (n, callee, fs) work;
            if pinned <> [] then add_pins n pinned;
            say "%s called with %s: copy %s%s" callee
              (String.concat ", " (List.map fact_name fs))
              n
              (if pinned = [] then ""
               else
                 Printf.sprintf " (pinned at the point: %s)"
                   (String.concat ", " (List.map (fun (x, v) -> Printf.sprintf "%s = %d" x v) pinned)));
            n
    in
    (* the moduli under which a loop variable reaches a relevant formal of a call in the loop's body *)
    let reaches v (x : ast) : int list =
      List.sort_uniq compare
        (List.concat_map
           (fun (callee, args) ->
             let relf = Option.value ~default:[] (Hashtbl.find_opt rel callee) in
             match Hashtbl.find_opt by_name callee with
             | None -> []
             | Some c ->
                 List.concat
                   (List.mapi
                      (fun i y ->
                        match (List.assoc_opt y relf, List.nth_opt args i) with
                        | Some ks, Some a when mentions v a -> ks
                        | _ -> [])
                      c.gparams))
           (calls x))
    in
    let decided () = !(Optional_passes.pair_levels.cell) || !(Optional_passes.literal_choices.cell) in
    (* a body under facts: substitute, unroll loops that reach relevant formals, redirect calls *)
    let rec body (env : facts) (b : ast) : ast =
      match b with
      | Call (nm, args, m) ->
          let fs, pinned = window_facts env nm args in
          let args = List.map (fun a -> sfold env a) args in
          Call (clone_of ~pinned nm fs, args, m)
      | App (a, c) -> App (body env a, body env c)
      | ForRange (v, lo, hi, x) ->
          let env' = List.remove_assoc v env in
          let lo = sfold env lo and hi = sfold env hi in
          let ks = reaches v x in
          (* unrolled by the least common multiple of the moduli, so that each copy's trip decides every
             residue its calls choose by (the GCD's groups: j mod 2 for the flag store, j mod 3 beside it) *)
          let k = common_modulus ks in
          if Sys.getenv_opt "FORMALRV_SPLIT_TRACE" = Some "1" && k <> List.fold_left max 0 ks then
            Printf.eprintf "split trace: loop over %s reaches moduli %s: by %d\n%!" v
              (String.concat " " (List.map string_of_int ks))
              k;
          let trips = match (lo, hi) with Lit a, Lit b -> Some (b - a) | _ -> None in
          if
            (List.mem 0 ks || List.mem window_k ks)
            && match trips with Some t -> t >= 0 && t <= max_unroll | None -> false
          then begin
            (* a short literal loop reaching an address: unrolled completely, in order *)
            let a = match lo with Lit a -> a | _ -> 0 in
            unrolled := !unrolled + Option.get trips;
            if !unrolled > max_unrolled () then
              raise
                (Refused
                   (Printf.sprintf
                      "split-residues: more than %d unrolled trips (FORMALRV_SPLIT_MAX_UNROLLED), at the \
                       loop over %s"
                      (max_unrolled ()) v));
            say "loop over %s unrolled completely (%d trips; its variable reaches an address)" v
              (Option.get trips);
            seq_all (List.init (Option.get trips) (fun t -> body env' (subst_body v (Lit (a + t)) x)))
          end
          else if k < 2 || residue env' k lo = None then
            ForRange (v, lo, hi, under v (fun () -> within v lo hi (fun () -> body env' x)))
          else begin
            incr fresh;
            let j = Printf.sprintf "%s__u%d" v !fresh and t = Printf.sprintf "%s__t%d" v !fresh in
            let span = fold (Sub (hi, lo)) in
            let copies =
              within j (Lit 0)
                (fold (Div (span, Lit k)))
                (fun () ->
                  List.init k (fun s ->
                      body env' (subst_body v (fold (Add (lo, Add (Mul (Lit k, Var j), Lit s)))) x)))
            in
            (* the tail of fewer than k trips: unrolled when its trips are numbers, so each trip's residue is
               one too (the GCD's last group, j = 133 of 1 <= j < 134) *)
            let tail =
              match (lo, span) with
              | Lit a, Lit n ->
                  seq_all
                    (List.init (n mod k) (fun s -> body env' (subst_body v (Lit (a + (k * (n / k)) + s)) x)))
              | _ ->
                  ForRange
                    ( t,
                      Lit 0,
                      fold (Mod (span, Lit k)),
                      body env'
                        (subst_body v (fold (Add (lo, Add (Mul (Lit k, Div (span, Lit k)), Var t)))) x) )
            in
            say "loop over %s unrolled by %d in order (its variable reaches a residue choice)" v k;
            App (ForRange (j, Lit 0, fold (Div (span, Lit k)), seq_all copies), tail)
          end
      | ForRangeH (v, lo, hi, x) ->
          ForRangeH (v, sfold env lo, sfold env hi, under v (fun () -> body (List.remove_assoc v env) x))
      | ForRangeDown (v, hi, x) -> (
          let env' = List.remove_assoc v env in
          let hi = sfold env hi in
          match hi with
          | Lit h when window_mode () && List.mem window_k (reaches v x) && h >= 0 && h <= max_unroll ->
              (* window copies: a short literal descending loop whose variable reaches a window's address is
                  unrolled completely, in its own order (the carry tree's levels come down from the top); an
                  ascending one is unrolled above *)
              unrolled := !unrolled + h;
              if !unrolled > max_unrolled () then
                raise
                  (Refused
                     (Printf.sprintf
                        "split-residues: more than %d unrolled trips (FORMALRV_SPLIT_MAX_UNROLLED), at the \
                         loop over %s"
                        (max_unrolled ()) v));
              say "loop over %s unrolled completely (%d trips, descending; its variable reaches an address)" v
                h;
              seq_all (List.init h (fun t -> body env' (subst_body v (Lit (h - 1 - t)) x)))
          | _ -> ForRangeDown (v, hi, under v (fun () -> body env' x)))
      | Ite (p, x, y) -> (
          map_exprs (fun e -> sfold env e) (Ite (p, Nop, Nop)) |> function
          (* `pair-levels` writes a trip of a carry tree as a choice among three calls; a condition that is a
             literal here is decided, so that no copy is made for a call no trip makes.  `literal-choices` asks
             for the same of any choice: an unrolled `if i != 0: interior(i) else: first()` would leave a copy
             of the interior cell at i = 0, which need not be a gadget the lowering accepts *)
          | Ite (PNonzero (Lit c), _, _) when decided () -> body env (if c <> 0 then x else y)
          | Ite (PIsZero (Lit c), _, _) when decided () -> body env (if c = 0 then x else y)
          | Ite (p', _, _) -> Ite (p', body env x, body env y)
          | other -> other)
      | Cond (c, x) -> (
          match map_exprs (fun e -> sfold env e) (Cond (c, Nop)) with
          | Cond (c', _) -> Cond (c', body env x)
          | other -> other)
      | CondNot (c, x) -> (
          match map_exprs (fun e -> sfold env e) (CondNot (c, Nop)) with
          | CondNot (c', _) -> CondNot (c', body env x)
          | other -> other)
      | Embed (off, x) -> Embed (sfold env off, body env x)
      | leaf -> map_exprs (fun e -> sfold env e) leaf
    (* a body expression may hold a conditional or a record band (a width `if 5 < n then 5 else n`), which
       `subst_idx` refuses as outside the index language; only then the whole-language substitution, which
       gives the same expression wherever `subst_idx` succeeds *)
    and subst_body v e x =
      map_exprs
        (fun a ->
          fold
            (match subst_idx [ (v, e) ] a with
            | r -> r
            | exception Gexpr.Refused _ -> Stream_accesses.subst_g [ (v, e) ] a))
        x
    in
    let gadgets =
      List.map
        (fun g ->
          current_formals := g.gparams;
          { g with gbody = body [] g.gbody })
        file.gadgets
    in
    current_formals := [];
    let prog_body = Option.map (body []) file.prog_body in
    let made = ref [] in
    while not (Queue.is_empty work) do
      let n, src, fs = Queue.pop work in
      let g = Hashtbl.find by_name src in
      current_formals := g.gparams;
      made := { g with gname = n; gbody = body fs g.gbody } :: !made
    done;
    let made = List.rev !made in
    let file' = { file with gadgets = gadgets @ made; prog_body } in
    (file', List.rev !log)
  end

(** The program's call closure after the copies (`prepare_qec --closed-program`). A gadget the program's calls
    reached in [before], or a copy made since, that no call reaches in [after] (every call of it now goes to a
    copy) is left out, like the gadgets the source's program never reached; their names are returned. A gadget
    no call names in [before] either stays: the items of the rotation synthesis are called by the rotations,
    not by a call statement. What such a gadget calls stays with it (a pass before the copies may leave a
    gadget without a caller, as `interleave-carry` leaves the four sweeps of a carry tree it wrote as two: its
    level gadgets would be removed under it). *)
let close_after ~(before : qppm_file) (after : qppm_file) : qppm_file * string list =
  let module Names = Qppm_call_scope.Names in
  let reached ?(more = Names.empty) (f : qppm_file) =
    let by_name = Hashtbl.create 256 in
    List.iter (fun (g : gadget) -> Hashtbl.replace by_name g.gname g) f.gadgets;
    let roots = match f.prog_body with Some b -> Qppm_call_scope.callees b | None -> Names.empty in
    Qppm_call_scope.reachable (Names.union roots more) ~callees:(fun name ->
        match Hashtbl.find_opt by_name name with
        | Some g -> Qppm_call_scope.callees g.gbody
        | None -> Names.empty)
  in
  let was = reached before in
  let had = Names.of_list (List.map (fun (g : gadget) -> g.gname) before.gadgets) in
  let unnamed = Names.filter (fun n -> not (Names.mem n was)) had in
  let is = reached ~more:unnamed after in
  let superseded (g : gadget) =
    (Names.mem g.gname was || not (Names.mem g.gname had)) && not (Names.mem g.gname is)
  in
  let dropped, kept = List.partition superseded after.gadgets in
  ({ after with gadgets = kept }, List.map (fun (g : gadget) -> g.gname) dropped)

(* The pins of the window copies (Split_residues, `--opt window-copies`): each copy carries `requires x = v` for
   every value it was made for.  A pin names a formal of the copy in `source` (the program R1 lowered), but the
   lowering's hygiene renames a formal that shadows a program parameter (`numMults` -> `qecParam145`,
   Qppm_hygiene), so a pin written with the source name would state a fact about the program parameter.  Each pin
   is written with the formal's name in `normalized` (`source` after Qppm_admission's normalization, the gadgets
   in the same order); a pin whose formal the lowered gadget no longer has is not carried (a weaker
   precondition) and is returned with the copy's name.  A copy with pins that was not lowered is refused. *)
let attach_pins ~(source : Qppm_ast.qppm_file) ~(normalized : Qppm_ast.qppm_file)
    (pins : (string * (string * int) list) list) (f : Qec_ast.qec_file) :
    Qec_ast.qec_file * (string * string) list =
  let renaming =
    try
      List.map2
        (fun (o : Qppm_ast.gadget) (r : Qppm_ast.gadget) ->
          if
            o.Qppm_ast.gname <> r.Qppm_ast.gname
            || List.length o.Qppm_ast.gparams <> List.length r.Qppm_ast.gparams
          then
            failwith
              ("window copies: the normalized program does not match the source at gadget " ^ o.Qppm_ast.gname);
          (o.Qppm_ast.gname, List.combine o.Qppm_ast.gparams r.Qppm_ast.gparams))
        source.Qppm_ast.gadgets normalized.Qppm_ast.gadgets
    with Invalid_argument _ ->
      failwith "window copies: the normalized program has other gadgets than the source"
  in
  List.iter
    (fun (n, _) ->
      if not (List.exists (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = n) f.Qec_ast.gadgets) then
        failwith ("window copies: copy " ^ n ^ " has pins but was not lowered"))
    pins;
  let dropped = ref [] in
  let gadgets =
    List.map
      (fun (g : Qec_ast.gadget) ->
        match List.assoc_opt g.Qec_ast.gname pins with
        | None -> g
        | Some vs ->
            let names = Qec_call_arguments.scalar_names g.Qec_ast.gformals in
            let formals = Option.value ~default:[] (List.assoc_opt g.Qec_ast.gname renaming) in
            let pin (x, v) =
              match List.assoc_opt x formals with
              | Some y when List.mem y names ->
                  Some
                    {
                      Requires.qvars = [];
                      premise = [];
                      disj = [ { Requires.rel = Requires.Eq; lhs = Gexpr.Var y; rhs = Gexpr.Lit v } ];
                    }
              | _ ->
                  dropped := (g.Qec_ast.gname, Printf.sprintf "%s = %d" x v) :: !dropped;
                  None
            in
            let fresh =
              List.filter (fun c -> not (List.mem c g.Qec_ast.grequires)) (List.filter_map pin vs)
            in
            { g with Qec_ast.grequires = g.Qec_ast.grequires @ fresh })
      f.Qec_ast.gadgets
  in
  ({ f with Qec_ast.gadgets }, List.rev !dropped)
