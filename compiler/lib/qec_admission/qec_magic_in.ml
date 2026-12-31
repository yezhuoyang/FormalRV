(* Admission of `magic_in` header clauses (the `prefetch-magic` pass).

   A gadget declaring `magic_in |K> -> LogicalAncilla[lo,hi)` receives, on entry, one delivered state of kind K
   in its own frame blocks [lo, hi) of LogicalAncilla.  This module is the authoritative check that every call of
   such a gadget delivers it; the staged compiler's P1 refusal is a second check.  Accepted shapes, and nothing
   else (an unrecognised shape is refused, never trusted):

   - straight line: a `magic |K> -> LogicalAncilla[a,b)` of the caller, followed only by statements that do not
     touch that band (every LogicalAncilla block or band they name is provably outside it), then the call; [base + lo, base + hi) must lie inside [a, b), where base is the call's
     argument at the callee's formal `rv_logicalancillabase` (found by name: a gadget takes any number of
     family formals after its frame formals).  Each delivered state is consumed by one call.
   - passed on: the caller's own `magic_in` clause of kind K covers [base + lo, base + hi), and nothing in the
     caller touches LogicalAncilla before the call.
   - loop double buffer: in `for v < hi` (from lo), the call's band at trip v is written by the caller in trip
     v - 1 or, for v = lo, by a magic just before the loop: the body holds `p magic |K> -> LogicalAncilla[s, e)`
     with s = base(v + 1) + lo_c, e - s = (hi_c - lo_c) * p, p = 1 or p = 1 - (1 - (hi - 1 - v)), after the call
     and with no other LogicalAncilla statement between the call and the end of the body; and the magic just
     before the loop covers the call's band at v = lo.

   The callee itself must not allocate or write its clause blocks: every LogicalAncilla band it allocates or
   writes is provably disjoint from every clause band.  Fault tolerance is out of scope; this is the ideal circuit. *)
open Qec_ast
open Qec_shift
open Gexpr

exception Invalid of string

let refuse fmt = Printf.ksprintf (fun m -> raise (Invalid m)) fmt
let pretty e = Gexpr.pp (fold e)
let le a b = fold (Sub (a, b)) = Lit 0 || norm (fold (Sub (a, b))) = Lit 0

(* equal as polynomials over atoms (every non-polynomial subterm is one atom): exact for all naturals *)
let poly_equal a b =
  let ctx = new_poly_ctx () in
  match (poly_of ctx (fun _ -> false) (fold a), poly_of ctx (fun _ -> false) (fold b)) with
  | Some p, Some q -> Mono.is_empty (Mono.filter (fun _ c -> c <> 0) (poly_add p (poly_neg q)))
  | _ -> false

let same a b =
  fold (idx_equal a b) = Lit 1 || norm (fold a) = norm (fold b) || poly_equal a b || (le a b && le b a)

let lanc_base (formals : formal list) (nm : string) (args : idx list) : idx =
  match Qec_call_arguments.project_identity formals args with
  | Ok bindings -> (
      match List.assoc_opt lanc_base_formal bindings with
      | Some e -> e
      | None -> refuse "call of `%s`, a gadget with `magic_in`: it has no `%s` formal" nm lanc_base_formal)
  | Error m -> refuse "call of `%s`, a gadget with `magic_in`: %s" nm m

(* Does a statement touch LogicalAncilla? Rendered text, so every statement form is covered. *)
let touches_lanc (s : stmt) : bool =
  List.exists
    (fun l ->
      let n = String.length l and w = "LogicalAncilla" in
      let k = String.length w in
      let rec go i = i + k <= n && (String.sub l i k = w || go (i + 1)) in
      go 0)
    (Qec_print.stmt_lines "LogicData" s)

(* The LogicalAncilla blocks and bands a statement names, as (lo, hi); None when one cannot be read. *)
let lanc_ranges (s : stmt) : (idx * idx) list option =
  let w = "LogicalAncilla[" in
  let k = String.length w in
  let exception Unread in
  let of_line (l : string) =
    let n = String.length l in
    let rec find i acc =
      if i + k > n then acc
      else if String.sub l i k <> w then find (i + 1) acc
      else begin
        (* to the bracket that closes it, a `)` closing a band *)
        let rec close j depth comma =
          if j >= n then raise Unread
          else
            match l.[j] with
            | '[' | '(' -> close (j + 1) (depth + 1) comma
            | ']' when depth = 0 -> (j, comma)
            | ')' when depth = 0 -> (j, comma)
            | ']' | ')' -> close (j + 1) (depth - 1) comma
            | ',' when depth = 0 -> close (j + 1) depth (Some j)
            | _ -> close (j + 1) depth comma
        in
        let stop, comma = close (i + k) 0 None in
        let text a b = try Prog.parse_expr (String.trim (String.sub l a (b - a))) with _ -> raise Unread in
        let range =
          match comma with
          | Some c -> (text (i + k) c, text (c + 1) stop)
          | None ->
              let e = text (i + k) stop in
              (e, Add (e, Lit 1))
        in
        find (stop + 1) (range :: acc)
      end
    in
    find 0 []
  in
  try Some (List.concat_map of_line (Qec_print.stmt_lines "LogicData" s)) with Unread -> None

let rec touches_prog = function
  | Skip -> false
  | Stmt s -> touches_lanc s
  | Seq (a, b) -> touches_prog a || touches_prog b
  | ForRange (_, _, _, b) | Guard (_, b) -> touches_prog b
  | Call _ -> true

let rec flatten = function Seq (a, b) -> flatten a @ flatten b | Skip -> [] | p -> [ p ]
let covers (a, b) (lo, hi) = le a lo && le hi b

(* One straight-line block.  [avail]: delivered, unconsumed states (kind, [a,b)) in the caller's coordinates. *)
let rec block clauses_of (avail : (magic_kind * (idx * idx)) list) (items : prog list) : unit =
  match items with
  | [] -> ()
  | Stmt (Magic (k, _, Some band)) :: rest -> block clauses_of ((k, (band.lo, band.hi)) :: avail) rest
  | Call (nm, args) :: rest ->
      let clauses, formals = clauses_of nm in
      if clauses = [] then block clauses_of [] rest
      else begin
        let base = lanc_base formals nm args in
        let avail =
          List.fold_left
            (fun avail (k, (c : band)) ->
              let want = (fold (Add (base, c.lo)), fold (Add (base, c.hi))) in
              match List.partition (fun (k', r) -> k' = k && covers r want) avail with
              | _ :: _, rest_avail -> rest_avail
              | [], _ ->
                  refuse "call of `%s`: no delivered %s covers LogicalAncilla[%s,%s) before it" nm
                    (Qec_print.magic_pretty k)
                    (pretty (fst want))
                    (pretty (snd want)))
            avail clauses
        in
        ignore avail;
        block clauses_of [] rest
      end
  | (ForRange (v, lo, hi, body) as loop) :: rest ->
      loop_check clauses_of avail v lo hi body;
      ignore loop;
      block clauses_of [] rest
  | Guard (_, body) :: rest ->
      block clauses_of [] (flatten body);
      block clauses_of [] rest
  | Stmt s :: rest ->
      (* a delivered band stays delivered past a statement provably outside it *)
      let keep =
        match lanc_ranges s with
        | None -> []
        | Some ranges ->
            List.filter (fun (_, (a, b)) -> List.for_all (fun (lo, hi) -> le hi a || le b lo) ranges) avail
      in
      block clauses_of (if touches_lanc s then keep else avail) rest
  | p :: rest -> if touches_prog p then block clauses_of [] rest else block clauses_of avail rest

and loop_check clauses_of entry_avail v lo hi body =
  let items = flatten body in
  (* calls of clause gadgets inside this body whose band is not delivered within the body are the loop's *)
  let try_inside () =
    try
      block clauses_of [] items;
      true
    with Invalid _ -> false
  in
  if try_inside () then ()
  else begin
    let calls = List.filter (function Call (nm, _) -> fst (clauses_of nm) <> [] | _ -> false) items in
    match calls with
    | [ Call (nm, args) ] ->
        let base = lanc_base (snd (clauses_of nm)) nm args in
        let next = subst_env [ (v, Add (Var v, Lit 1)) ] base in
        let first = subst_env [ (v, lo) ] base in
        let presence = Sub (Lit 1, Sub (Lit 1, Sub (Sub (hi, Lit 1), Var v))) in
        List.iter
          (fun (k, (c : band)) ->
            (* the magic after the call writes trip v + 1's band *)
            let rec after_call seen = function
              | [] ->
                  refuse "loop over `%s`: no magic of kind %s for trip %s + 1 after the call of `%s`" v
                    (Qec_print.magic_pretty k) v nm
              | Call (n', _) :: rest when n' = nm -> after_call true rest
              (* the allocation of exactly the band the next statement's magic writes *)
              | Stmt (Alloc (ALogical, b)) :: (Stmt (Magic (_, _, Some b')) :: _ as rest)
                when same b.lo b'.lo && same b.hi b'.hi ->
                  after_call seen rest
              | Stmt (Magic (k', p, Some band)) :: rest when seen && k' = k ->
                  let width = fold (Sub (c.hi, c.lo)) in
                  let ok_count = fold p = Lit 1 || same p presence in
                  if
                    ok_count
                    && same band.lo (Add (next, c.lo))
                    && same (Sub (band.hi, band.lo)) (Mul (width, p))
                    && not (List.exists touches_prog rest)
                  then ()
                  else after_call seen rest
              | p :: _ when seen && touches_prog p ->
                  refuse
                    "loop over `%s`: a statement touches LogicalAncilla between the call of `%s` and its \
                     next-trip magic"
                    v nm
              | _ :: rest -> after_call seen rest
            in
            after_call false items;
            (* the magic before the loop delivers trip lo's band *)
            let want = (fold (Add (first, c.lo)), fold (Add (first, c.hi))) in
            if not (List.exists (fun (k', r) -> k' = k && covers r want) entry_avail) then
              refuse
                "loop over `%s`: no delivered %s covers trip %s's band LogicalAncilla[%s,%s) before the loop"
                v (Qec_print.magic_pretty k) (pretty lo)
                (pretty (fst want))
                (pretty (snd want)))
          (fst (clauses_of nm));
        (* nothing before the call in the body may touch the delivered band *)
        let rec before_call = function
          | Call (n', _) :: _ when n' = nm -> ()
          | p :: rest ->
              if touches_prog p then
                refuse "loop over `%s`: a statement touches LogicalAncilla before the call of `%s`" v nm
              else before_call rest
          | [] -> ()
        in
        before_call items
    | _ -> refuse "loop over `%s`: a delivered state reaches a call only in the shapes Qec_magic_in accepts" v
  end

let validate (f : qec_file) : (unit, string) result =
  (* a gadget's clauses, and its formals (to read a call's logical-ancilla base by name) *)
  let table = List.map (fun g -> (g.gname, (g.gmagic_in, g.gformals))) f.gadgets in
  let clauses_of nm = match List.assoc_opt nm table with Some s -> s | None -> ([], []) in
  try
    (* the callee neither allocates nor writes its clause blocks *)
    List.iter
      (fun g ->
        if g.gmagic_in <> [] then begin
          let clause_bands = List.map snd g.gmagic_in in
          let rec check = function
            | Skip -> ()
            | Seq (a, b) ->
                check a;
                check b
            | ForRange (_, _, _, b) | Guard (_, b) -> check b
            | Call _ -> ()
            | Stmt (Alloc (ALogical, b)) | Stmt (Magic (_, _, Some b)) ->
                (* provably disjoint from every clause band: b.hi <= lo_c or hi_c <= b.lo *)
                if not (List.for_all (fun (c : band) -> le b.hi c.lo || le c.hi b.lo) clause_bands) then
                  refuse
                    "gadget `%s` allocates or writes LogicalAncilla[%s,%s), not provably disjoint from its \
                     `magic_in` blocks"
                    g.gname (pretty b.lo) (pretty b.hi)
            | Stmt _ -> ()
          in
          check g.gbody
        end)
      f.gadgets;
    (* every call delivers; a gadget's own clauses are available to its body at entry *)
    let own g = List.map (fun (k, (b : band)) -> (k, (b.lo, b.hi))) g.gmagic_in in
    List.iter (fun g -> block clauses_of (own g) (flatten g.gbody)) f.gadgets;
    block clauses_of [] (flatten f.body);
    Ok ()
  with Invalid m -> Error m
