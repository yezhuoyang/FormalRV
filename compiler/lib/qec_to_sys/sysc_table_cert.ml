(* `table-cert` (System, optional; Pinnacle F22): a word of a table known only by its bounds, written bit by bit,
   runs one trip per set bit, read from the table's set-bit certificate.

     for k < W:                                    for t < rvPop_T[e - b]:
       for r < T[e]/2^(W - 1 - k) % 2: B(k)          B(W - 1 - rvPos_T_W[(e - b)*W + t])
       for r' < 1 - T[e]/2^(W - 1 - k) % 2: skip

   The point gives the certificate (`gen_table_cert`) beside the bounded table T: `Tpop`, the set bits of each word
   T[b + i], `Tpos`, each word's set-bit positions from the top bit down (row i at i*W), and the scalars `TcertBase`
   (b) and `TcertWidth` (W); `TcertMd5`, T's digest, goes into the listing's `certificate` line.  The rewrite keeps
   each set bit's trip as it was, at the same bit index k, so its qubits and record slots are the original trip's;
   a clear bit's trip ran nothing.  The listing reads the certificate's tables (printed with it), never T: the VM
   checks the listing as written, and the certificate's agreement with T rests on the evaluator that made it, which
   the listing names by T's digest.  A nest of another shape (an index e that moves with k, a body that reads the
   presence binder, other statements beside the presence) is left as it was. *)
open Gexpr
open Sysc_ir

type cert = { table : string; base : int; width : int; pop : string; pos : string }

let certs : (string, cert) Hashtbl.t = Hashtbl.create 2
let rewritten = ref 0
let left = ref 0
let fresh = ref 0

let reset () =
  Hashtbl.reset certs;
  rewritten := 0;
  left := 0;
  fresh := 0

(* The certificates a point gives: for each scalar `TcertBase`, the tables `Tpop`, `Tpos` and the scalar
   `TcertWidth`, registered as the listing tables `rvPop_T` and `rvPos_T_W` and named by the listing's
   `certificate` line. *)
let configure ~(scalars : (string * int) list) ~(tables : (string * int array) list)
    ~(texts : (string * string) list) : string list =
  List.filter_map
    (fun (k, base) ->
      if not (String.ends_with ~suffix:"certBase" k) then None
      else
        let t = String.sub k 0 (String.length k - String.length "certBase") in
        match
          ( List.assoc_opt (t ^ "pop") tables,
            List.assoc_opt (t ^ "pos") tables,
            List.assoc_opt (t ^ "certWidth") scalars )
        with
        | Some pop, Some pos, Some width ->
            if width <= 0 || Array.length pos <> width * Array.length pop then
              refuse "table-cert: %spos holds %d entries, %d words of width %d need %d" t (Array.length pos)
                (Array.length pop) width
                (width * Array.length pop);
            let popn = "rvPop_" ^ t and posn = Printf.sprintf "rvPos_%s_%d" t width in
            Sys_ast.register_table popn pop;
            Sys_ast.register_table posn pos;
            let md5 =
              match List.assoc_opt (t ^ "certMd5") texts with Some h -> " md5=" ^ String.trim h | None -> ""
            in
            Sys_ast.register_certificate
              (Printf.sprintf "certificate %s pop=%s pos=%s base=%d width=%d%s" t popn posn base width md5);
            Hashtbl.replace certs t { table = t; base; width; pop = popn; pos = posn };
            Some t
        | _ -> refuse "table-cert: %scertBase needs %spop, %spos and %scertWidth" t t t t)
    scalars

(* T[e]/2^x % 2, T certified, with the wrappers R1's presences carry *)
let bit_of (e : idx) : (cert * idx * idx) option =
  let e = match fold e with Sub (Lit 1, Sub (Lit 1, x)) -> fold x | x -> x in
  match e with
  | Mod (Div (Arr (t, w), Pow (Lit 2, x)), Lit 2) ->
      Option.map (fun c -> (c, fold w, fold x)) (Hashtbl.find_opt certs t)
  | _ -> None

let free v e = not (List.mem v (expr_vars e))

(* One nest `for k < W: <presence on bit W - 1 - k of T[e]> [<its complement, skip>]`, rewritten. *)
let nest ~(value : idx -> int option) (k : string) (lo : idx) (hi : idx) (body : prog) : prog option =
  if fold lo <> Lit 0 then None
  else
    let parts = List.filter (fun p -> p <> Skip) (items body) in
    let is_skip = function For (_, _, _, Skip) -> true | _ -> false in
    let is_bit = function For (_, _, b, _) -> bit_of b <> None | _ -> false in
    let presence, rest =
      match parts with
      | [ p ] when is_bit p -> (Some p, [])
      | [ p; q ] when is_bit p && is_skip q -> (Some p, [ q ])
      | [ q; p ] when is_bit p && is_skip q -> (Some p, [ q ])
      | _ -> (None, [])
    in
    let presence = match presence with Some (For (r, l, b, inner)) -> Some (r, l, b, inner) | _ -> None in
    match presence with
    | None -> None
    | Some (r, l, b, inner) -> (
        match bit_of b with
        | None -> None
        | Some (c, e, x) -> (
            let complement_ok =
              List.for_all
                (function
                  | For (_, l', b', Skip) -> fold l' = Lit 0 && fold b' = fold (Sub (Lit 1, b)) | _ -> false)
                rest
            in
            let shape = fold l = Lit 0 && free k e && free r e in
            let reads_r = Unit_rewrites.subst_prog [ (r, Lit 0) ] inner <> inner in
            let top = fold (Sub (Sub (hi, Lit 1), Var k)) in
            if (not (complement_ok && shape)) || reads_r || fold x <> top then (
              incr left;
              None)
            else
              match value hi with
              | Some w when w = c.width ->
                  incr fresh;
                  incr rewritten;
                  let t = Printf.sprintf "rv_tc%d" !fresh in
                  let row = fold (Sub (e, Lit c.base)) in
                  let kv = fold (Sub (Sub (hi, Lit 1), Arr (c.pos, Add (Mul (row, Lit c.width), Var t)))) in
                  Some (For (t, Lit 0, Arr (c.pop, row), Unit_rewrites.subst_prog [ (k, kv) ] inner))
              | _ ->
                  incr left;
                  None))

let rec apply ~value (p : prog) : prog =
  match p with
  | Seq _ -> seq_all (List.rev (List.rev_map (apply ~value) (items p)))
  | For (k, lo, hi, body) -> (
      match nest ~value k lo hi body with Some q -> q | None -> For (k, lo, hi, apply ~value body))
  | Guard (bs, body) -> Guard (bs, apply ~value body)
  | GuardNot (bs, body) -> GuardNot (bs, apply ~value body)
  | Cases (sel, arms) -> Cases (sel, List.map (fun (j, a) -> (j, apply ~value a)) arms)
  | Skip | Op _ | Call _ | Def _ | IDef _ -> p
