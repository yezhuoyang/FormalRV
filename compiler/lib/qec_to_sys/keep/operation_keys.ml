(* K6, the key of an operation, and a request split into batches. *)

open Gexpr
open Sysc_ir
module S = Sys_ast
open Canonical_keys

(* K6 *)

let qkey = function
  | QD e -> "data:" ^ ck e
  | QA e | QP e -> "ancilla:" ^ ck e
  | QG (g, _) -> changed "an unallocated qubit of `%s` reached scheduling" g

let bkey = function
  | BA (Syn, b, n) -> "syndrome[" ^ ck b ^ "+" ^ ck n ^ "]"
  | BA (Rec, b, n) -> "c[" ^ ck b ^ "+" ^ ck n ^ "]"
  | BS (r, i) -> "source " ^ Qppm_ast.creg_pretty r ^ "[" ^ ck i ^ "+1]"
  | b -> changed "an unallocated record %s reached scheduling" (band_pretty b)

let axis = S.paxis_pretty
let basis = S.basis_pretty

(* A block of [n] ancillas of a listing. *)
let block_key (s : S.site) (n : idx) : string =
  "ancilla:" ^ ck s.S.sidx ^ ":" ^ (match s.S.shi with Some h -> ck h | None -> "") ^ "+" ^ ck n

let site_request_key (s : S.site) (n : idx) : string = "request:" ^ block_key s n
let request_key (base : idx) (n : idx) : string = site_request_key (S.site_block S.RAnc base n) n

(* `monus-keys`: a magic request's first qubit is keyed after rewriting truncated subtractions to one form,
   (a - b) - c = a - (b + c) and (x + m) - (y + n) = (x + (m - k)) - (y + (n - k)) with k = min(m, n), both exact
   in the naturals.  A rotation word's offsets read its depth, min(i mod n + 1, 32), and the allocated program
   and the listing write that minimum differently (`(1 + (s - q)) - 32` and `s - (31 + q)`). *)
let monus_keys = ref false

let rec monus_norm (e : idx) : idx =
  let lit_parts e =
    let rec go acc k = function
      | Add (a, b) ->
          let acc, k = go acc k a in
          go acc k b
      | Lit c -> (acc, k + c)
      | x -> (x :: acc, k)
    in
    let parts, k = go [] 0 e in
    ((match List.rev parts with [] -> Lit 0 | x :: r -> List.fold_left (fun a b -> Add (a, b)) x r), k)
  in
  let plus x k = if k = 0 then x else match x with Lit 0 -> Lit k | _ -> Add (x, Lit k) in
  (* [a] and [b] already in this form *)
  let rec sub a b =
    match a with
    | Sub (x, y) -> sub x (Add (y, b))
    | _ ->
        let a', ka = lit_parts a and b', kb = lit_parts b in
        let m = min ka kb in
        if m = 0 then Sub (a, b) else sub (plus a' (ka - m)) (plus b' (kb - m))
  in
  match e with Sub (a, b) -> sub (monus_norm a) (monus_norm b) | e -> map_children monus_norm e

let magic_qkey (e : idx) : string = if !monus_keys then ck (fold (monus_norm (fold e))) else ck e

(* The operation as a key; None for a request (P6 may split it into batches). *)
let asc_key (o : op) : string option =
  match o with
  | ReqA _ -> None
  | G1 (g, q) -> Some ("g1:" ^ g ^ ":" ^ qkey q)
  | G2 (g, a, b) -> Some ("g2:" ^ g ^ ":" ^ qkey a ^ "," ^ qkey b)
  | Meas (b, q, r) -> Some ("m:" ^ basis b ^ ":" ^ qkey q ^ "->" ^ bkey r)
  | Route qs -> Some ("route:" ^ String.concat "," (List.map qkey qs))
  | RelA (b, n, _) ->
      (* through the listing's own block operand (its endpoints encode an empty block) *)
      Some ("release:" ^ block_key (S.site_block S.RAnc b n) n)
  | Decode (r, bs, _) -> Some ("decode:" ^ ck r ^ ":" ^ String.concat "," (List.map bkey bs))
  | Frame (bs, ss) ->
      Some
        ("frame:"
        ^ String.concat "," (List.map bkey bs)
        ^ ":"
        ^ String.concat "," (List.map (fun (q, a) -> axis a ^ " " ^ qkey q) ss))
  | Parity (v, n, m, bs, d, bits) ->
      let r e = subst_idx [ (v, Var "#") ] e in
      let b = function BA (k, lo, len) -> BA (k, r lo, r len) | BS (c, i) -> BS (c, r i) | x -> x in
      Some
        ("parity:" ^ ck n ^ ":"
        ^ ck (r m)
        ^ ":"
        ^ String.concat "," (List.map (fun x -> bkey (b x)) bs)
        ^ "->" ^ bkey d ^ ":" ^ ck bits)
  | Magic (k, out, work) ->
      let first =
        match out with
        | QD e :: _ -> "data:" ^ magic_qkey e
        | (QA e | QP e) :: _ -> "ancilla:" ^ magic_qkey e
        | q :: _ -> qkey q
        | [] -> ""
      in
      Some (Printf.sprintf "magic:%d:%s:%d:%d" k first (List.length out) (List.length work))
  | Premise (n, qs, bs) ->
      (* by name, register, width and records: a block's base prints as the printer normalizes a range's end,
         which the key of one qubit does not reproduce; the VM checks the sites themselves *)
      let reg =
        match qs with QD _ :: _ -> "data" | (QA _ | QP _) :: _ -> "ancilla" | q :: _ -> qkey q | [] -> ""
      in
      Some
        (Printf.sprintf "premise:%s:%s:%d->%s" n reg (List.length qs) (String.concat "," (List.map bkey bs)))
  | Rotate _ | Req _ | Rel _ ->
      changed "an operation with no listing form reached scheduling: %s" (op_pretty o)

let site_key (s : S.site) : string =
  (match s.S.sreg with
  | S.RData -> "data:"
  | S.RAnc | S.RAncPatch -> "ancilla:"
  | S.RSyn -> changed "a listing operand in a register that holds no qubit")
  ^ ck s.S.sidx

let band_key (b : S.rec_band) : string =
  (match b.S.rreg with
  | S.CSyn -> "syndrome"
  | S.CRec -> "c"
  | S.CSrc r -> "source " ^ Qppm_ast.creg_pretty r)
  ^ "[" ^ ck b.S.rbase ^ "+" ^ ck b.S.rlen ^ "]"

(* The width of a range whose ends differ by a literal that their linear forms do not show: a rotation word's
   operands, whose offsets read the word's depth through truncated subtractions and table maxima, are printed
   with two differently built ends.  The canonical normal form of the difference (and of the reverse difference,
   for a single qubit) decides it; a width that is truly symbolic stays refused. *)
let canonical_width (h : idx) (lo : idx) : int option =
  (* the same summands, equal as shared expressions (a large one's key is its physical identity, so keys
     would not do), plus two literals *)
  let rec summands acc e = match e with Add (a, b) -> summands (summands acc a) b | e -> e :: acc in
  let peel e =
    let parts = summands [] (fold e) in
    ( List.filter (function Lit _ -> false | _ -> true) parts,
      List.fold_left (fun k -> function Lit c -> k + c | _ -> k) 0 parts )
  in
  (* a key blind to how sums and products associate and order, and to (a - b) - c against a - (b + c) (the
     printer hides the first, and a rotation word's depth, min(i mod n, 31), is built both ways) *)
  let memo = Hashtbl.create 64 in
  let rec akey e =
    match Hashtbl.find_opt memo e with
    | Some k -> k
    | None ->
        let rec chain op e acc =
          match (op, e) with
          | `Add, Add (a, b) | `Mul, Mul (a, b) -> chain op a (chain op b acc)
          | _ -> akey e :: acc
        in
        let k =
          match e with
          | Lit n -> string_of_int n
          | Var v -> v
          | Add _ -> "(+ " ^ String.concat " " (List.sort compare (chain `Add e [])) ^ ")"
          | Mul _ -> "(* " ^ String.concat " " (List.sort compare (chain `Mul e [])) ^ ")"
          (* (a - b) - c = a - (b + c) in truncated subtraction: the base and the sum of what it loses *)
          | Sub _ ->
              let rec base e acc = match e with Sub (a, b) -> base a (chain `Add b acc) | a -> (a, acc) in
              let a, lost = base e [] in
              "(- " ^ akey a ^ " (+ " ^ String.concat " " (List.sort compare lost) ^ "))"
          | Div (a, b) -> "(/ " ^ akey a ^ " " ^ akey b ^ ")"
          | Mod (a, b) -> "(% " ^ akey a ^ " " ^ akey b ^ ")"
          | Pow (a, b) -> "(^ " ^ akey a ^ " " ^ akey b ^ ")"
          | Arr (t, i) -> t ^ "[" ^ akey i ^ "]"
          | TableMax (t, i) -> "(tablemax " ^ t ^ " " ^ akey i ^ ")"
          | IfLt (a, b, c, d) -> "(iflt " ^ String.concat " " (List.map akey [ a; b; c; d ]) ^ ")"
          | RecBand (a, b, c) -> "(recband " ^ String.concat " " (List.map akey [ a; b; c ]) ^ ")"
          | Sum (v, b, x) -> "(sum " ^ v ^ " " ^ akey b ^ " " ^ akey x ^ ")"
        in
        Hashtbl.replace memo e k;
        k
  in
  let keys parts = List.sort compare (List.map akey parts) in
  let rh, kh = peel h and rl, kl = peel lo in
  if kh >= kl && keys rh = keys rl then Some (kh - kl)
  else
    match Gexpr.norm (fold (Sub (h, lo))) with
    | Lit d when d >= 1 -> Some d
    | Lit 0 -> ( match Gexpr.norm (fold (Sub (lo, h))) with Lit 0 -> Some 0 | _ -> None)
    | _ -> None
    | exception _ -> None

(* The qubits a listing operand list names, as (first, count) when it is one block. *)
let sites_count (ss : S.site list) : int =
  List.fold_left
    (fun acc (s : S.site) ->
      match s.S.shi with
      | None -> acc + 1
      | Some h -> (
          match Exact_forms.lit_diff h s.S.sidx with
          | Some d -> acc + d + 1
          | None -> (
              match canonical_width h s.S.sidx with
              | Some d -> acc + d + 1
              | None ->
                  let rec shape n e =
                    if n = 0 then "_"
                    else
                      match e with
                      | Lit k -> string_of_int k
                      | Var v -> v
                      | Add (a, b) -> "(+ " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                      | Sub (a, b) -> "(- " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                      | Mul (a, b) -> "(* " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                      | Div (a, b) -> "(/ " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                      | Mod (a, b) -> "(% " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                      | Pow (a, b) -> "(^ " ^ shape (n - 1) a ^ " " ^ shape (n - 1) b ^ ")"
                      | Arr (t, i) -> t ^ "[" ^ shape (n - 1) i ^ "]"
                      | TableMax (t, i) -> "tablemax(" ^ t ^ "," ^ shape (n - 1) i ^ ")"
                      | IfLt _ -> "iflt"
                      | RecBand _ -> "recband"
                      | Sum _ -> "sum"
                  in
                  changed "a listing operand range of symbolic width: %s (folded ends %s .. %s)"
                    (S.site_pretty s)
                    (shape 4 (fold s.S.sidx))
                    (shape 4 (fold h)))))
    0 ss

let listing_key (o : S.op) : string option =
  match (o.S.kind, o.S.sites) with
  | S.RequestAncilla _, _ -> None
  | S.Gate1q g, [ q ] -> Some ("g1:" ^ g ^ ":" ^ site_key q)
  | S.Gate2q g, [ a; b ] -> Some ("g2:" ^ g ^ ":" ^ site_key a ^ "," ^ site_key b)
  | S.Measure b, [ q ] -> (
      match o.S.writes with
      | [ w ] -> Some ("m:" ^ basis b ^ ":" ^ site_key q ^ "->" ^ band_key w)
      | _ -> changed "a listing measurement writes %d bands" (List.length o.S.writes))
  | S.Route, qs -> Some ("route:" ^ String.concat "," (List.map site_key qs))
  | S.ReleaseAncilla n, [ s ] -> Some ("release:" ^ block_key s n)
  | (S.DecodeSyndrome r | S.DecodeSyndromeInput (r, _) | S.DecodeSyndromeStreamed (r, _, _)), [] ->
      Some ("decode:" ^ ck r ^ ":" ^ String.concat "," (List.map band_key o.S.reads))
  | (S.PauliFrameUpdate | S.PauliFrameTable), ss ->
      Some
        ("frame:"
        ^ String.concat "," (List.map band_key o.S.reads)
        ^ ":"
        ^ String.concat ","
            (List.map
               (fun (s : S.site) ->
                 (match s.S.spauli with
                 | Some a -> axis a
                 | None -> changed "a listing frame operand without its axis")
                 ^ " " ^ site_key s)
               ss))
  | S.ParityRecord (v, n, m, bd, bits), [] -> (
      let r e = subst_idx [ (v, Var "#") ] e in
      match o.S.writes with
      | [ d ] ->
          Some
            ("parity:" ^ ck n ^ ":"
            ^ ck (r m)
            ^ ":"
            ^ String.concat ","
                (List.map
                   (fun (b : S.rec_band) -> band_key { b with S.rbase = r b.S.rbase; rlen = r b.S.rlen })
                   bd)
            ^ "->" ^ band_key d ^ ":" ^ ck bits)
      | _ -> changed "a listing record parity writes %d bands" (List.length o.S.writes))
  | S.RequestMagic k, (q :: _ as out) ->
      let first =
        if !monus_keys then
          (match q.S.sreg with
          | S.RData -> "data:"
          | S.RAnc | S.RAncPatch -> "ancilla:"
          | S.RSyn -> changed "a listing operand in a register that holds no qubit")
          ^ magic_qkey q.S.sidx
        else site_key q
      in
      Some (Printf.sprintf "magic:%d:%s:%d:%d" k first (sites_count out) (sites_count o.S.work))
  | S.Premise n, (q :: _ as ss) ->
      let reg =
        match q.S.sreg with
        | S.RData -> "data"
        | S.RAnc | S.RAncPatch -> "ancilla"
        | S.RSyn -> changed "a listing premise operand in a register that holds no qubit"
      in
      Some
        (Printf.sprintf "premise:%s:%s:%d->%s" n reg (sites_count ss)
           (String.concat "," (List.map band_key o.S.writes)))
  | S.Premise n, [] -> changed "a listing premise `%s` names no qubit" n
  | k, _ -> changed "a listing operation with an unexpected shape: %s" (S.opkind_pretty k)

(* The statements of a listing sequence, in order (a unit can hold hundreds of thousands). *)
let s_items (p : S.prog) : S.prog list =
  let rec go acc = function S.Skip -> acc | S.Seq (a, b) -> go (go acc b) a | x -> x :: acc in
  go [] p

(* A batched request: binder, trips, the count and the first qubit of trip v. *)
let batch (p : S.prog) : (string * idx * idx * idx) option =
  match p with
  | S.ForRange (v, lo, trips, _, S.Op { S.kind = S.RequestAncilla amount; S.sites = [ site ]; _ })
    when fold lo = Lit 0 ->
      Some (v, trips, amount, site.S.sidx)
  | _ -> None

(* Is the batch loop the request of `count` qubits at `base`? *)
let batch_of (base : idx) (count : idx) ((v, trips, amount, first) : string * idx * idx * idx) : bool =
  let at k e = fold (subst_idx [ (v, Lit k) ] e) in
  match Exact_forms.lit_diff (at 1 first) (at 0 first) with
  | Some l when l >= 1 ->
      let step = Mul (Var v, Lit l) in
      same first (Add (base, step))
      && same amount (Sub (Lit l, Sub (Lit l, Sub (count, step))))
      && same trips (Add (Sub (Lit 1, Sub (Lit 1, count)), Div (Sub (count, Lit 1), Lit l)))
  | _ -> false

let presence (e : idx) : idx option = match fold e with Sub (Lit 1, Sub (Lit 1, x)) -> Some x | _ -> None

(* Two loops from 0 over exclusive presences `[x >= 1]` and `[x = 0]`, which a listing may merge into one dispatch
   on `[x >= 1]`: that presence, and the index and body of the loop over it, then of the other. *)
let exclusive_presences (a : prog) (b : prog) : (idx * (string * prog) * (string * prog)) option =
  match (a, b) with
  | For (v1, lo1, hi1, body1), For (v2, lo2, hi2, body2) when fold lo1 = Lit 0 && fold lo2 = Lit 0 -> (
      match (presence hi1, presence hi2) with
      | Some x1, Some x2 when fold x1 = fold (Sub (Lit 1, x2)) -> Some (hi2, (v2, body2), (v1, body1))
      | Some x1, Some x2 when fold x2 = fold (Sub (Lit 1, x1)) -> Some (hi1, (v1, body1), (v2, body2))
      | _ -> None)
  | _ -> None

let at_trip_0 ((v, body) : string * prog) : prog = Unit_rewrites.subst_prog [ (v, Lit 0) ] body

let call_key (n : string) (args : idx list) : string =
  "call:" ^ n ^ ":" ^ String.concat "," (List.map ck args)

let reset () = monus_keys := false
