(* canon_service.ml — THE COMPILER'S DOOR TO THE ONE EXPRESSION SYSTEM.

   docs/design/SYMBOLIC_ARITHMETIC_PLAN.md §3.6 (revised 2026-09-21).  The compiler keeps NO
   normaliser of its own.  Every canonical form comes from the verified Lean normaliser
   (`FormalRV/Core/Symbolic/Poly.lean`, theorems `norm_eval`, `canon_eval`, `le_of_norm_le`),
   compiled by `lake build nexpr_canon` into `.lake/build/bin/nexpr_canon` and run here as a
   child process for the length of one compiler invocation.  Requests are the structural
   S-expressions of `FormalRV/Tools/NExprCanon.lean`, so no surface syntax crosses the pipe and
   no parser is duplicated; the compiler's own printers spell the answer, and the round-trip
   pins (`FormalRV/QParamQEC/NExprBridgePins.lean`, `scripts/CheckNatPolyAgreement.lean`) hold
   those printers to the same bytes as Lean's.

   [!] The service is started lazily by `Canon_emit.enable` and every answer is memoised by
   request text, because a `.sysprog` printer asks for the same index thousands of times.
   [!] If the executable is missing, `--canon` fails loudly with the build command; it never
   falls back to an unverified computation. *)

open Gexpr

exception Unavailable of string

(* ── locating the executable ──────────────────────────────────────────────── *)

let rec find_root (dir : string) : string option =
  if Sys.file_exists (Filename.concat dir "lakefile.toml") then Some dir
  else
    let parent = Filename.dirname dir in
    if parent = dir then None else find_root parent

let exe_path () : string =
  match find_root (Sys.getcwd ()) with
  | None -> raise (Unavailable "not inside the repository (no lakefile.toml above the working directory)")
  | Some root ->
      let name = if Sys.win32 then "nexpr_canon.exe" else "nexpr_canon" in
      let p = List.fold_left Filename.concat root [ ".lake"; "build"; "bin"; name ] in
      if Sys.file_exists p then p
      else raise (Unavailable ("the verified normaliser is not built: run `lake build nexpr_canon` (expected " ^ p ^ ")"))

(* ── the child process ────────────────────────────────────────────────────── *)

type link = { ic : in_channel; oc : out_channel; ec : in_channel }

let link : link option ref = ref None
let memo : (string, string) Hashtbl.t = Hashtbl.create 4096

let connect () : link =
  match !link with
  | Some l -> l
  | None ->
      let exe = exe_path () in
      let ic, oc, ec = Unix.open_process_args_full exe [| exe |] (Unix.environment ()) in
      set_binary_mode_in ic true;
      set_binary_mode_out oc true;
      let l = { ic; oc; ec } in
      link := Some l;
      at_exit (fun () -> try close_out oc; ignore (Unix.close_process_full (ic, oc, ec)) with _ -> ());
      l

let strip_cr (s : string) : string =
  let n = String.length s in
  if n > 0 && s.[n - 1] = '\r' then String.sub s 0 (n - 1) else s

(** One request, one answer line (without the `ok `/`err ` prefix handling). *)
let ask (request : string) : string =
  match Hashtbl.find_opt memo request with
  | Some a -> a
  | None ->
      let l = connect () in
      output_string l.oc request;
      output_char l.oc '\n';
      flush l.oc;
      let answer = strip_cr (input_line l.ic) in
      Hashtbl.replace memo request answer;
      answer

let ok (answer : string) : string =
  if String.length answer >= 3 && String.sub answer 0 3 = "ok " then
    String.sub answer 3 (String.length answer - 3)
  else raise (Refused ("nexpr_canon: " ^ answer))

(* ── the structural protocol ──────────────────────────────────────────────── *)

(* A name crosses the pipe as one token, so it must be one: the identifier alphabet of both
   grammars.  Anything else (a parser leniency that kept raw text as a variable, say) is
   refused here, and `canon_gexpr` then leaves that expression as it was. *)
let name_ok (s : string) : bool =
  s <> "" && String.for_all (fun c ->
    (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
    || c = '_' || c = '\'' || c = '#' || c = '.') s

let name (s : string) : string =
  if name_ok s then s else raise (Refused ("not an identifier: `" ^ s ^ "`"))

let rec enc_idx : idx -> string = function
  | Lit n -> if n < 0 then raise (Refused "negative literal") else Printf.sprintf "(l %d)" n
  | Var s -> "(v " ^ name s ^ ")"
  | Add (a, b) -> "(+ " ^ enc_idx a ^ " " ^ enc_idx b ^ ")"
  | Sub (a, b) -> "(- " ^ enc_idx a ^ " " ^ enc_idx b ^ ")"
  | Mul (a, b) -> "(* " ^ enc_idx a ^ " " ^ enc_idx b ^ ")"
  | Pow (a, b) -> "(^ " ^ enc_idx a ^ " " ^ enc_idx b ^ ")"
  | Div (a, b) -> "(/ " ^ enc_idx a ^ " " ^ enc_idx b ^ ")"
  | Mod (a, b) -> "(% " ^ enc_idx a ^ " " ^ enc_idx b ^ ")"
  | Arr (n, i) -> "(arr " ^ name n ^ " " ^ enc_idx i ^ ")"
  | TableMax (n, b) -> "(tmax " ^ name n ^ " " ^ enc_idx b ^ ")"

let rec enc_gexpr : gexpr -> string = function
  | GVar s -> "(v " ^ name s ^ ")"
  | GLit n -> if n < 0 then raise (Refused "negative literal") else Printf.sprintf "(l %d)" n
  | GAdd (a, b) -> "(+ " ^ enc_gexpr a ^ " " ^ enc_gexpr b ^ ")"
  | GSub (a, b) -> "(- " ^ enc_gexpr a ^ " " ^ enc_gexpr b ^ ")"
  | GMul (a, b) -> "(* " ^ enc_gexpr a ^ " " ^ enc_gexpr b ^ ")"
  | GDiv (a, b) -> "(/ " ^ enc_gexpr a ^ " " ^ enc_gexpr b ^ ")"
  | GPow (a, b) -> "(^ " ^ enc_gexpr a ^ " " ^ enc_gexpr b ^ ")"
  | GMod (a, b) -> "(% " ^ enc_gexpr a ^ " " ^ enc_gexpr b ^ ")"
  | GIdx (n, i) -> "(arr " ^ name n ^ " " ^ enc_gexpr i ^ ")"
  | GIfLt (x, y, a, b) ->
      "(if " ^ enc_gexpr x ^ " " ^ enc_gexpr y ^ " " ^ enc_gexpr a ^ " " ^ enc_gexpr b ^ ")"
  | GSum (v, bd, b) -> "(sum " ^ name v ^ " " ^ enc_gexpr bd ^ " " ^ enc_gexpr b ^ ")"
  | GRecBand _ -> raise (Refused "a record band has no index image")

(* tokens: parentheses and runs of anything else *)
let tokenize (s : string) : string list =
  let toks = ref [] and cur = Buffer.create 16 in
  let flush () = if Buffer.length cur > 0 then (toks := Buffer.contents cur :: !toks; Buffer.clear cur) in
  String.iter (fun c ->
    if c = '(' || c = ')' then (flush (); toks := String.make 1 c :: !toks)
    else if c = ' ' || c = '\t' then flush ()
    else Buffer.add_char cur c) s;
  flush ();
  List.rev !toks

(* A decoded term, generic over the two ASTs. *)
type 'a builder = {
  lit : int -> 'a; var : string -> 'a;
  add : 'a -> 'a -> 'a; sub : 'a -> 'a -> 'a; mul : 'a -> 'a -> 'a; div : 'a -> 'a -> 'a;
  pow : 'a -> 'a -> 'a; md : 'a -> 'a -> 'a;
  arr : string -> 'a -> 'a; ifLt : ('a -> 'a -> 'a -> 'a -> 'a) option;
  tmax : (string -> 'a -> 'a) option; sum : (string -> 'a -> 'a -> 'a) option }

let bad what = raise (Refused ("nexpr_canon protocol: " ^ what))

let rec dec (b : 'a builder) (toks : string list) : 'a * string list =
  match toks with
  | "(" :: "v" :: n :: ")" :: rest -> (b.var n, rest)
  | "(" :: "l" :: n :: ")" :: rest -> (b.lit (int_of_string n), rest)
  | "(" :: op :: rest ->
      let binary mk =
        let x, r1 = dec b rest in
        let y, r2 = dec b r1 in
        (match r2 with ")" :: r3 -> (mk x y, r3) | _ -> bad ("missing `)` after " ^ op)) in
      (match op with
       | "+" -> binary b.add | "-" -> binary b.sub | "*" -> binary b.mul | "/" -> binary b.div
       | "^" -> binary b.pow | "%" -> binary b.md
       | "arr" ->
           (match rest with
            | n :: r1 -> let i, r2 = dec b r1 in
                (match r2 with ")" :: r3 -> (b.arr n i, r3) | _ -> bad "missing `)` after arr")
            | _ -> bad "arr needs a name")
       | "tmax" ->
           (match b.tmax, rest with
            | Some mk, n :: r1 -> let x, r2 = dec b r1 in
                (match r2 with ")" :: r3 -> (mk n x, r3) | _ -> bad "missing `)` after tmax")
            | None, _ -> bad "tablemax has no image in this dialect"
            | _ -> bad "tmax needs a name")
       | "sum" ->
           (match b.sum, rest with
            | Some mk, n :: r1 ->
                let x, r2 = dec b r1 in
                let y, r3 = dec b r2 in
                (match r3 with ")" :: r4 -> (mk n x y, r4) | _ -> bad "missing `)` after sum")
            | None, _ -> bad "a bounded sum has no image in this dialect"
            | _ -> bad "sum needs a name")
       | "if" ->
           (match b.ifLt with
            | Some mk ->
                let x, r1 = dec b rest in
                let y, r2 = dec b r1 in
                let p, r3 = dec b r2 in
                let q, r4 = dec b r3 in
                (match r4 with ")" :: r5 -> (mk x y p q, r5) | _ -> bad "missing `)` after if")
            | None -> bad "a conditional has no image in this dialect")
       | _ -> bad ("unknown operator " ^ op))
  | t :: _ -> bad ("unexpected token " ^ t)
  | [] -> bad "unexpected end of answer"

let idx_builder : idx builder = {
  lit = (fun n -> Lit n); var = (fun s -> Var s);
  add = (fun a b -> Add (a, b)); sub = (fun a b -> Sub (a, b)); mul = (fun a b -> Mul (a, b));
  div = (fun a b -> Div (a, b)); pow = (fun a b -> Pow (a, b)); md = (fun a b -> Mod (a, b));
  arr = (fun n i -> Arr (n, i)); ifLt = None;
  tmax = Some (fun n b -> TableMax (n, b)); sum = None }

let gexpr_builder : gexpr builder = {
  lit = (fun n -> GLit n); var = (fun s -> GVar s);
  add = (fun a b -> GAdd (a, b)); sub = (fun a b -> GSub (a, b)); mul = (fun a b -> GMul (a, b));
  div = (fun a b -> GDiv (a, b)); pow = (fun a b -> GPow (a, b)); md = (fun a b -> GMod (a, b));
  arr = (fun n i -> GIdx (n, i)); ifLt = Some (fun x y a b -> GIfLt (x, y, a, b));
  tmax = None; sum = Some (fun v bd b -> GSum (v, bd, b)) }

let decode (b : 'a builder) (answer : string) : 'a =
  match dec b (tokenize answer) with
  | t, [] -> t
  | _, tok :: _ -> bad ("trailing token " ^ tok)

(* ── the API ──────────────────────────────────────────────────────────────── *)

(** The canonical re-spelling of a `.qec`/`.sysprog` index — `IdxExpr.canon`. *)
let canon_idx (e : idx) : idx =
  match enc_idx e with
  | exception Refused _ -> e
  | req -> decode idx_builder (ok (ask ("norm " ^ req)))

(** The canonical re-spelling of a `.prog`/`.qppm` expression — `GExpr.canon`;
    a record band is returned unchanged (it has no index image). *)
let canon_gexpr (e : gexpr) : gexpr =
  match enc_gexpr e with
  | exception Refused _ -> e
  | req -> decode gexpr_builder (ok (ask ("norm " ^ req)))

(** The conservative order `Poly.le?` on two indices. *)
let le_idx (a : idx) (b : idx) : bool = ok (ask ("le " ^ enc_idx a ^ " " ^ enc_idx b)) = "true"

(** `norm a = norm b`. *)
let eq_idx (a : idx) (b : idx) : bool = ok (ask ("eq " ^ enc_idx a ^ " " ^ enc_idx b)) = "true"

(** Is the service reachable?  Starts it if it is not running. *)
let available () : bool = try ok (ask "ping") = "pong" with _ -> false
