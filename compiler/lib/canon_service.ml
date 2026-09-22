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

(* One encoder for the one type.  A record band has no index image and is refused; the
   caller (`canon`) then leaves such an expression as it was. *)
let rec enc : expr -> string = function
  | Lit n -> if n < 0 then raise (Refused "negative literal") else Printf.sprintf "(l %d)" n
  | Var s -> "(v " ^ name s ^ ")"
  | Add (a, b) -> "(+ " ^ enc a ^ " " ^ enc b ^ ")"
  | Sub (a, b) -> "(- " ^ enc a ^ " " ^ enc b ^ ")"
  | Mul (a, b) -> "(* " ^ enc a ^ " " ^ enc b ^ ")"
  | Pow (a, b) -> "(^ " ^ enc a ^ " " ^ enc b ^ ")"
  | Div (a, b) -> "(/ " ^ enc a ^ " " ^ enc b ^ ")"
  | Mod (a, b) -> "(% " ^ enc a ^ " " ^ enc b ^ ")"
  | Arr (n, i) -> "(arr " ^ name n ^ " " ^ enc i ^ ")"
  | TableMax (n, b) -> "(tmax " ^ name n ^ " " ^ enc b ^ ")"
  | IfLt (x, y, a, b) -> "(if " ^ enc x ^ " " ^ enc y ^ " " ^ enc a ^ " " ^ enc b ^ ")"
  (* A bounded sum never crosses the pipe: `canon` abstracts it as an opaque atom first (below),
     which is exactly what the normaliser did with it — a `Σ` is a resource-column atom, not an
     index — and the one Lean carrier has no binder (plan §9). *)
  | Sum _ -> raise (Refused "a bounded sum is abstracted before encoding")
  | RecBand _ -> raise (Refused "a record band has no index image")

let enc_idx = enc
let enc_gexpr = enc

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

let bad what = raise (Refused ("nexpr_canon protocol: " ^ what))

(* One decoder for the one type. *)
let rec dec (toks : string list) : expr * string list =
  match toks with
  | "(" :: "v" :: n :: ")" :: rest -> (Var n, rest)
  | "(" :: "l" :: n :: ")" :: rest -> (Lit (int_of_string n), rest)
  | "(" :: op :: rest ->
      let binary mk =
        let x, r1 = dec rest in
        let y, r2 = dec r1 in
        (match r2 with ")" :: r3 -> (mk x y, r3) | _ -> bad ("missing `)` after " ^ op)) in
      (match op with
       | "+" -> binary (fun a b -> Add (a, b)) | "-" -> binary (fun a b -> Sub (a, b))
       | "*" -> binary (fun a b -> Mul (a, b)) | "/" -> binary (fun a b -> Div (a, b))
       | "^" -> binary (fun a b -> Pow (a, b)) | "%" -> binary (fun a b -> Mod (a, b))
       | "arr" | "tmax" ->
           (match rest with
            | n :: r1 -> let i, r2 = dec r1 in
                (match r2 with
                 | ")" :: r3 -> ((if op = "arr" then Arr (n, i) else TableMax (n, i)), r3)
                 | _ -> bad ("missing `)` after " ^ op))
            | _ -> bad (op ^ " needs a name"))
       | "if" ->
           let x, r1 = dec rest in
           let y, r2 = dec r1 in
           let p, r3 = dec r2 in
           let q, r4 = dec r3 in
           (match r4 with ")" :: r5 -> (IfLt (x, y, p, q), r5) | _ -> bad "missing `)` after if")
       | _ -> bad ("unknown operator " ^ op))
  | t :: _ -> bad ("unexpected token " ^ t)
  | [] -> bad "unexpected end of answer"

let decode (answer : string) : expr =
  match dec (tokenize answer) with
  | t, [] -> t
  | _, tok :: _ -> bad ("trailing token " ^ tok)

(* ── the API ──────────────────────────────────────────────────────────────── *)

(** The canonical re-spelling — `IdxExpr.canon` / `GExpr.canon`; an expression with no index
    image (a record band) comes back unchanged. *)
(* ★ A BOUNDED SUM IS AN OPAQUE ATOM.  The normaliser never rewrote inside a `Σ` (it was an atom
   of the normal form, with its bound and body normalised); the one Lean carrier has no binder,
   so the abstraction moves here: each sum becomes a fresh placeholder variable `#sumK` — `#`
   cannot occur in a surface identifier, so no name in the expression collides — its bound and
   body are canonicalised on their own, and the placeholder is put back as a TREE after decoding.
   Value preservation is the atom argument of the normal form itself: the answer is valid for
   every assignment of the atoms, in particular for the sum's value. *)
let rec canon (e : expr) : expr =
  let sums : (string * expr) list ref = ref [] in
  let rec abstract = function
    | Sum (v, bd, b) ->
        let nm = Printf.sprintf "#sum%d" (List.length !sums) in
        sums := (nm, Sum (v, canon bd, canon b)) :: !sums;
        Var nm
    | Add (a, b) -> Add (abstract a, abstract b)
    | Sub (a, b) -> Sub (abstract a, abstract b)
    | Mul (a, b) -> Mul (abstract a, abstract b)
    | Pow (a, b) -> Pow (abstract a, abstract b)
    | Div (a, b) -> Div (abstract a, abstract b)
    | Mod (a, b) -> Mod (abstract a, abstract b)
    | Arr (n, i) -> Arr (n, abstract i)
    | TableMax (n, b) -> TableMax (n, abstract b)
    | IfLt (x, y, a, b) -> IfLt (abstract x, abstract y, abstract a, abstract b)
    | (Lit _ | Var _ | RecBand _) as x -> x in
  let rec restore = function
    | Var nm when List.mem_assoc nm !sums -> List.assoc nm !sums
    | Add (a, b) -> Add (restore a, restore b)
    | Sub (a, b) -> Sub (restore a, restore b)
    | Mul (a, b) -> Mul (restore a, restore b)
    | Pow (a, b) -> Pow (restore a, restore b)
    | Div (a, b) -> Div (restore a, restore b)
    | Mod (a, b) -> Mod (restore a, restore b)
    | Arr (n, i) -> Arr (n, restore i)
    | TableMax (n, b) -> TableMax (n, restore b)
    | IfLt (x, y, a, b) -> IfLt (restore x, restore y, restore a, restore b)
    | (Lit _ | Var _ | Sum _ | RecBand _) as x -> x in
  match enc (abstract e) with
  | exception Refused _ -> e
  | req -> restore (decode (ok (ask ("norm " ^ req))))

let canon_idx = canon
let canon_gexpr = canon

(** The conservative order `Poly.le?`. *)
let le_idx (a : expr) (b : expr) : bool = ok (ask ("le " ^ enc a ^ " " ^ enc b)) = "true"

(** `norm a = norm b`. *)
let eq_idx (a : expr) (b : expr) : bool = ok (ask ("eq " ^ enc a ^ " " ^ enc b)) = "true"

(** Is the service reachable?  Starts it if it is not running. *)
let available () : bool = try ok (ask "ping") = "pong" with _ -> false
