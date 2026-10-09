(* Evaluate the `requires` of a `.qec` at one concrete point.

     check_qec_requires FILE.qec --inputs FILE [--limit N]

   Every conjunct of every unit's `requires` line (a gadget's carried precondition, `Requires`;
   a program's, if a `.qec` states one) is evaluated with the compiler's own index evaluator
   (`Gexpr.idx_eval`) at the inputs, and reported as one of

     holds                the conjunct is true at the inputs
     fails                it is false, at the printed point
     not decidable here   this tool cannot decide it at the inputs; it is never counted as true

   The inputs file is the VM's `--inputs` format (ftq_vm/SYMBOLIC_OCAML.md): one binding per
   line, `n=3`, `T=[2,7,3]`, `T=bound[extent,lower,upper]`; `#` starts a comment.  The file's
   own `witness` scalars are bound too, and an input may not rebind one.

   What is decided, and how:
   - a conjunct over the program's parameters and tables is evaluated once;
   - a conjunct that mentions the gadget's formals is evaluated at every call of the gadget
     reached from the program at the inputs (loops enumerated, a call under a runtime guard
     taken); with no call it holds vacuously, and the report says so;
   - a quantifier `∀ v < B` is enumerated only when its range, and the points of the conjunct
     in all, are at most the limit (10^6 unless `--limit`);
   - a conjunct over formals of a gadget whose calls could not all be enumerated is evaluated
     once per call site of the gadget in the text, when every site passes those formals CLOSED
     arguments (naming only the inputs): each site gives them one value at every call.

   What is not decidable here: a quantifier over a larger range; any read of a `bound[...]`
   table (it stands for every table within its bounds, so no value is known); a name no input
   binds; a value outside OCaml's machine integers; a conjunct outside the clause language of
   `Requires` (the `.qec` reader drops it; it is listed here); calls that could not all be
   enumerated, unless every call site passes closed arguments (above; a conjunct false at such a
   site is not decidable here, since the site may not be reached).

   Exit status: 0 every conjunct holds; 1 a conjunct fails; 3 none fails and one is not
   decidable here; 2 a usage or input error. *)
open Formalrv_compile
open Gexpr

exception Undecidable of string
let undecidable fmt = Printf.ksprintf (fun s -> raise (Undecidable s)) fmt

type cell = Small of int | Big
type input = Scalar of cell | Table of cell array | Bounded of int option * string * string

let fail_input fmt = Printf.ksprintf (fun s -> prerr_endline ("check_qec_requires: " ^ s); exit 2) fmt

let natural (what : string) (s : string) : cell =
  let s = String.trim s in
  if s = "" || not (String.for_all (fun c -> c >= '0' && c <= '9') s) then
    fail_input "%s: `%s` is not a decimal natural number" what s;
  match int_of_string_opt s with Some v -> Small v | None -> Big

let read_inputs (path : string) : (string, input) Hashtbl.t =
  let t = Hashtbl.create 64 in
  List.iteri (fun i line ->
    let line = String.trim (List.hd (String.split_on_char '#' line)) in
    if line <> "" then begin
      let at = Printf.sprintf "%s:%d" path (i + 1) in
      let name, value = match String.index_opt line '=' with
        | Some k -> String.trim (String.sub line 0 k), String.trim (String.sub line (k + 1) (String.length line - k - 1))
        | None -> fail_input "%s: expected NAME=VALUE" at in
      if name = "" then fail_input "%s: a binding needs a name" at;
      if Hashtbl.mem t name then fail_input "%s: duplicate input `%s`" at name;
      let inner prefix =
        let n = String.length value and p = String.length prefix in
        if n < p + 1 || value.[n - 1] <> ']' then fail_input "%s: missing `]`" at;
        List.map String.trim (String.split_on_char ',' (String.sub value p (n - p - 1))) in
      let starts p = String.length value >= String.length p && String.sub value 0 (String.length p) = p in
      Hashtbl.replace t name
        (if starts "bound[" then
           (match inner "bound[" with
            | [ extent; lower; upper ] ->
                ignore (natural at lower); ignore (natural at upper);
                Bounded ((match natural at extent with Small v -> Some v | Big -> None), lower, upper)
            | _ -> fail_input "%s: a bounded table is bound[extent,lower,upper]" at)
         else if starts "[" then
           Table (Array.of_list (List.map (natural at) (match inner "[" with [ "" ] -> [] | l -> l)))
         else Scalar (natural at value))
    end) (String.split_on_char '\n' (Artifact_io.read_file path));
  t

(* The `requires` text of each unit, as written: `Qec_text_input` keeps only the conjuncts in
   the clause language, and a dropped conjunct must still be reported. *)
let requires_lines (text : string) : (string * string) list =
  let unit_of (l : string) : string option =
    let starts p = String.length l >= String.length p && String.sub l 0 (String.length p) = p in
    if starts "gadget " then
      let s = String.sub l 7 (String.length l - 7) in
      let stop = List.fold_left (fun acc c -> match String.index_opt s c with
        | Some i -> min acc i | None -> acc) (String.length s) [ '['; '('; ':' ] in
      Some (String.trim (String.sub s 0 stop))
    else if starts "program" then Some "program"
    else None in
  let rec go current acc = function
    | [] -> List.rev acc
    | l :: rest ->
        let l = if l <> "" && l.[String.length l - 1] = '\r' then String.sub l 0 (String.length l - 1) else l in
        if l <> "" && l.[0] <> ' ' && l.[0] <> '\t' then go (unit_of l) acc rest
        else
          let t = String.trim l in
          (match current with
           | Some u when String.length t > 9 && String.sub t 0 9 = "requires " ->
               go current ((u, String.sub t 9 (String.length t - 9)) :: acc) rest
           | _ -> go current acc rest) in
  go None [] (String.split_on_char '\n' text)

type verdict = Holds of string | Fails of string | Unknown of string

let rec vars_of (e : idx) : string list = match e with
  | Lit _ -> []
  | Var v -> [ v ]
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> vars_of a @ vars_of b
  | Arr (_, a) | TableMax (_, a) -> vars_of a
  | IfLt (a, b, c, d) -> vars_of a @ vars_of b @ vars_of c @ vars_of d
  | RecBand (a, b, c) -> vars_of a @ vars_of b @ vars_of c
  | Sum (w, n, b) -> vars_of n @ List.filter (fun v -> v <> w) (vars_of b)

let () =
  let qec, inputs, limit =
    let rec go qec inputs limit = function
      | [] -> (qec, inputs, limit)
      | "--inputs" :: p :: rest -> go qec (Some p) limit rest
      | "--limit" :: n :: rest -> go qec inputs (int_of_string n) rest
      | p :: rest when qec = None -> go (Some p) inputs limit rest
      | _ -> (None, None, limit) in
    match (try go None None 1_000_000 (List.tl (Array.to_list Sys.argv)) with _ -> (None, None, 0)) with
    | Some q, Some i, l when l >= 1 -> (q, i, l)
    | _ -> prerr_endline "usage: check_qec_requires FILE.qec --inputs FILE [--limit N]"; exit 2 in
  let text = Artifact_io.read_file qec in
  let file = try Qec_text_input.parse text
    with e -> fail_input "%s does not parse as a .qec: %s" qec (Printexc.to_string e) in
  let bound = read_inputs inputs in
  List.iter (fun (name, v) ->
    if Hashtbl.mem bound name then fail_input "the input `%s` rebinds a witness scalar of the .qec" name;
    Hashtbl.replace bound name (Scalar (Small v))) file.Qec_ast.witness;
  (* the evaluator's environment: locals, then the inputs; `T[i]` is a table read *)
  let lookup (locals : (string * int) list) (name : string) : int =
    match List.assoc_opt name locals with
    | Some v -> v
    | None ->
        let small what = function
          | Small v -> v
          | Big -> undecidable "%s is outside the evaluator's machine integers" what in
        match String.index_opt name '[' with
        | Some i when name.[String.length name - 1] = ']' ->
            let t = String.sub name 0 i in
            let k = int_of_string (String.sub name (i + 1) (String.length name - i - 2)) in
            (match Hashtbl.find_opt bound t with
             | Some (Table cells) ->
                 if k < 0 || k >= Array.length cells then
                   undecidable "%s is outside the supplied table (%d entries)" name (Array.length cells);
                 small name cells.(k)
             | Some (Bounded (_, lower, upper)) ->
                 undecidable "`%s` is a bound[...] table (every table with entries in [%s, %s]): no value of %s is an input"
                   t lower upper name
             | Some (Scalar _) -> undecidable "`%s` is a scalar input, read as a table" t
             | None -> undecidable "no input binds the table `%s`" t)
        | _ ->
            (match Hashtbl.find_opt bound name with
             | Some (Scalar c) -> small ("the input `" ^ name ^ "`") c
             | Some _ -> undecidable "`%s` is a table input, read as a scalar" name
             | None -> undecidable "no input binds `%s`" name) in
  let points = ref 0 in
  let rec eval (locals : (string * int) list) (e : idx) : int =
    (* a sum or a table maximum is itself an enumeration *)
    let rec guard (e : idx) = match e with
      | Lit _ | Var _ -> ()
      | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> guard a; guard b
      | Arr (_, a) -> guard a
      | TableMax (t, n) | Sum (t, n, _) ->
          let upper = eval locals n in
          if upper > limit then
            undecidable "%s over %d entries, more than the limit %d"
              (match e with TableMax _ -> "a maximum of `" ^ t ^ "`" | _ -> "a sum") upper limit
      | IfLt _ | RecBand _ -> undecidable "an expression with no index image" in
    guard e;
    try idx_eval (lookup locals) e with
    | Refused m -> undecidable "the evaluator refused: %s" m
    | Failure m -> undecidable "the evaluator failed: %s" m in
  let rel_holds (r : Requires.rel) a b = match r with
    | Requires.Lt -> a < b | Requires.Le -> a <= b | Requires.Ne -> a <> b | Requires.Eq -> a = b in
  let show locals = String.concat ", " (List.map (fun (v, x) -> Printf.sprintf "%s=%d" v x) (List.rev locals)) in
  (* one clause under [locals]: every point of its quantifiers *)
  let clause_at (locals : (string * int) list) (c : Requires.clause) : verdict =
    let unknown = ref None in
    let atom locals (a : Requires.atom) = rel_holds a.Requires.rel (eval locals a.Requires.lhs) (eval locals a.Requires.rhs) in
    let exception Counter of string in
    let stop = ref false in
    let point locals =
      incr points;
      if !points > limit then (stop := true; undecidable "more than %d points to enumerate" limit);
      if List.for_all (atom locals) c.Requires.premise then begin
        let later = ref None in
        let ok = List.exists (fun a ->
          try atom locals a with Undecidable m -> (if !later = None then later := Some m); false) c.Requires.disj in
        if not ok then
          match !later with
          | Some m -> raise (Undecidable m)
          | None ->
              raise (Counter (Printf.sprintf "%s%s"
                (match List.filter (fun (v, _) -> List.mem_assoc v c.Requires.qvars) locals with
                 | [] -> "" | bound -> "at " ^ show bound ^ ": ")
                (String.concat " and " (List.map (fun (a : Requires.atom) ->
                   Printf.sprintf "%d %s %d is false" (eval locals a.Requires.lhs) (Requires.rel_text a.Requires.rel)
                     (eval locals a.Requires.rhs)) c.Requires.disj))))
      end in
    let rec quantify locals = function
      | [] -> (try point locals with Undecidable m -> if !unknown = None then unknown := Some m)
      | (v, b) :: rest ->
          (match eval locals b with
           | exception Undecidable m -> if !unknown = None then unknown := Some m
           | upper ->
               if upper > limit then begin
                 if !unknown = None then
                   unknown := Some (Printf.sprintf "the quantifier over %s < %d has more than %d values: not decided by enumeration"
                                      v upper limit)
               end else
                 let i = ref 0 in
                 while !i < upper && not !stop do
                   quantify ((v, !i) :: locals) rest; incr i
                 done) in
    match quantify locals c.Requires.qvars with
    | () -> (match !unknown with Some m -> Unknown m | None -> Holds "")
    | exception Counter m -> Fails m in
  (* ---- the calls reached from the program at the inputs ---- *)
  let gadget name = List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) file.Qec_ast.gadgets in
  let instances : (string, (string * int) list list) Hashtbl.t = Hashtbl.create 16 in
  let unreached : (string, string) Hashtbl.t = Hashtbl.create 16 in
  let seen : (string * int list, unit) Hashtbl.t = Hashtbl.create 1024 in
  let sites = ref 0 in
  let rec callees (p : Qec_ast.prog) : string list = match p with
    | Qec_ast.Skip | Qec_ast.Stmt _ -> []
    | Qec_ast.Seq (a, b) -> callees a @ callees b
    | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> callees b
    | Qec_ast.Call (n, _) -> [ n ] in
  (* every gadget a body may call, itself included through its callees *)
  let reach (p : Qec_ast.prog) : string list =
    let out = ref [] in
    let rec add n = if not (List.mem n !out) then begin
        out := n :: !out;
        match gadget n with Some g -> List.iter add (callees g.Qec_ast.gbody) | None -> ()
      end in
    List.iter add (callees p); !out in
  let lose (p : Qec_ast.prog) (why : string) =
    List.iter (fun n -> if not (Hashtbl.mem unreached n) then Hashtbl.replace unreached n why) (reach p) in
  let rec walk (locals : (string * int) list) (p : Qec_ast.prog) : unit = match p with
    | Qec_ast.Skip | Qec_ast.Stmt _ -> ()
    | Qec_ast.Seq (a, b) -> walk locals a; walk locals b
    | Qec_ast.Guard (_, b) -> walk locals b
    | Qec_ast.ForRange (v, lo, hi, b) ->
        if callees b <> [] then
          (match eval locals lo, eval locals hi with
           | exception Undecidable m -> lose b ("a call under a loop whose bounds are not decided: " ^ m)
           | lo, hi ->
               if hi - lo > limit then
                 lose b (Printf.sprintf "a call under a loop of %d trips, more than the limit %d" (hi - lo) limit)
               else for i = lo to hi - 1 do
                   if !sites <= limit then walk ((v, i) :: locals) b
                 done)
    | Qec_ast.Call (n, args) ->
        (match gadget n with
         | None -> ()
         | Some g ->
             let rec zip fs xs = match fs, xs with
               | Qec_ast.FIdx f :: fs', x :: xs' -> (f, x) :: zip fs' xs'
               | _ :: fs', _ :: xs' -> zip fs' xs'
               | _ -> [] in
             (match List.map (fun (f, x) -> (f, eval locals x)) (zip g.Qec_ast.gformals args) with
              | exception Undecidable m -> lose p ("a call whose arguments are not decided: " ^ m)
              | env ->
                  let key = (n, List.map snd env) in
                  if not (Hashtbl.mem seen key) then begin
                    Hashtbl.replace seen key ();
                    incr sites;
                    if !sites > limit then lose p (Printf.sprintf "more than %d distinct calls" limit)
                    else begin
                      Hashtbl.replace instances n (env :: Option.value ~default:[] (Hashtbl.find_opt instances n));
                      walk (List.rev env) g.Qec_ast.gbody
                    end
                  end)) in
  walk [] file.Qec_ast.body;
  (* ---- the call sites, for a gadget whose calls were not all enumerated ---- *)
  (* Every call of a gadget is made at one of its call sites in the text.  At a site whose arguments for some
     formals are CLOSED (they name no formal of the calling unit and no loop variable around the site, only the
     program's inputs), those formals take one value at every call made there.  So a conjunct over such formals
     holds at every call when it holds at every site, reached or not (a site the inputs never reach only adds
     points).  A conjunct false at a site is not reported as failing: the site may not be reached. *)
  let sites : (string, (string * (string * idx) list * string list) list) Hashtbl.t = Hashtbl.create 64 in
  let rec collect caller around (p : Qec_ast.prog) = match p with
    | Qec_ast.Skip | Qec_ast.Stmt _ -> ()
    | Qec_ast.Seq (a, b) -> collect caller around a; collect caller around b
    | Qec_ast.ForRange (v, _, _, b) -> collect caller (v :: around) b
    | Qec_ast.Guard (_, b) -> collect caller around b
    | Qec_ast.Call (n, args) ->
        (match gadget n with
         | None -> ()
         | Some g ->
             let rec zip fs xs = match fs, xs with
               | Qec_ast.FIdx f :: fs', x :: xs' -> (f, x) :: zip fs' xs'
               | _ :: fs', _ :: xs' -> zip fs' xs'
               | _ -> [] in
             Hashtbl.replace sites n ((caller, zip g.Qec_ast.gformals args, around)
                                      :: Option.value ~default:[] (Hashtbl.find_opt sites n))) in
  List.iter (fun (g : Qec_ast.gadget) ->
    collect g.Qec_ast.gname (Qec_call_arguments.scalar_names g.Qec_ast.gformals) g.Qec_ast.gbody) file.Qec_ast.gadgets;
  collect "program" [] file.Qec_ast.body;
  (* the values of [formals] at each call site of [u], when every site's arguments for them are closed *)
  let closed_sites (u : string) (formals : string list) : (string * (string * int) list) list option =
    let at_site (caller, args, around) =
      let closed = List.filter_map (fun f -> match List.assoc_opt f args with
          | Some a when not (List.exists (fun v -> List.mem v around) (vars_of a)) -> Some (f, a)
          | _ -> None) formals in
      if List.length closed <> List.length formals then None
      else match List.map (fun (f, a) -> (f, eval [] a)) closed with
        | exception Undecidable _ -> None
        | env -> Some (caller, env) in
    match Hashtbl.find_opt sites u with
    | None | Some [] -> None
    | Some ss ->
        let decided = List.filter_map at_site ss in
        if List.length decided = List.length ss then Some decided else None in
  (* ---- the report ---- *)
  let n_holds = ref 0 and n_fails = ref 0 and n_unknown = ref 0 in
  let print tag text note =
    Printf.printf "  %-19s %s%s\n" tag text (if note = "" then "" else "\n  " ^ String.make 20 ' ' ^ "[" ^ note ^ "]") in
  let report text = function
    | Holds note -> incr n_holds; print "holds" text note
    | Fails note -> incr n_fails; print "fails" text note
    | Unknown note -> incr n_unknown; print "not decidable here" text note in
  Printf.printf "check_qec_requires: %s at %s (limit %d)\n" qec inputs limit;
  let lines = requires_lines text in
  let units = List.map (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname) file.Qec_ast.gadgets @ [ "program" ] in
  List.iter (fun u ->
    match List.filter_map (fun (n, t) -> if n = u then Some t else None) lines with
    | [] -> Printf.printf "%s: no requires\n" u
    | texts ->
        let formals = match gadget u with
          | Some g -> Qec_call_arguments.scalar_names g.Qec_ast.gformals | None -> [] in
        let conjuncts = List.concat_map (Requires.split_top Requires.conj) texts in
        Printf.printf "%s: %d conjunct%s\n" u (List.length conjuncts) (if List.length conjuncts = 1 then "" else "s");
        List.iter (fun raw ->
          let raw = String.trim raw in
          match Requires.parse_clause [] raw with
          | None -> report raw (Unknown "outside the clause language of Requires; the .qec reader drops this conjunct")
          | Some clauses ->
              List.iter (fun (c : Requires.clause) ->
                let shown = Requires.clause_text c in
                points := 0;
                let quantified = List.map fst c.Requires.qvars in
                let free = List.sort_uniq compare (List.filter (fun v -> not (List.mem v quantified))
                  (List.concat_map (fun (a : Requires.atom) -> vars_of a.Requires.lhs @ vars_of a.Requires.rhs)
                     (c.Requires.premise @ c.Requires.disj)
                   @ List.concat_map (fun (_, b) -> vars_of b) c.Requires.qvars)) in
                let of_formals = List.filter (fun v -> List.mem v formals) free in
                if of_formals = [] then report shown (clause_at [] c)
                else begin
                  (* at every call of the gadget reached from the program *)
                  let calls = Option.value ~default:[] (Hashtbl.find_opt instances u) in
                  let verdicts = List.map (fun env -> (env, clause_at (List.rev env) c)) calls in
                  let at env = "at the call " ^ u ^ "(" ^ show (List.rev env) ^ ")" in
                  match List.find_opt (fun (_, v) -> match v with Fails _ -> true | _ -> false) verdicts with
                  | Some (env, Fails m) -> report shown (Fails (at env ^ ": " ^ m))
                  | _ ->
                      match Hashtbl.find_opt unreached u,
                            List.find_opt (fun (_, v) -> match v with Unknown _ -> true | _ -> false) verdicts with
                      | Some why, _ ->
                          let unknown = "not every call of `" ^ u ^ "` was enumerated: " ^ why in
                          (match closed_sites u of_formals with
                           | None -> report shown (Unknown unknown)
                           | Some ss ->
                               let vs = List.map (fun (caller, env) -> (caller, env, clause_at (List.rev env) c)) ss in
                               match List.find_opt (fun (_, _, v) -> match v with Holds _ -> false | _ -> true) vs with
                               | None ->
                                   report shown (Holds (Printf.sprintf
                                     "at every call site of `%s` (%d), whose arguments for %s are closed (%s)"
                                     u (List.length ss) (String.concat ", " of_formals) unknown))
                               | Some (caller, env, Fails m) ->
                                   report shown (Unknown (Printf.sprintf
                                     "false at a call site in `%s` whose arguments are closed (%s): %s; that site may not be reached (%s)"
                                     caller (show (List.rev env)) m unknown))
                               | Some (caller, env, v) ->
                                   report shown (Unknown (Printf.sprintf "at a call site in `%s` whose arguments are closed (%s): %s (%s)"
                                     caller (show (List.rev env)) (match v with Unknown m | Fails m | Holds m -> m) unknown)))
                      | None, Some (env, Unknown m) -> report shown (Unknown (at env ^ ": " ^ m))
                      | None, _ ->
                          report shown (Holds (if calls = [] then
                              "vacuous: `" ^ u ^ "` is not called from the program at these inputs"
                            else Printf.sprintf "at the %d distinct call%s of `%s` from the program" (List.length calls)
                                (if List.length calls = 1 then "" else "s") u))
                end) clauses) conjuncts) units;
  Printf.printf "summary: %d hold, %d fail, %d not decidable here\n" !n_holds !n_fails !n_unknown;
  exit (if !n_fails > 0 then 1 else if !n_unknown > 0 then 3 else 0)
