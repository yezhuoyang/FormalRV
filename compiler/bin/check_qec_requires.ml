(* Evaluate the `requires` of a `.qec` at one concrete point.

     check_qec_requires FILE.qec --inputs FILE [--limit N]

   Every conjunct of every unit's `requires` line (a gadget's carried precondition, `Requires`;
   a program's, if a `.qec` states one) is evaluated with the compiler's own index evaluator
   (`Gexpr.idx_eval_z`, sharing `idx_eval`'s expression traversal) at the inputs,
   and reported as one of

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
   - a conjunct over formals of a gadget whose calls could not all be enumerated is evaluated on
     the values those formals take over the gadget's call sites: a site's arguments for them read
     formals of the calling unit (whose values are found the same way) and indices of loops around
     the site, and only those loops are enumerated; a loop around the site that runs no trip
     leaves the site out.  The set contains the values at the calls made, so a conjunct true on
     all of it holds; one false somewhere in it is not decidable here (a guard may keep the call
     from being made);
   - what is still open is proved at every call site where it can be: from the calling unit's
     own `requires` (its quantified conjuncts at the indices in scope), the ranges of the loops
     around the site and the values of the scalar inputs, for every value of the other names,
     with the staged compiler's provers.  Such a proof holds at the calls when the calling units'
     own conjuncts hold: it is counted only when every conjunct of every such caller holds, by
     evaluation or by a proof that is counted in turn (the last line of the report counts them).

   What is not decidable here: a quantifier over a larger range; any read of a `bound[...]`
   table (it stands for every table within its bounds, so no value is known); a name no input
   binds; arithmetic exceeding the evaluator's explicit million-bit ceiling;
   a conjunct outside the clause language of
   `Requires` (the `.qec` reader drops it; it is listed here); calls that could not all be
   enumerated, unless the values over the call sites or a proof at the call sites decide it
   (above).

   Exit status: 0 every conjunct holds; 1 a conjunct fails; 3 none fails and one is not
   decidable here; 2 a usage or input error. *)
open Formalrv_compile
open Gexpr

exception Undecidable of string

let undecidable fmt = Printf.ksprintf (fun s -> raise (Undecidable s)) fmt

type input = Scalar of Z.t | Table of Z.t array | Bounded of Z.t * string * string

let fail_input fmt =
  Printf.ksprintf
    (fun s ->
      prerr_endline ("check_qec_requires: " ^ s);
      exit 2)
    fmt

let natural (what : string) (s : string) : Z.t =
  let s = String.trim s in
  if s = "" || not (String.for_all (fun c -> c >= '0' && c <= '9') s) then
    fail_input "%s: `%s` is not a decimal natural number" what s;
  if String.length s > 1_000_000 then fail_input "%s: input exceeds the evaluator's size limit" what;
  let value = Z.of_string s in
  if Z.numbits value > 1_000_000 then fail_input "%s: input exceeds the evaluator's million-bit limit" what;
  value

let read_inputs (path : string) : (string, input) Hashtbl.t =
  let t = Hashtbl.create 64 in
  List.iteri
    (fun i line ->
      let line = String.trim (List.hd (String.split_on_char '#' line)) in
      if line <> "" then begin
        let at = Printf.sprintf "%s:%d" path (i + 1) in
        let name, value =
          match String.index_opt line '=' with
          | Some k ->
              ( String.trim (String.sub line 0 k),
                String.trim (String.sub line (k + 1) (String.length line - k - 1)) )
          | None -> fail_input "%s: expected NAME=VALUE" at
        in
        if name = "" then fail_input "%s: a binding needs a name" at;
        if Hashtbl.mem t name then fail_input "%s: duplicate input `%s`" at name;
        let inner prefix =
          let n = String.length value and p = String.length prefix in
          if n < p + 1 || value.[n - 1] <> ']' then fail_input "%s: missing `]`" at;
          List.map String.trim (String.split_on_char ',' (String.sub value p (n - p - 1)))
        in
        let starts p = String.length value >= String.length p && String.sub value 0 (String.length p) = p in
        Hashtbl.replace t name
          (if starts "bound[" then
             match inner "bound[" with
             | [ extent; lower; upper ] ->
                 if Z.gt (natural at lower) (natural at upper) then
                   fail_input "%s: bounded table lower endpoint exceeds its upper endpoint" at;
                 Bounded (natural at extent, lower, upper)
             | _ -> fail_input "%s: a bounded table is bound[extent,lower,upper]" at
           else if starts "[" then
             Table (Array.of_list (List.map (natural at) (match inner "[" with [ "" ] -> [] | l -> l)))
           else Scalar (natural at value))
      end)
    (String.split_on_char '\n' (Artifact_io.read_file path));
  t

(* The `requires` text of each unit, as written: `Qec_text_input` keeps only the conjuncts in
   the clause language, and a dropped conjunct must still be reported. *)
let requires_lines (text : string) : (string * string) list =
  let unit_of (l : string) : string option =
    let starts p = String.length l >= String.length p && String.sub l 0 (String.length p) = p in
    if starts "gadget " then
      let s = String.sub l 7 (String.length l - 7) in
      let stop =
        List.fold_left
          (fun acc c -> match String.index_opt s c with Some i -> min acc i | None -> acc)
          (String.length s) [ '['; '('; ':' ]
      in
      Some (String.trim (String.sub s 0 stop))
    else if starts "program" then Some "program"
    else None
  in
  let rec go current acc = function
    | [] -> List.rev acc
    | l :: rest -> (
        let l =
          if l <> "" && l.[String.length l - 1] = '\r' then String.sub l 0 (String.length l - 1) else l
        in
        if l <> "" && l.[0] <> ' ' && l.[0] <> '\t' then go (unit_of l) acc rest
        else
          let t = String.trim l in
          match current with
          | Some u when String.length t > 9 && String.sub t 0 9 = "requires " ->
              go current ((u, String.sub t 9 (String.length t - 9)) :: acc) rest
          | _ -> go current acc rest)
  in
  go None [] (String.split_on_char '\n' text)

type verdict = Holds of string | Fails of string | Unknown of string

let rec vars_of (e : idx) : string list =
  match e with
  | Lit _ -> []
  | Var v -> [ v ]
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) -> vars_of a @ vars_of b
  | Arr (_, a) | TableMax (_, a) -> vars_of a
  | IfLt (a, b, c, d) -> vars_of a @ vars_of b @ vars_of c @ vars_of d
  | RecBand (a, b, c) -> vars_of a @ vars_of b @ vars_of c
  | Sum (w, n, b) -> vars_of n @ List.filter (fun v -> v <> w) (vars_of b)

let () = Refusal.report_uncaught "check_qec_requires"

let () =
  let qec, inputs, limit =
    let rec go qec inputs limit = function
      | [] -> (qec, inputs, limit)
      | "--inputs" :: p :: rest -> go qec (Some p) limit rest
      | "--limit" :: n :: rest -> go qec inputs (int_of_string n) rest
      | p :: rest when qec = None -> go (Some p) inputs limit rest
      | _ -> (None, None, limit)
    in
    match try go None None 1_000_000 (List.tl (Array.to_list Sys.argv)) with _ -> (None, None, 0) with
    | Some q, Some i, l when l >= 1 -> (q, i, l)
    | _ ->
        prerr_endline "usage: check_qec_requires FILE.qec --inputs FILE [--limit N]";
        exit 2
  in
  let text = Artifact_io.read_file qec in
  let file =
    try Qec_text_input.parse text
    with e -> fail_input "%s does not parse as a .qec: %s" qec (Refusal.message e)
  in
  let bound = read_inputs inputs in
  List.iter
    (fun (name, v) ->
      if Hashtbl.mem bound name then fail_input "the input `%s` rebinds a witness scalar of the .qec" name;
      Hashtbl.replace bound name (Scalar (Z.of_int v)))
    file.Qec_ast.witness;
  (* the evaluator's environment: locals, then the inputs; `T[i]` is a table read *)
  let lookup (locals : (string * Z.t) list) (name : string) : Z.t =
    match List.assoc_opt name locals with
    | Some v -> v
    | None -> (
        match String.index_opt name '[' with
        | Some i when name.[String.length name - 1] = ']' -> (
            let t = String.sub name 0 i in
            let k = Z.of_string (String.sub name (i + 1) (String.length name - i - 2)) in
            match Hashtbl.find_opt bound t with
            | Some (Table cells) ->
                if Z.sign k < 0 || Z.geq k (Z.of_int (Array.length cells)) then
                  undecidable "%s is outside the supplied table (%d entries)" name (Array.length cells);
                cells.(Z.to_int k)
            | Some (Bounded (_, lower, upper)) ->
                undecidable
                  "`%s` is a bound[...] table (every table with entries in [%s, %s]): no value of %s is an \
                   input"
                  t lower upper name
            | Some (Scalar _) -> undecidable "`%s` is a scalar input, read as a table" t
            | None -> undecidable "no input binds the table `%s`" t)
        | _ -> (
            match Hashtbl.find_opt bound name with
            | Some (Scalar c) -> c
            | Some _ -> undecidable "`%s` is a table input, read as a scalar" name
            | None -> undecidable "no input binds `%s`" name))
  in
  let points = ref 0 in
  let eval (locals : (string * Z.t) list) (e : idx) : Z.t =
    try idx_eval_z ~limit (lookup locals) e with
    | Refused m -> undecidable "the evaluator refused: %s" m
    | Failure m -> undecidable "the evaluator failed: %s" m
  in
  let rel_holds (r : Requires.rel) a b =
    match r with
    | Requires.Lt -> Z.lt a b
    | Requires.Le -> Z.leq a b
    | Requires.Ne -> not (Z.equal a b)
    | Requires.Eq -> Z.equal a b
  in
  let show locals =
    String.concat ", " (List.map (fun (v, x) -> Printf.sprintf "%s=%s" v (Z.to_string x)) (List.rev locals))
  in
  (* one clause under [locals]: every point of its quantifiers *)
  let clause_at (locals : (string * Z.t) list) (c : Requires.clause) : verdict =
    let unknown = ref None in
    let atom locals (a : Requires.atom) =
      rel_holds a.Requires.rel (eval locals a.Requires.lhs) (eval locals a.Requires.rhs)
    in
    let exception Counter of string in
    let stop = ref false in
    let point locals =
      incr points;
      if !points > limit then (
        stop := true;
        undecidable "more than %d points to enumerate" limit);
      if List.for_all (atom locals) c.Requires.premise then begin
        let later = ref None in
        let ok =
          List.exists
            (fun a ->
              try atom locals a
              with Undecidable m ->
                if !later = None then later := Some m;
                false)
            c.Requires.disj
        in
        if not ok then
          match !later with
          | Some m -> raise (Undecidable m)
          | None ->
              raise
                (Counter
                   (Printf.sprintf "%s%s"
                      (match List.filter (fun (v, _) -> List.mem_assoc v c.Requires.qvars) locals with
                      | [] -> ""
                      | bound -> "at " ^ show bound ^ ": ")
                      (String.concat " and "
                         (List.map
                            (fun (a : Requires.atom) ->
                              Printf.sprintf "%s %s %s is false"
                                (Z.to_string (eval locals a.Requires.lhs))
                                (Requires.rel_text a.Requires.rel)
                                (Z.to_string (eval locals a.Requires.rhs)))
                            c.Requires.disj))))
      end
    in
    let rec quantify locals = function
      | [] -> ( try point locals with Undecidable m -> if !unknown = None then unknown := Some m)
      | (v, b) :: rest -> (
          match eval locals b with
          | exception Undecidable m -> if !unknown = None then unknown := Some m
          | upper ->
              if Z.gt upper (Z.of_int limit) then begin
                if !unknown = None then
                  unknown :=
                    Some
                      (Printf.sprintf
                         "the quantifier over %s < %s has more than %d values: not decided by enumeration" v
                         (Z.to_string upper) limit)
              end
              else
                let i = ref 0 in
                while !i < Z.to_int upper && not !stop do
                  quantify ((v, Z.of_int !i) :: locals) rest;
                  incr i
                done)
    in
    match quantify locals c.Requires.qvars with
    | () -> ( match !unknown with Some m -> Unknown m | None -> Holds "")
    | exception Counter m -> Fails m
  in
  (* The calls reached from the program at the inputs *)
  let gadget name = List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) file.Qec_ast.gadgets in
  let instances : (string, (string * Z.t) list list) Hashtbl.t = Hashtbl.create 16 in
  let unreached : (string, string) Hashtbl.t = Hashtbl.create 16 in
  let seen : (string * Z.t list, unit) Hashtbl.t = Hashtbl.create 1024 in
  let sites = ref 0 in
  let rec callees (p : Qec_ast.prog) : string list =
    match p with
    | Qec_ast.Skip | Qec_ast.Stmt _ -> []
    | Qec_ast.Seq (a, b) -> callees a @ callees b
    | Qec_ast.ForRange (_, _, _, b) | Qec_ast.Guard (_, b) -> callees b
    | Qec_ast.Call (n, _) -> [ n ]
  in
  (* every gadget a body may call, itself included through its callees *)
  let reach (p : Qec_ast.prog) : string list =
    let out = ref [] in
    let rec add n =
      if not (List.mem n !out) then begin
        out := n :: !out;
        match gadget n with Some g -> List.iter add (callees g.Qec_ast.gbody) | None -> ()
      end
    in
    List.iter add (callees p);
    !out
  in
  let lose (p : Qec_ast.prog) (why : string) =
    List.iter (fun n -> if not (Hashtbl.mem unreached n) then Hashtbl.replace unreached n why) (reach p)
  in
  let rec walk (locals : (string * Z.t) list) (p : Qec_ast.prog) : unit =
    match p with
    | Qec_ast.Skip | Qec_ast.Stmt _ -> ()
    | Qec_ast.Seq (a, b) ->
        walk locals a;
        walk locals b
    | Qec_ast.Guard (_, b) -> walk locals b
    | Qec_ast.ForRange (v, lo, hi, b) -> (
        if callees b <> [] then
          match (eval locals lo, eval locals hi) with
          | exception Undecidable m -> lose b ("a call under a loop whose bounds are not decided: " ^ m)
          | lo, hi ->
              let trips = Z.max Z.zero (Z.sub hi lo) in
              if Z.gt trips (Z.of_int limit) then
                lose b
                  (Printf.sprintf "a call under a loop of %s trips, more than the limit %d"
                     (Z.to_string trips) limit)
              else
                for offset = 0 to Z.to_int trips - 1 do
                  if !sites <= limit then walk ((v, Z.add lo (Z.of_int offset)) :: locals) b
                done)
    | Qec_ast.Call (n, args) -> (
        match gadget n with
        | None -> ()
        | Some g -> (
            let rec zip fs xs =
              match (fs, xs) with
              | Qec_ast.FIdx f :: fs', x :: xs' -> (f, x) :: zip fs' xs'
              | _ :: fs', _ :: xs' -> zip fs' xs'
              | _ -> []
            in
            match List.map (fun (f, x) -> (f, eval locals x)) (zip g.Qec_ast.gformals args) with
            | exception Undecidable m -> lose p ("a call whose arguments are not decided: " ^ m)
            | env ->
                let key = (n, List.map snd env) in
                if not (Hashtbl.mem seen key) then begin
                  Hashtbl.replace seen key ();
                  incr sites;
                  if !sites > limit then lose p (Printf.sprintf "more than %d distinct calls" limit)
                  else begin
                    Hashtbl.replace instances n
                      (env :: Option.value ~default:[] (Hashtbl.find_opt instances n));
                    walk (List.rev env) g.Qec_ast.gbody
                  end
                end))
  in
  walk [] file.Qec_ast.body;
  (* The call sites, for a gadget whose calls were not all enumerated *)
  (* the call sites of each gadget, with the loops around each, innermost first: index, lower bound, upper bound *)
  let site_loops : (string, (string * (string * idx) list * (string * idx * idx) list) list) Hashtbl.t =
    Hashtbl.create 64
  in
  let rec collect caller loops (p : Qec_ast.prog) =
    match p with
    | Qec_ast.Skip | Qec_ast.Stmt _ -> ()
    | Qec_ast.Seq (a, b) ->
        collect caller loops a;
        collect caller loops b
    | Qec_ast.ForRange (v, lo, hi, b) -> collect caller ((v, lo, hi) :: loops) b
    | Qec_ast.Guard (_, b) -> collect caller loops b
    | Qec_ast.Call (n, args) -> (
        match gadget n with
        | None -> ()
        | Some g ->
            let rec zip fs xs =
              match (fs, xs) with
              | Qec_ast.FIdx f :: fs', x :: xs' -> (f, x) :: zip fs' xs'
              | _ :: fs', _ :: xs' -> zip fs' xs'
              | _ -> []
            in
            let bound = zip g.Qec_ast.gformals args in
            Hashtbl.replace site_loops n
              ((caller, bound, loops) :: Option.value ~default:[] (Hashtbl.find_opt site_loops n)))
  in
  List.iter (fun (g : Qec_ast.gadget) -> collect g.Qec_ast.gname [] g.Qec_ast.gbody) file.Qec_ast.gadgets;
  collect "program" [] file.Qec_ast.body;
  (* The values some formals of a gadget take, over all its calls.
     A conjunct reads a few formals.  Their values at a call are decided by the call site's
     arguments for them, which read some formals of the calling unit and some indices of the loops
     around the site; and so on up to the program, where only inputs are left.  So the set of their
     value tuples is computed from the callers' sets, enumerating only the loops whose index an
     argument (or a needed loop's bound) reads: a gadget called a billion times with its record and
     ancilla bases different every time still has few values of `(n, rv_database)`.
     The set is of the sites in the text, reached at the inputs or not, so it contains the values at
     the calls made: a conjunct true on the whole set holds at every call; one false somewhere in it
     is not thereby false at a call.  None: not decided (an argument that does not evaluate, a
     recursion, more tuples than the limit). *)
  let scalars (unit_name : string) : string list =
    match gadget unit_name with Some g -> Qec_call_arguments.scalar_names g.Qec_ast.gformals | None -> []
  in
  let value_memo : (string * string list, (string * Z.t) list list option) Hashtbl.t = Hashtbl.create 64 in
  let rec values (u : string) (fs : string list) : (string * Z.t) list list option =
    let fs = List.sort_uniq compare fs in
    if fs = [] || gadget u = None then Some [ [] ]
    else
      match Hashtbl.find_opt value_memo (u, fs) with
      | Some r -> r
      | None ->
          Hashtbl.replace value_memo (u, fs) None;
          (* a recursion is not decided *)
          let out : ((string * Z.t) list, unit) Hashtbl.t = Hashtbl.create 64 in
          let exception Give_up in
          let at_site (caller, (bound : (string * idx) list), (loops : (string * idx * idx) list)) =
            let exprs =
              List.map
                (fun f -> match List.assoc_opt f bound with Some a -> (f, a) | None -> raise Give_up)
                fs
            in
            (* Every loop around the site has to run a trip for the call to be made, so every loop's
             bounds are read; a loop whose index is read (by an argument, or by the bounds of a loop
             inside it) is enumerated, the others are only tested for a trip.  Outermost first. *)
            let needed = ref (List.concat_map (fun (_, a) -> vars_of a) exprs) in
            let chosen =
              List.map
                (fun (v, lo, hi) ->
                  let enumerate = List.mem v !needed in
                  needed := vars_of lo @ vars_of hi @ !needed;
                  (v, lo, hi, enumerate))
                loops
            in
            let chosen = List.rev chosen in
            let loop_names = List.map (fun (v, _, _) -> v) loops in
            let caller_formals =
              List.filter
                (fun v -> List.mem v (scalars caller) && not (List.mem v loop_names))
                (List.sort_uniq compare !needed)
            in
            match values caller caller_formals with
            | None -> raise Give_up
            | Some envs ->
                List.iter
                  (fun env ->
                    let rec trips locals = function
                      | [] ->
                          let tuple = List.map (fun (f, a) -> (f, eval locals a)) exprs in
                          if not (Hashtbl.mem out tuple) then begin
                            if Hashtbl.length out >= limit then raise Give_up;
                            Hashtbl.replace out tuple ()
                          end
                      | (v, lo, hi, enumerate) :: rest ->
                          let l = eval locals lo and h = eval locals hi in
                          if enumerate then begin
                            let count = Z.max Z.zero (Z.sub h l) in
                            if Z.gt count (Z.of_int limit) then raise Give_up;
                            for offset = 0 to Z.to_int count - 1 do
                              trips ((v, Z.add l (Z.of_int offset)) :: locals) rest
                            done
                          end
                          else if Z.gt h l then trips locals rest
                    in
                    trips env chosen)
                  envs
          in
          let r =
            match Hashtbl.find_opt site_loops u with
            | None | Some [] -> Some [] (* never called: no value *)
            | Some ss -> (
                try
                  List.iter at_site ss;
                  Some (Hashtbl.fold (fun k () acc -> k :: acc) out [])
                with Give_up | Undecidable _ -> None)
          in
          Hashtbl.replace value_memo (u, fs) r;
          r
  in
  (* A conjunct proved at every call site.
     A gadget with more distinct calls than the limit cannot be decided by enumeration.  Each of its
     calls is made at one of its call sites in the text, inside a run of the calling unit and inside
     the trips of the loops around the site.  So a conjunct holds at every call when, at every site,
     it follows from the calling unit's own `requires` (which hold in every run of that unit, if they
     hold at all: see the closing pass below) and from `lo <= v < hi` for each loop around the site,
     for every value of the names involved.  The prover is the staged compiler's (`Sysc_lin`: linear
     forms over the naturals with truncated subtraction; `Sysc_prove`: polynomials); it proves or
     fails to prove, and what it does not prove stays not decidable here.  The clause's own
     quantified names are given fresh names, each with its range; its premises are assumed; one
     alternative has to be proved. *)
  let fresh = ref 0 in
  let bound_inputs : (string, int) Hashtbl.t = Hashtbl.create 64 in
  Hashtbl.iter
    (fun name v ->
      match v with Scalar k when Z.fits_int k -> Hashtbl.replace bound_inputs name (Z.to_int k) | _ -> ())
    bound;
  let proved_at_sites (u : string) (c : Requires.clause) : string list option =
    let requires_of (unit_name : string) : Requires.t =
      match gadget unit_name with Some g -> g.Qec_ast.grequires | None -> []
    in
    let form (e : idx) = Exact_forms.exact (fold e) in
    let at_least (pairs : (idx * idx) list) (a : idx) (b : idx) : bool =
      (match Listing_walk.lit_diff a b with Some k -> k >= 0 | None -> false)
      || Linear_bounds.provable_ge (Linear_facts.fsub (form a) (form b))
      || (try Sysc_prove.geq a b with _ -> false)
      || pairs <> []
         &&
         try
           let c0 = Sysc_prove.empty () in
           let ctx =
             List.fold_left
               (fun cx (x, y) ->
                 Sysc_prove.extend cx (Sysc_prove.psub (Sysc_prove.poly c0 x) (Sysc_prove.poly c0 y)))
               c0 pairs
           in
           Sysc_prove.geq ~ctx a b
         with _ -> false
    in
    let at_site (caller, (bound : (string * idx) list), (loops : (string * idx * idx) list)) : bool =
      (* the clause's quantified names, fresh, then the gadget's formals at the site's arguments *)
      let renamed =
        List.map
          (fun (v, _) ->
            incr fresh;
            (v, Var (Printf.sprintf "rq_all%d" !fresh)))
          c.Requires.qvars
      in
      let at (e : idx) = fold (subst_idx bound (subst_idx renamed e)) in
      let atom (a : Requires.atom) = { a with Requires.lhs = at a.Requires.lhs; rhs = at a.Requires.rhs } in
      let qvars = List.map (fun (v, b) -> (List.assoc v renamed, at b)) c.Requires.qvars in
      let premise = List.map atom c.Requires.premise and disj = List.map atom c.Requires.disj in
      let r = requires_of caller in
      let ge_of (a : Requires.atom) : (idx * idx) list =
        match a.Requires.rel with
        | Requires.Lt -> [ (a.Requires.rhs, Add (a.Requires.lhs, Lit 1)) ]
        | Requires.Le -> [ (a.Requires.rhs, a.Requires.lhs) ]
        | Requires.Eq -> [ (a.Requires.rhs, a.Requires.lhs); (a.Requires.lhs, a.Requires.rhs) ]
        | Requires.Ne -> []
      in
      let pairs =
        Linear_bounds.ge_pairs r
        @ List.concat_map (fun (v, lo, hi) -> [ (Var v, lo); (hi, Add (Var v, Lit 1)) ]) loops
        @ List.concat_map (fun (q, b) -> [ (b, Add (q, Lit 1)) ]) qvars
        @ List.concat_map ge_of premise
      in
      let ge0, ne0 = Linear_bounds.facts_of_requires r in
      (* the scalar inputs the caller's preconditions or the goal name, at their values: the proof
         is of this instance (a precondition written with `ppBase` meets an argument written 1631) *)
      let named =
        List.sort_uniq compare
          (List.concat_map
             (fun (cl : Requires.clause) ->
               List.concat_map
                 (fun (a : Requires.atom) -> vars_of a.Requires.lhs @ vars_of a.Requires.rhs)
                 (cl.Requires.premise @ cl.Requires.disj))
             r
          @ List.concat_map
              (fun (a : Requires.atom) -> vars_of a.Requires.lhs @ vars_of a.Requires.rhs)
              (premise @ disj))
      in
      let input_pairs =
        List.concat_map
          (fun v ->
            match Hashtbl.find_opt bound_inputs v with
            | Some k -> [ (Var v, Lit k); (Lit k, Var v) ]
            | None -> [])
          named
      in
      let pairs = input_pairs @ pairs in
      Linear_bounds.without_facts @@ fun () ->
      Linear_bounds.with_facts ~ge:ge0 ~ne:ne0 @@ fun () ->
      Linear_bounds.with_facts ~ge:(List.map (fun (x, y) -> Linear_facts.fsub (form x) (form y)) input_pairs)
      @@ fun () ->
      (* the facts that read the facts before them (a bound `hi - 1` is exact once `hi >= 1` is known) *)
      let facts_of pairs = List.map (fun (x, y) -> Linear_facts.fsub (form x) (form y)) pairs in
      Linear_bounds.with_facts
        ~ge:(facts_of (List.concat_map (fun (v, lo, hi) -> [ (Var v, lo); (hi, Add (Var v, Lit 1)) ]) loops))
      @@ fun () ->
      Linear_bounds.with_facts ~ge:(facts_of (List.concat_map (fun (q, b) -> [ (b, Add (q, Lit 1)) ]) qvars))
      @@ fun () ->
      let assumed_ne =
        List.filter_map
          (fun (a : Requires.atom) ->
            match a.Requires.rel with
            | Requires.Ne -> Some (Linear_facts.fsub (form a.Requires.lhs) (form a.Requires.rhs))
            | _ -> None)
          premise
      in
      Linear_bounds.with_facts ~ge:(facts_of (List.concat_map ge_of premise)) ~ne:assumed_ne @@ fun () ->
      (* the calling unit's quantified preconditions, at the indices in scope and their neighbours, at
         the site's arguments and at 0 (`for all t < n: B + 3*t + 1 <= top` gives the callee's bound
         at t = v + 1 under a loop over v < n - 1) *)
      let q0 = !Conditional_facts.quantified in
      Conditional_facts.quantified := Conditional_facts.quantified_of r;
      Fun.protect ~finally:(fun () -> Conditional_facts.quantified := q0) @@ fun () ->
      let around x = [ x; fold (Add (x, Lit 1)); fold (Sub (x, Lit 1)) ] in
      let terms =
        List.sort_uniq compare
          ((Lit 0 :: List.concat_map (fun (v, _, _) -> around (Var v)) loops)
          @ List.concat_map (fun (q, _) -> around q) qvars
          @ List.concat_map (fun (_, a) -> around (fold a)) bound)
      in
      let qg, qn = Conditional_facts.instances terms in
      Linear_bounds.with_facts ~ge:qg ~ne:qn @@ fun () ->
      List.exists
        (fun (a : Requires.atom) ->
          let x = a.Requires.lhs and y = a.Requires.rhs in
          match a.Requires.rel with
          | Requires.Le -> at_least pairs y x
          | Requires.Lt -> at_least pairs y (fold (Add (x, Lit 1)))
          | Requires.Eq -> at_least pairs y x && at_least pairs x y
          | Requires.Ne ->
              Conditional_facts.known_distinct x y
              || at_least pairs y (fold (Add (x, Lit 1)))
              || at_least pairs x (fold (Add (y, Lit 1))))
        disj
    in
    match Hashtbl.find_opt site_loops u with
    | None | Some [] -> None
    | Some ss ->
        if List.for_all (fun s -> try at_site s with _ -> false) ss then
          Some (List.sort_uniq compare (List.map (fun (caller, _, _) -> caller) ss))
        else None
  in
  (* The report *)
  (* A row: the unit, the conjunct, its verdict, and the calling units whose preconditions a proof at call
     sites rests on (none for a conjunct decided by evaluation). *)
  let rows : (string * string * verdict * string list) list ref = ref [] in
  let headers : (string * string) list ref = ref [] in
  let current = ref "" in
  let report ?(rests_on = []) text v = rows := (!current, text, v, rests_on) :: !rows in
  let lines = requires_lines text in
  let units = List.map (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname) file.Qec_ast.gadgets @ [ "program" ] in
  List.iter
    (fun u ->
      current := u;
      match List.filter_map (fun (n, t) -> if n = u then Some t else None) lines with
      | [] -> headers := (u, Printf.sprintf "%s: no requires" u) :: !headers
      | texts ->
          let formals =
            match gadget u with Some g -> Qec_call_arguments.scalar_names g.Qec_ast.gformals | None -> []
          in
          let conjuncts = List.concat_map (Requires.split_top Requires.conj) texts in
          headers :=
            ( u,
              Printf.sprintf "%s: %d conjunct%s" u (List.length conjuncts)
                (if List.length conjuncts = 1 then "" else "s") )
            :: !headers;
          List.iter
            (fun raw ->
              let raw = String.trim raw in
              match Requires.parse_clause [] raw with
              | None ->
                  report raw
                    (Unknown "outside the clause language of Requires; the .qec reader drops this conjunct")
              | Some clauses ->
                  List.iter
                    (fun (c : Requires.clause) ->
                      let shown = Requires.clause_text c in
                      points := 0;
                      let quantified = List.map fst c.Requires.qvars in
                      let free =
                        List.sort_uniq compare
                          (List.filter
                             (fun v -> not (List.mem v quantified))
                             (List.concat_map
                                (fun (a : Requires.atom) -> vars_of a.Requires.lhs @ vars_of a.Requires.rhs)
                                (c.Requires.premise @ c.Requires.disj)
                             @ List.concat_map (fun (_, b) -> vars_of b) c.Requires.qvars))
                      in
                      let of_formals = List.filter (fun v -> List.mem v formals) free in
                      (* what evaluation leaves open is tried at the call sites *)
                      let open_ (why : string) =
                        match if gadget u = None then None else proved_at_sites u c with
                        | Some callers ->
                            report ~rests_on:callers shown
                              (Holds
                                 (Printf.sprintf
                                    "proved at every call site of `%s` (%d) from the calling unit's own \
                                     preconditions and the ranges of the loops around the call; callers: %s \
                                     (by evaluation: %s)"
                                    u
                                    (List.length (Option.value ~default:[] (Hashtbl.find_opt site_loops u)))
                                    (String.concat ", " callers) why))
                        | None -> report shown (Unknown why)
                      in
                      if of_formals = [] then
                        match clause_at [] c with Unknown m -> open_ m | v -> report shown v
                      else begin
                        (* at every call of the gadget reached from the program *)
                        let calls = Option.value ~default:[] (Hashtbl.find_opt instances u) in
                        let verdicts = List.map (fun env -> (env, clause_at (List.rev env) c)) calls in
                        let at env = "at the call " ^ u ^ "(" ^ show (List.rev env) ^ ")" in
                        match
                          List.find_opt (fun (_, v) -> match v with Fails _ -> true | _ -> false) verdicts
                        with
                        | Some (env, Fails m) -> report shown (Fails (at env ^ ": " ^ m))
                        | _ -> (
                            match
                              ( Hashtbl.find_opt unreached u,
                                List.find_opt
                                  (fun (_, v) -> match v with Unknown _ -> true | _ -> false)
                                  verdicts )
                            with
                            | Some why, _ -> (
                                let unknown = "not every call of `" ^ u ^ "` was enumerated: " ^ why in
                                (* the values of the formals it reads, over the call sites *)
                                match values u of_formals with
                                | None -> open_ unknown
                                | Some envs -> (
                                    points := 0;
                                    (* the limit on points is per way of deciding *)
                                    let vs = List.map (fun env -> (env, clause_at env c)) envs in
                                    match
                                      List.find_opt
                                        (fun (_, v) -> match v with Holds _ -> false | _ -> true)
                                        vs
                                    with
                                    | None ->
                                        report shown
                                          (Holds
                                             (Printf.sprintf
                                                "at the %d value%s of (%s) over the call sites of `%s` (%s)"
                                                (List.length envs)
                                                (if List.length envs = 1 then "" else "s")
                                                (String.concat ", " of_formals) u unknown))
                                    | Some (env, Fails m) ->
                                        open_
                                          (Printf.sprintf
                                             "false at %s, values of a call site: %s; that site may not be \
                                              reached (%s)"
                                             (show (List.rev env))
                                             m unknown)
                                    | Some (env, v) ->
                                        open_
                                          (Printf.sprintf "at %s, values of a call site: %s (%s)"
                                             (show (List.rev env))
                                             (match v with Unknown m | Fails m | Holds m -> m)
                                             unknown)))
                            | None, Some (env, Unknown m) -> open_ (at env ^ ": " ^ m)
                            | None, _ ->
                                report shown
                                  (Holds
                                     (if calls = [] then
                                        "vacuous: `" ^ u ^ "` is not called from the program at these inputs"
                                      else
                                        Printf.sprintf "at the %d distinct call%s of `%s` from the program"
                                          (List.length calls)
                                          (if List.length calls = 1 then "" else "s")
                                          u)))
                      end)
                    clauses)
            conjuncts)
    units;
  (* The closing pass.
     A proof at call sites used the calling unit's preconditions.  It stands when every conjunct of
     every such caller holds, by evaluation or by a proof that stands in turn: the least set of units
     closed under that rule, starting from the units with no conjunct or with every conjunct evaluated
     true.  A proof that rests on a caller outside the set is not counted. *)
  let all = List.rev !rows in
  let established : (string, unit) Hashtbl.t = Hashtbl.create 64 in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter
      (fun u ->
        if
          (not (Hashtbl.mem established u))
          && List.for_all
               (fun (n, _, v, rests_on) ->
                 n <> u
                 ||
                 match v with
                 | Holds _ -> List.for_all (fun c -> c = u || Hashtbl.mem established c) rests_on
                 | Fails _ | Unknown _ -> false)
               all
        then (
          Hashtbl.replace established u ();
          changed := true))
      units
  done;
  let n_holds = ref 0 and n_proved = ref 0 and n_fails = ref 0 and n_unknown = ref 0 in
  let print tag text note =
    Printf.printf "  %-19s %s%s\n" tag text
      (if note = "" then "" else "\n  " ^ String.make 20 ' ' ^ "[" ^ note ^ "]")
  in
  Printf.printf "check_qec_requires: %s at %s (limit %d)\n" qec inputs limit;
  List.iter
    (fun u ->
      print_endline (List.assoc u !headers);
      List.iter
        (fun (n, shown, v, rests_on) ->
          if n = u then
            match v with
            | Holds note when rests_on = [] ->
                incr n_holds;
                print "holds" shown note
            | Holds note -> (
                match List.filter (fun c -> not (Hashtbl.mem established c)) rests_on with
                | [] ->
                    incr n_holds;
                    incr n_proved;
                    print "holds" shown note
                | open_callers ->
                    incr n_unknown;
                    print "not decidable here" shown
                      (Printf.sprintf "%s; but not every precondition of %s is established" note
                         (String.concat ", " open_callers)))
            | Fails note ->
                incr n_fails;
                print "fails" shown note
            | Unknown note ->
                incr n_unknown;
                print "not decidable here" shown note)
        all)
    units;
  Printf.printf "summary: %d hold, %d fail, %d not decidable here\n" !n_holds !n_fails !n_unknown;
  if !n_proved > 0 then
    Printf.printf
      "proofs: %d of the conjuncts that hold are proved at call sites, from the callers' preconditions\n"
      !n_proved;
  exit (if !n_fails > 0 then 1 else if !n_unknown > 0 then 3 else 0)
