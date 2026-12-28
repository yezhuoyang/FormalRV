(* Authored system contracts are compiler inputs, not estimates inferred from output.
   Expressions retain their lexical parameters and explicit units. The fields member is only
   the constant projection, for legacy constant-profile users; evaluate resolves a full scope. *)
type declaration = { name : string; fields : (string * int) list;
  expressions : (string * Gexpr.idx) list; text : string; interface : string option }

let bad fmt = Printf.ksprintf (fun message -> raise (Machine_decl.Bad ("system spec: " ^ message))) fmt
let services = ["gates"; "factories"; "decoders"; "classical_data_bandwidth";
  "qubit_routing_bandwidth"; "ancilla_bandwidth"]

let clean line = String.trim (List.hd (String.split_on_char '#' line))

let rec variables = function
  | Gexpr.Lit n -> if n < 0 then bad "negative resource quantity"; []
  | Gexpr.Var name -> [name]
  | Gexpr.Add (a,b) | Gexpr.Sub (a,b) | Gexpr.Mul (a,b) | Gexpr.Pow (a,b)
  | Gexpr.Div (a,b) | Gexpr.Mod (a,b) -> variables a @ variables b
  | Gexpr.Arr _ | Gexpr.TableMax _ | Gexpr.IfLt _ | Gexpr.RecBand _ ->
      bad "resource quantities require scalar parameters"
  (* A declared-step clock in a loop header: its free names (the binder is bound inside). *)
  | Gexpr.Sum (w,n,b) -> variables n @ List.filter (fun x -> x <> w) (variables b)

let resource_quantity dimension value =
  match List.rev (Machine_decl.words value) with
  | unit :: reversed when reversed <> [] ->
      let scale = Machine_decl.quantity dimension ("1 " ^ unit) in
      let expression = Resource_expr.parse (String.concat " " (List.rev reversed)) in
      ignore (variables expression);
      let expression = if scale = 1 then expression else Gexpr.Mul (Gexpr.Lit scale, expression) in
      if variables expression = [] then Gexpr.Lit (Resource_expr.eval (fun _ -> assert false) expression)
      else expression
  | _ -> bad "expected resource expression and explicit unit"

(* A runtime limit written as a number of ns above the native integer range (2^62 ns is 146
   years; CainXu2026's exponentiation is scheduled at 9.96e19 ns).  The field is then the
   largest native integer.  Its readers compare with it as the upper side and do no arithmetic
   on it: a lower bound against the runtime here, and C6's literal span against the authored
   runtime; what they compare with it is held as a native integer, so it is below the authored
   limit and at most the field, and each comparison has the outcome it would have with the
   authored number.  The field is below the authored limit: it must never be read as a
   callee's time (`constant_envelopes` refuses it).  The listing carries the authored digits:
   a contract's text is printed as it was written, and the VM reads a contract's runtime as a
   natural of any size.  Only `runtime`, and only a plain number of ns: qubits, services and
   lower bounds stay native and an overflow there stays an error. *)
let beyond_native value =
  match Machine_decl.words value with
  | [digits; "ns"] ->
      digits <> "" && String.for_all (fun c -> c >= '0' && c <= '9') digits
      && int_of_string_opt digits = None
  | _ -> false

let evaluate env declaration =
  let fields = List.map (fun (key, expression) ->
  key, Resource_expr.eval (fun name -> match List.assoc_opt name env with
    | Some n -> n | None -> bad "%s: unbound resource parameter %s" declaration.name name)
    expression) declaration.expressions in
  List.iter (fun (lower, upper) -> match List.assoc_opt lower fields with
    | Some value when value > List.assoc upper fields ->
        bad "%s: %s exceeds %s at this parameter point" declaration.name lower upper
    | _ -> ()) ["qubits_min","qubits";"runtime_min","runtime"];
  fields

let parse_block name lines =
  let body = String.concat " " (List.map clean lines) |> String.trim in
  if not (String.starts_with ~prefix:"resource {" body && String.ends_with ~suffix:"}" body)
    then bad "%s: expected resource { ... }" name;
  let inside = String.sub body 10 (String.length body - 11) |> String.trim in
  let fields = String.split_on_char ',' inside |> List.map (fun entry ->
    match String.split_on_char ':' entry with
    | [key; value] ->
        let key = String.trim key in
        if not (List.mem key ("qubits_min" :: "runtime_min" :: "qubits" :: "runtime" :: "returned_ancilla_qubits"
                              :: "classical_memory" :: services))
          then bad "%s: unknown resource %s" name key;
        if name = "program" && not (List.mem key ["qubits"; "runtime"; "qubits_min"; "runtime_min"; "classical_memory"])
          then bad "program: unexpected resource %s" key;
        let dimension = match key with
          | "runtime" | "runtime_min" -> "gate1q_ns"
          | "qubits_min" -> "qubits"
          | "gates" | "returned_ancilla_qubits" -> "qubits"
          | key -> key in
        key, (if key = "runtime" && beyond_native value then Gexpr.Lit max_int
              else resource_quantity dimension value)
    | _ -> bad "%s: malformed resource entry %s" name entry) |> Machine_decl.unique in
  List.iter (fun key -> if not (List.mem_assoc key fields) then bad "%s: missing %s" name key)
    (if name = "program" then ["qubits"; "runtime"] else "qubits" :: "runtime" :: services);
  List.iter (fun (lower,upper) -> match List.assoc_opt lower fields with
    | Some value when variables value = [] && variables (List.assoc upper fields) = [] &&
        Resource_expr.eval (fun _ -> assert false) value >
        Resource_expr.eval (fun _ -> assert false) (List.assoc upper fields) ->
          bad "%s: %s exceeds %s" name lower upper
    | _ -> ()) ["qubits_min","qubits";"runtime_min","runtime"];
  if List.exists (fun key -> List.mem_assoc key fields) ["qubits_min";"runtime_min"] then
    List.iter (fun key -> if not (List.mem_assoc key fields) then
      bad "%s: lower bounds require both qubits_min and runtime_min" name)
      ["qubits_min";"runtime_min"];
  let constants = List.filter_map (fun (key, expression) ->
    if variables expression = [] then
      Some (key, Resource_expr.eval (fun _ -> assert false) expression) else None) fields in
  {name; fields = constants; expressions = fields;
    text = "spec " ^ name ^ ":\n" ^ String.concat "\n" lines; interface = None}

(* Public interface expressions remain separate from scalar resource quantities. *)
let interface_expressions name line =
  let text = clean line in
  if not (String.starts_with ~prefix:"resource_interface {" text && String.ends_with ~suffix:"}" text)
    then bad "%s: expected closed resource_interface" name;
  let body = String.sub text 20 (String.length text - 21) in
  let fields = String.split_on_char ';' body |> List.map (fun field ->
    match String.index_opt field ':' with
    | None -> bad "%s: malformed resource_interface field" name
    | Some i -> String.sub field 0 i |> String.trim,
        String.sub field (i+1) (String.length field-i-1) |> String.trim)
    |> Machine_decl.unique in
  let expected = ["borrows";"private";"returns";"private_qubits";"reads";"controls";
    "writes";"pending";"decodes";"routing"] in
  if List.sort compare (List.map fst fields) <> List.sort compare expected then
    bad "%s: incomplete resource_interface" name;
  List.concat_map (fun (key,value) ->
    if key = "routing" then (if value <> "local" then bad "%s: routing must be local" name; [])
    else if key = "private_qubits" then [resource_quantity "qubits" value]
    else if value = "none" then []
    else String.split_on_char ',' value |> List.concat_map (fun site ->
      let site = String.trim site in
      match String.index_opt site '[' with
      | None -> bad "%s: invalid interface range" name
      | Some i ->
          let reg = String.sub site 0 i in
          let allowed = if List.mem key ["borrows";"private";"returns"]
            then ["data";"ancilla"] else ["c";"syndrome"] in
          if not (List.mem reg allowed && String.ends_with ~suffix:"]" site) then
            bad "%s: invalid interface register" name;
          let indices = String.sub site (i+1) (String.length site-i-2)
            |> String.split_on_char ':' in
          if List.length indices > 2 then bad "%s: invalid interface range" name;
          List.map (fun text -> Resource_expr.parse text) indices)) fields

let parse text =
  let rec go result = function
    | [] -> List.rev result
    | line :: rest when clean line = "" -> go result rest
    | line :: rest ->
        let header = clean line in
        if not (String.starts_with ~prefix:"spec " header && String.ends_with ~suffix:":" header)
          then bad "unexpected declaration: %s" header;
        let name = String.sub header 5 (String.length header - 6) |> String.trim in
        (* Source uncompute already materializes a distinct !rev!g declaration
           through QPPM and QEC. Its independently checked system contract must
           be able to name that exact generated gadget. *)
        let identifier = if String.starts_with ~prefix:"!rev!" name then
            String.sub name 5 (String.length name-5) else name in
        if identifier = "" || identifier = "factory" || String.exists
            (fun c -> not ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
              (c >= '0' && c <= '9') || c = '_' || c = '\'')) identifier
          then bad "invalid gadget/program name %s" name;
        if List.exists (fun d -> d.name = name) result then bad "duplicate contract %s" name;
        let rec take acc = function
          | [] -> bad "%s: unclosed resource block" name
          | line :: tail ->
              let acc = line :: acc in
              if String.contains (clean line) '}' then List.rev acc, tail else take acc tail in
        let lines, rest = take [] rest in
        let declaration = parse_block name lines in
        let declaration, rest = match rest with
          | line :: tail when String.starts_with ~prefix:"resource_interface" (clean line) ->
              if name = "program" then bad "program cannot declare a gadget resource_interface";
              ignore (interface_expressions name line);
              { declaration with interface = Some (clean line);
                text = declaration.text ^ "\n  " ^ clean line }, tail
          | _ -> declaration, rest in
        go (declaration :: result) rest in
  go [] (String.split_on_char '\n' text)

let of_text text = List.map (fun d -> d.text) (parse text)

let constant_envelopes contracts =
  parse (String.concat "\n" contracts) |> List.filter_map (fun d ->
    match List.assoc_opt "qubits" d.fields, List.assoc_opt "runtime" d.fields with
    | Some qubits, Some runtime ->
        if runtime = max_int then
          bad "%s: a runtime above the native integer range has no envelope" d.name;
        Some (d.name, (qubits, runtime))
    | _ -> None)

let envelopes contracts =
  let selected = parse (String.concat "\n" contracts) in
  let constants = constant_envelopes contracts in
  if List.length selected <> List.length constants then
    bad "symbolic envelopes require scope-aware scheduling; use the complete declarations";
  constants

let validate_names (file : Sys_ast.sys_file) contracts =
  List.iter (fun d ->
    if d.name <> "program" && not (List.exists
      (fun g -> g.Sys_ast.gname = d.name) file.Sys_ast.gadgets)
      then bad "contract names missing gadget %s" d.name;
    let scope = file.Sys_ast.params @ (match List.find_opt
      (fun g -> g.Sys_ast.gname = d.name) file.Sys_ast.gadgets with
      | None -> [] | Some gadget -> gadget.Sys_ast.gformals) in
    List.iter (fun (_, expression) -> List.iter (fun name ->
      if not (List.mem name scope) then bad "%s: undeclared resource parameter %s" d.name name)
      (variables expression)) (d.expressions @
        (match d.interface with None -> [] | Some line ->
          List.map (fun expression -> "interface", expression) (interface_expressions d.name line))))
    (parse (String.concat "\n" contracts))

(* A previously carried contract must agree with the selected input, never duplicate it. *)
let carry fresh block =
  let selected = parse (String.concat "\n" fresh) in
  match parse block with
  | [old] -> (match List.find_opt (fun d -> d.name = old.name) selected with
      | None -> true
      | Some current ->
          if List.sort compare old.expressions <> List.sort compare current.expressions then
            bad "carried contract %s disagrees with selected compiler input" old.name;
          if old.interface <> current.interface then
            bad "carried interface %s disagrees with selected compiler input" old.name;
          false)
  | _ -> bad "expected one carried contract"
