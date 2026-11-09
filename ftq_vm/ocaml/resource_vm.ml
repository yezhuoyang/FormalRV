(* Independent resource-only interpreter for current nanosecond SysProg text.
   No compiler or Lean modules are linked. Loop compression is a conservative
   envelope, never sampling: each summarized region has constant resource costs.
   Affine natural-subtraction boundaries can split a loop into a few regions.
   Allocation, release and exclusive use are checked through interval contracts
   for primitives, calls and supported loops. Classical SSA and protocol
   semantics are outside this resource-only mode. All arithmetic is checked. *)
exception Error of string * string * int
(* OCaml 4.14's List.map, List.mapi, List.concat and (@) recurse once per element, and a frame's
   record and window lists reach millions of entries at paper scale. These build the same lists,
   applying the function in the same order (left to right), in constant stack: tail recursion
   modulo cons (OCaml >= 4.14) fills each cell in place, so each list is allocated once, not
   built reversed and reversed again. *)
module List = struct
  include List
  let[@tail_mod_cons] rec map f = function [] -> [] | x :: l -> let y = f x in y :: map f l
  let mapi f l =
    let[@tail_mod_cons] rec go i = function [] -> [] | x :: l -> let y = f i x in y :: go (i + 1) l in
    go 0 l
  let[@tail_mod_cons] rec append a b = match a with [] -> b | x :: r -> x :: append r b
  let[@tail_mod_cons] rec concat = function [] -> [] | l :: r -> prepend l r
  and[@tail_mod_cons] prepend l r = match l with [] -> concat r | x :: l' -> x :: prepend l' r
end
let (@) = List.append
(* Collector setting for paper-scale runs: a 64 MiB minor heap (8M words, against the runtime's
   default 256K) about halves the time of the paper listings, because most values here die young
   and are no longer promoted and marked.  It changes when memory is reclaimed, never a result.
   OCAMLRUNPARAM, when set, keeps the runtime's own parsing of it. *)
let () = if Sys.getenv_opt "OCAMLRUNPARAM"=None && Sys.getenv_opt "CAMLRUNPARAM"=None then
  Gc.set {(Gc.get ()) with Gc.minor_heap_size=8*1024*1024}
exception Split_loop of string * int
(* The frame table (docs/design/VM_FRAME_TABLE_AND_FACTORY_SUPPLY.md, rule 1).  [frame_table_on]: the listing
   has a `pauli_frame_update table`; a listing without one takes none of the paths below.  An update
   writes the one cell of register [frame_table_reg] and every `when` reads it, through the record
   rules, so a guard waits for every update issued before it on the clock.  One cell is enough: a guard
   reads the whole table, so addresses would tell nothing apart.  A read of [frame_live_reg] is an
   update's ancilla target: a port that leaves each frame until a frame that allocates the target
   answers it, and that is refused if it reaches the program. *)
let frame_table_on = ref false
let frame_table_reg = "frame table"
let frame_live_reg = "frame live"
let is_frame_reg r = r=frame_table_reg || r=frame_live_reg
(* Rule 2: the `factory_supply` field of the verdict; empty without a supply contract *)
let supply_out : (string*string) list ref = ref []
(* Rule 4, the reactive expected time (docs/design/VM_REACTIVE_EXPECTED_TIME.md; opt-in, `--reactive-uniform`).
   [reactive_uniform]: the record bands whose bits are independent fair coins, each independent of the
   other records (the premise of a measured uncomputation's outcome, declared by the caller).  [reactive_off]: the listing declares a factory supply, whose slot windows the
   time shift below does not keep; no credit is then given. *)
let reactive_uniform : (string * Z.t * Z.t) list ref = ref []
let reactive_off = ref false
(* Rule 4 runs as a pass of its own: the verdict is computed exactly as without `--reactive-uniform`
   (the bands are set aside for it), then the VM runs itself again with `--reactive-pass T` (T the
   verdict's runtime) and the bands, and that run prints only the `reactive_expected_runtime` object.
   So the option never changes the verdict, and the second walk shares no state with the first. *)
let reactive_pass : Z.t option ref = ref None
(* Gap bases (see the statement rule in [walk_frame]). [gap_ok]: the `every` loop regions being
   walked whose index may carry a gap base, each with the depth of the call stack its body is
   walked at; [gap_hits]: the indices of the gap bases taken, newest first. *)
let gap_ok : (string * int) list ref = ref []
let gap_hits : string list ref = ref []
(* FORMALRV_VM_TIME_LIMIT: caught only at the top level, never by a fallback. *)
exception Time_limit of int * string
(* How a run ends (docs/design/VM_NEUTRAL_CACHE.md). A verdict exits 0, a refusal (ERROR) 2. A work
   limit that ends the run gives INCONCLUSIVE, exit 3, with the fields of a refusal: STRUCTURE_LIMIT
   and TIME_LIMIT whatever a caller made of them (they are noted where they are passed), and the local
   limits (SUM_TERMS_LIMIT, the sum term budget; PARTITION_LIMIT; RECURSION_LIMIT) when the run's
   final refusal is the limit's own exception. A local limit is raised as any refusal, so an attempt
   that falls back on one goes on; a run that ends in another refusal stays ERROR and lists the
   limits raised (work_limits_raised), a verdict those it recovered from (work_limits_recovered). A
   failure of the VM itself is VM_FAILURE, exit 4, never a verdict: the spill file's I/O, the VM's
   own temporary and diagnostic files, a reactive second pass that ended without its own object, an
   exception nothing handles. A difference found by FORMALRV_VM_SPILL_CHECK exits 87, a signal
   (SIGHUP, SIGINT, SIGTERM) 128 + its number. *)
let limit_hit : (string * int * string) option ref = ref None
let limit_passed code line message =
  if !limit_hit = None then limit_hit := Some (code, line, message);
  Time_limit (line, message)
(* the local limits raised (code, line, message; once per place, in order), and for each place the
   last exceptions it raised: the same values that go on, compared by identity at the end *)
let local_limits : (string * int * string) list ref = ref []
let local_limit_exns : (string * int * exn list ref) list ref = ref []
let local_limit_raise code line e =
  (match e with
   | Error (_,m,_) when not (List.exists (fun (c,l,_) -> c=code && l=line) !local_limits) ->
     local_limits := !local_limits @ [code,line,m]
   | _ -> ());
  let r=match List.find_opt (fun (c,l,_) -> c=code && l=line) !local_limit_exns with
    | Some (_,_,r) -> r | None -> let r=ref [] in local_limit_exns:=(code,line,r):: !local_limit_exns; r in
  r:=e::List.filteri (fun i _ -> i<7) !r;
  raise e
let local_limit_of e =
  List.find_map (fun (c,l,r) -> if List.exists (fun x -> x == e) !r then Some (c,l) else None) !local_limit_exns
(* The VM's own diagnostic files (FORMALRV_VM_DIAG, _MEASURE, _MEMPROF, V44_OBL): one that cannot be
   written is a VM failure, found when the run starts; at exit, once the verdict is printed, it is
   said on stderr only. [io_reason]: a Sys_error's reason without the file's name. *)
let in_exit = ref false
let io_reason m = match String.rindex_opt m ':' with
  | Some i -> String.trim (String.sub m (i+1) (String.length m-i-1)) | None -> m
let vm_failure_hook : (string -> string -> unit) ref = ref (fun _ _ -> exit 4)
let open_diag_out what path =
  try open_out path with Sys_error m ->
    if !in_exit then (prerr_endline ("resource_vm: "^what^" cannot be written: "^io_reason m); open_out "/dev/null")
    else (!vm_failure_hook "VM_IO" (what^" cannot be written: "^io_reason m); exit 4)
let check_diag_out what path =
  try close_out (open_out_gen [Open_wronly;Open_creat;Open_append] 0o644 path) with Sys_error m ->
    !vm_failure_hook "VM_IO" (what^" cannot be written: "^io_reason m); exit 4
let time_limit_early = Option.map float_of_string (Sys.getenv_opt "FORMALRV_VM_TIME_LIMIT")
let time_probe_count = ref 0
(* FORMALRV_VM_DIAG_EVERY: the periodic diagnostic writer, installed with the diag tables. *)
let diag_tick : (unit -> unit) ref = ref (fun () -> ())
let diag_line = ref 0
let diag_active : string list ref = ref []
let probe_sites : (string, int) Hashtbl.t = Hashtbl.create 16
(* The probe counts are read only by the diagnostics (FORMALRV_VM_DIAG, FORMALRV_VM_PROGRESS); a
   hot path bumps one per event, so they are kept only when one of those is asked for. *)
let probe_on = Sys.getenv_opt "FORMALRV_VM_DIAG"<>None || Sys.getenv_opt "FORMALRV_VM_PROGRESS"=Some "1"
let probe_bump k = if probe_on then Hashtbl.replace probe_sites k (1 + Option.value ~default:0 (Hashtbl.find_opt probe_sites k))
(* a loop split asked at [site] (diagnostics: which rule cuts a loop, and where) *)
let split_request site v p = if probe_on then probe_bump (Printf.sprintf "split %s %s at %d" site v p); Split_loop (v,p)
(* FORMALRV_VM_MEMPROF=FILE[:RATE] (diagnostics only; no verdict depends on it): a statistical
   allocation profile by call stack (Gc.Memprof, RATE samples per allocated word, default 1e-6),
   written at exit: which functions allocate the words the collector then has to scan.
   With FORMALRV_VM_MEMPROF_LIVE=1 the file also has `live` lines: the sampled words still
   reachable at exit, by the stack that allocated them, which is what holds the memory.  Together
   with FORMALRV_VM_TIME_LIMIT=S this is a picture of the heap after S cpu seconds. *)
let () = match Sys.getenv_opt "FORMALRV_VM_MEMPROF" with
  | None -> ()
  | Some spec ->
    let path, rate = match String.rindex_opt spec ':' with
      | Some i when i > 1 && Option.is_some (float_of_string_opt (String.sub spec (i+1) (String.length spec - i - 1))) ->
        String.sub spec 0 i, float_of_string (String.sub spec (i+1) (String.length spec - i - 1))
      | _ -> spec, 1e-6 in
    let stacks : (string, int ref) Hashtbl.t = Hashtbl.create 4096 in
    (* FORMALRV_VM_MEMPROF_TIME=1: weigh each sample by the process cpu time (microseconds) since
       the previous one instead of its words, a cpu profile sampled at the allocation points *)
    let timed = Sys.getenv_opt "FORMALRV_VM_MEMPROF_TIME" = Some "1" in
    let live_mode = Sys.getenv_opt "FORMALRV_VM_MEMPROF_LIVE" = Some "1" in
    let live : (string, int ref) Hashtbl.t = Hashtbl.create 4096 in
    let last = ref (Sys.time ()) in
    let record (a : Gc.Memprof.allocation) =
      let w = if not timed then a.Gc.Memprof.n_samples else begin
        let now = Sys.time () in let d = now -. !last in last := now; int_of_float (d *. 1e6) end in
      if w > 0 then begin
      let names = match Printexc.backtrace_slots a.Gc.Memprof.callstack with
        | None -> [] | Some s -> List.filter_map Printexc.Slot.name (Array.to_list s) in
      let key = String.concat ";" (List.rev names) in
      (match Hashtbl.find_opt stacks key with
       | Some r -> r := !r + w
       | None -> Hashtbl.add stacks key (ref w));
      if live_mode then begin
        (* the block's samples, counted until it is freed: a sample stands for 1/RATE words *)
        let words = a.Gc.Memprof.n_samples in
        let cell = match Hashtbl.find_opt live key with
          | Some r -> r | None -> let r = ref 0 in Hashtbl.add live key r; r in
        cell := !cell + words;
        Some (cell, words)
      end else None
      end else None in
    let freed (cell, words) = cell := !cell - words in
    ignore (Gc.Memprof.start ~sampling_rate:rate ~callstack_size:64
              { Gc.Memprof.alloc_minor = record; alloc_major = record;
                promote = (fun t -> Some t); dealloc_minor = freed; dealloc_major = freed });
    at_exit (fun () ->
      (* the garbage not yet swept would be counted as live: collect it first *)
      if live_mode then (Gc.full_major (); Gc.full_major ());
      Gc.Memprof.stop ();
      let incl = Hashtbl.create 1024 and excl = Hashtbl.create 1024 and total = ref 0 in
      let bump t k n = Hashtbl.replace t k (n + Option.value ~default:0 (Hashtbl.find_opt t k)) in
      Hashtbl.iter (fun key r ->
        total := !total + !r;
        let fs = String.split_on_char ';' key in
        List.iter (fun f -> bump incl f !r) (List.sort_uniq compare fs);
        (match List.rev fs with f :: _ -> bump excl f !r | [] -> ())) stacks;
      let o = open_diag_out "FORMALRV_VM_MEMPROF" path in
      let dump label t = Hashtbl.fold (fun k n acc -> (n, k) :: acc) t [] |> List.sort compare |> List.rev
        |> List.iteri (fun i (n, k) -> if i < 300 then
             Printf.fprintf o "%s %d %.1f%% %s\n" label n (100. *. float n /. float (max 1 !total)) k) in
      Printf.fprintf o "samples %d rate %g\n" !total rate;
      dump "self" excl; dump "incl" incl;
      dump "stack" (let t = Hashtbl.create 1024 in Hashtbl.iter (fun k r -> Hashtbl.replace t k !r) stacks; t);
      if live_mode then begin
        let lincl = Hashtbl.create 1024 and lexcl = Hashtbl.create 1024 and ltotal = ref 0 in
        Hashtbl.iter (fun key r -> if !r > 0 then begin
          ltotal := !ltotal + !r;
          let fs = String.split_on_char ';' key in
          List.iter (fun f -> bump lincl f !r) (List.sort_uniq compare fs);
          (match List.rev fs with f :: _ -> bump lexcl f !r | [] -> ()) end) live;
        let ldump label t = Hashtbl.fold (fun k n acc -> (n, k) :: acc) t [] |> List.sort compare |> List.rev
          |> List.iteri (fun i (n, k) -> if i < 300 then
               Printf.fprintf o "%s %d %.1f%% %s\n" label n (100. *. float n /. float (max 1 !ltotal)) k) in
        (* samples / rate words, 8 bytes each, estimates the live heap *)
        Printf.fprintf o "live samples %d estimated_live_mb %.0f\n" !ltotal (float !ltotal *. 8. /. rate /. 1048576.);
        ldump "liveself" lexcl; ldump "liveincl" lincl;
        ldump "livestack" (let t = Hashtbl.create 1024 in Hashtbl.iter (fun k r -> if !r > 0 then Hashtbl.replace t k !r) live; t)
      end;
      close_out o)
let time_probe where =
  probe_bump where;
  incr time_probe_count;
  if !time_probe_count land 1023 = 0 then (!diag_tick (); Vm_progress.probe where);
  if !time_probe_count land 1023 = 0 then match time_limit_early with
    | Some l when Sys.time () > l -> raise (limit_passed "TIME_LIMIT" 0 (Printf.sprintf "more than %.0f cpu seconds (%s)" l where))
    | _ -> ()
(* Step U: an `every` loop walks its body once per residue class of its index (modulus). *)
exception Residue_split of string * int
(* Residue-class symbols "loop#N%p=r": the index of loop#N, known to be r modulo p. *)
let residue_info : (string, Z.t * Z.t * string) Hashtbl.t = Hashtbl.create 16
let residue_capable : (string, unit) Hashtbl.t = Hashtbl.create 64
let no_residue : (string, unit) Hashtbl.t = Hashtbl.create 16
let residue_owner v = match Hashtbl.find_opt residue_info v with Some (_,_,b) -> b | None -> v
let fail line code message =
  (* A generated expression can be megabytes long. Keep diagnostics useful
     without copying that expression into persistent JSON reports. *)
  let message=if String.length message<=2048 then message else
    let boundary=ref 2048 in
    while !boundary>0 && Char.code message.[!boundary] land 0xc0=0x80 do decr boundary done;
    String.sub message 0 !boundary ^ "\n[diagnostic truncated]" in
  raise (Error (code, message, line))
let trim = String.trim
let starts prefix s = String.starts_with ~prefix s
let ends suffix s = String.ends_with ~suffix s
let sub s a b = String.sub s a (b-a)
let cut s at = sub s 0 at, sub s (at+1) (String.length s)
(* Compiled patterns are shared; matching semantics are unchanged. *)
let regexp_cache : (string, Str.regexp) Hashtbl.t = Hashtbl.create 64
let cached_regexp kind make key = let k=kind^key in match Hashtbl.find_opt regexp_cache k with
  | Some r -> r | None -> let r=make key in Hashtbl.add regexp_cache k r; r
let literal_re = cached_regexp "s:" Str.regexp_string
let pattern_re = cached_regexp "r:" Str.regexp
let replace old fresh s = Str.global_replace (literal_re old) fresh s
let checked line n = if n < 0 then fail line "ARITHMETIC_OVERFLOW" "negative natural or integer overflow"; n
let add line a b = if a < 0 || b < 0 || a > max_int-b then fail line "ARITHMETIC_OVERFLOW" "natural addition overflow"; a+b
let mul line a b = if a < 0 || b < 0 || (b<>0 && a>max_int/b) then fail line "ARITHMETIC_OVERFLOW" "natural multiplication overflow"; a*b
let signed_add line a b =
  if (b>0 && a>max_int-b) || (b<0 && a<(-max_int)-b) then fail line "ARITHMETIC_OVERFLOW" "signed addition overflow"; a+b
let signed_mul line a b =
  let n=mul line (abs a) (abs b) in if (a<0) <> (b<0) then -n else n
let ceil line n d = if d<=0 then fail line "DURATION" "positive service interval required";
  add line (n/d) (if n mod d=0 then 0 else 1)
let rate line count duration = ceil line (mul line 1000 count) duration
let number line s = try checked line (int_of_string s) with Failure _ -> fail line "INTEGER" ("invalid or oversized natural: "^s)

let split ?(sep=',') s =
  let depth=ref 0 and last=ref 0 and acc=ref [] in
  String.iteri (fun i c ->
    if c='(' || c='[' || c='{' then incr depth;
    if c=')' || c=']' || c='}' then decr depth;
    if !depth<0 then fail 0 "SYNTAX" "unbalanced delimiters";
    if c=sep && !depth=0 then (acc:=trim(sub s !last i)::!acc; last:=i+1)) s;
  if !depth<>0 then fail 0 "SYNTAX" "unbalanced delimiters";
  if trim s="" then [] else List.rev (trim(sub s !last (String.length s))::!acc)
let find s part = try Some (Str.search_forward (literal_re part) s 0) with Not_found -> None
let split_at line s part = match find s part with
  | Some i -> trim(sub s 0 i), trim(sub s (i+String.length part) (String.length s))
  | None -> fail line "SYNTAX" ("expected "^part^" in "^String.sub s 0 (min 100 (String.length s)))
let match_re pattern s =
  let re=pattern_re pattern in
  if Str.string_match re s 0 && Str.match_end()=String.length s then
    let rec groups i acc = try groups (i+1) (Str.matched_group i s::acc) with Invalid_argument _ | Not_found -> List.rev acc in
    Some (groups 1 []) else None

(* Algorithm scalars (RSA moduli, constants, bit masks) are unbounded naturals.
   Concrete machine quantities/affine indices retain checked native bounds.
   Promoting an intermediate never wraps it or substitutes a small witness. *)
let large_limit = 1000000
let limited_z line z =
  if Z.numbits z > large_limit then fail line "ARITHMETIC_LIMIT" "constant exceeds the one-million-bit evaluation limit";z
let natural_z line s =
  if trim s="" then fail line "INTEGER" "empty natural";
  let z=try Z.of_string s with Invalid_argument _->fail line "INTEGER" ("invalid natural: "^s) in
  if Z.sign z<0 then fail line "INTEGER" "negative natural";limited_z line z
let zint line what z = if not(Z.fits_int z) then
  fail line "ARITHMETIC_OVERFLOW" (Printf.sprintf "%s exceeds the native resource/index range (value has %d bits, about %s); large algorithm parameters remain supported"
    what (Z.numbits z) (let t=Z.to_string z in if String.length t<=24 then t else Printf.sprintf "%se%d" (String.sub t 0 6) (String.length t-1))) else Z.to_int z
let zpow line a b =
  if Z.equal b Z.zero then Z.one else if Z.equal a Z.zero then Z.zero
  else if Z.equal a Z.one then Z.one else
  if not(Z.fits_int b) || Z.gt b (Z.of_int large_limit) ||
     Z.gt (Z.mul b (Z.of_int (max 1 (Z.numbits a-1)))) (Z.of_int large_limit) then
    fail line "ARITHMETIC_LIMIT" "power exceeds the one-million-bit evaluation limit"
  else limited_z line (Z.pow a (Z.to_int b))
let zbin line op a b = limited_z line (match op with
 | '+'->Z.add a b | '-'->Z.max Z.zero (Z.sub a b) | '*'->Z.mul a b
 | '/'->if Z.equal b Z.zero then Z.zero else Z.div a b
 | '%'->if Z.equal b Z.zero then a else Z.rem a b
 | '^'->zpow line a b | _->fail line "EXPRESSION" "unknown operator")
type table = { entries:Z.t array; prefix_max:Z.t array }
let input_tables : (string,table) Hashtbl.t = Hashtbl.create 8
(* A universally quantified table is usable only by interval guard analysis.
   Its values are never invented for an address, timestamp, or resource count. *)
let bounded_tables : (string,int * Z.t * Z.t) Hashtbl.t = Hashtbl.create 8
let input_scalars : (string * Z.t) list ref = ref []
let input_natural line s =
  if s="" || not(String.for_all(fun c->c>='0' && c<='9') s) then
    fail line "INPUT_VALUE" "execution values must be decimal natural numbers";
  natural_z line s
let read_inputs path =
  let channel=open_in_bin path and line=ref 0 and names=Hashtbl.create 16 in
  Fun.protect ~finally:(fun ()->close_in_noerr channel) (fun ()->
    try while true do
      incr line;
      let text=trim(List.hd(String.split_on_char '#' (input_line channel))) in
      if text<>"" then (
        let name,value=split_at !line text "=" in
        if match_re "[a-zA-Z_][a-zA-Z0-9_']*" name=None then
          fail !line "INPUT_SYNTAX" "execution input needs an identifier";
        if Hashtbl.mem names name then fail !line "INPUT_DUPLICATE" ("duplicate execution input "^name);
        Hashtbl.add names name ();
        if starts "bound[" value then (
          if not(ends "]" value) then fail !line "INPUT_SYNTAX" ("missing ] for bounded table "^name);
          match split(sub value 6 (String.length value-1)) with
          | [extent;lower;upper] ->
            let extent=zint !line "bounded table extent" (input_natural !line extent)
            and lower=input_natural !line lower and upper=input_natural !line upper in
            if Z.gt lower upper then fail !line "INPUT_VALUE" "bounded table lower endpoint exceeds upper endpoint";
            Hashtbl.add bounded_tables name (extent,lower,upper)
          | _ -> fail !line "INPUT_SYNTAX" "bounded table needs extent, lower, upper")
        else if starts "[" value then (
          if not(ends "]" value) then fail !line "INPUT_SYNTAX" ("missing ] for table "^name);
          let cells=split(sub value 1 (String.length value-1)) in
          if List.length cells>1000000 then fail !line "INPUT_LIMIT" "table exceeds one million entries";
          let entries=Array.of_list(List.map(input_natural !line) cells) in
          let prefix_max=Array.make (Array.length entries+1) Z.zero in
          Array.iteri(fun i n->prefix_max.(i+1)<-Z.max prefix_max.(i) n) entries;
          Hashtbl.add input_tables name {entries;prefix_max};
          Symsum.set_table name entries)
        else input_scalars:=(name,input_natural !line value)::!input_scalars)
    done with End_of_file->())
(* Rule E (prototype, off by default). [table_blocked]: the table read that last refused to give
   one exact affine value over the region (name, universally bounded?). *)
let abstract_tables = Sys.getenv_opt "FORMALRV_VM_ABSTRACT_TABLE_ARGS" = Some "1"
let table_blocked : (string * bool) option ref = ref None
let table_values line name maximum =
  if Hashtbl.mem bounded_tables name then (table_blocked:=Some (name,true); fail line "NONUNIFORM_LOOP"
    ("universally bounded table "^name^" cannot provide an exact execution value"));
  match Hashtbl.find_opt input_tables name with
  | Some t->if maximum then t.prefix_max else t.entries
  | None->fail line "TABLE_INPUT" ("missing explicit execution table "^name^"; supply --inputs FILE")

type expr = N of int | Large of Z.t | V of string | Bin of char * expr * expr
  | Table of string * expr | TableMax of string * expr
  | Sum of string * expr * expr
let parse_expression line text =
  let s=replace "·" "*" text and pos=ref 0 in
  let len=String.length s in
  let space () = while !pos<len && (s.[!pos]=' ' || s.[!pos]='\t') do incr pos done in
  let expect c = space(); if !pos>=len || s.[!pos]<>c then
    fail line "EXPRESSION" ("expected "^String.make 1 c^" in table expression"); incr pos in
  let rec parse minimum =
    space(); if !pos>=len then fail line "EXPRESSION" "incomplete expression";
    let left = if s.[!pos]='(' then (
      incr pos; space();
      if !pos+1<len && s.[!pos]='\xce' && s.[!pos+1]='\xa3' then (
        (* (Σ v < n . body): the sum of body over 0 <= v < n *)
        pos:= !pos+2; space();
        let start= !pos in
        while !pos<len && (match s.[!pos] with 'a'..'z'|'A'..'Z'|'0'..'9'|'_'|'\'' -> true | _ -> false) do incr pos done;
        let binder=sub s start !pos in
        if binder="" then fail line "EXPRESSION" "a sum needs a binder";
        expect '<'; let bound=parse 0 in expect '.'; let body=parse 0 in expect ')';
        Sum(binder,bound,body))
      else (
      let e=parse 0 in space();
      if !pos>=len || s.[!pos]<>')' then fail line "EXPRESSION" "missing closing parenthesis";
      incr pos; e))
    else (
      let start= !pos in
      while !pos<len && (match s.[!pos] with 'a'..'z'|'A'..'Z'|'0'..'9'|'_'|'\'' -> true | _ -> false) do incr pos done;
      if !pos=start then fail line "EXPRESSION" ("unsupported expression near "^sub s start (min len (start+50)));
      let name=sub s start !pos in if name.[0]>='0' && name.[0]<='9' then
        let n=natural_z line name in if Z.fits_int n then N(Z.to_int n) else Large n else (
        space();
        if !pos<len && s.[!pos]='[' then (
          incr pos; let index=parse 0 in expect ']';Table(name,index))
        else if name="tablemax" && !pos<len && s.[!pos]='(' then (
          incr pos;space();let start= !pos in
          while !pos<len && (match s.[!pos] with 'a'..'z'|'A'..'Z'|'0'..'9'|'_'|'\''->true|_->false) do incr pos done;
          let table=sub s start !pos in
          if match_re "[a-zA-Z_][a-zA-Z0-9_']*" table=None then fail line "EXPRESSION" "tablemax needs a table identifier";
          expect ',';let bound=parse 0 in expect ')';TableMax(table,bound))
        else V name)) in
    more minimum left
  and more minimum left =
    space();
    let prec = if !pos>=len then -1 else match s.[!pos] with '+'|'-'->1 | '*'|'/'|'%'->2 | '^'->3 | _ -> -1 in
    if prec<minimum then left else
      let op=s.[!pos] in incr pos;
      let right=parse (if op='^' then prec else prec+1) in more minimum (Bin(op,left,right))
  in let e=parse 0 in space(); if !pos<>len then fail line "EXPRESSION" ("unparsed expression: "^text); e

(* Step SE: whether an expression reads variable [v] (a sum's own binder shadows it). *)
let rec expr_mentions v = function
  | N _ | Large _ -> false
  | V x -> x = v
  | Bin (_, a, b) -> expr_mentions v a || expr_mentions v b
  | Table (_, e) | TableMax (_, e) -> expr_mentions v e
  | Sum (x, n, body) -> expr_mentions v n || (x <> v && expr_mentions v body)
(* The universally bounded tables an expression reads. *)
let rec bounded_reads acc = function
  | N _ | Large _ | V _ -> acc
  | Table (n, e) | TableMax (n, e) ->
    bounded_reads (if Hashtbl.mem bounded_tables n && not (List.mem n acc) then n :: acc else acc) e
  | Bin (_, a, b) | Sum (_, a, b) -> bounded_reads (bounded_reads acc a) b
(* Pinned subexpressions: while one value of a bounded-table step is checked, a structurally equal
   expression evaluates to that value. A pin lapses in a callee frame and where a variable it reads
   is rebound, so it only ever names the same quantity of the same trip. *)
let pins : (expr * Z.t) list ref = ref []
let pinned e = match !pins with [] -> None | ps -> List.assoc_opt e ps

(* Immutable text syntax is independent of argument bindings. Cache successful
   parses only; errors retain the actual caller line. Bound retained cache size. *)
let expression_cache : (string,expr) Hashtbl.t = Hashtbl.create 4096
let expression line text = match Hashtbl.find_opt expression_cache text with
 | Some e -> e
 | None -> let e=parse_expression line text in
   if Hashtbl.length expression_cache>=20000 then Hashtbl.clear expression_cache;
   Hashtbl.add expression_cache text e;e

(* Affine expressions preserve cancellation of translated range endpoints.
   A binder has a proven finite interval. Truncated subtraction is affine only
   if its sign is uniform on that whole interval; otherwise refuse. *)
type affine = { c:Z.t; terms:(string * Z.t) list }
(* Identities, addresses and their loop strides are unbounded naturals: an
   hours-long fault-tolerant schedule allocates more fresh SSA identities than a
   machine word holds. Physical quantities (times, qubit counts, services) are
   still converted back through [zint] and refuse loudly if they ever overflow. *)
let scalar n = {c=Z.of_int n;terms=[]}
let scalar_z n = {c=n;terms=[]}
let scalar_value a = a.c
let combine line sign a b =
  let signed x = if sign>=0 then x else Z.neg x in
  let c=limited_z line (Z.add a.c (signed b.c)) in
  if a.terms=[] && b.terms=[] then {c;terms=[]} else
  (* The terms of [a] (a later coefficient of a symbol replacing an earlier one), then each term of
     [b] in order added to its symbol's coefficient (0 when absent); the result has the nonzero
     coefficients, sorted by symbol. Kept as a list sorted by symbol while it is built: terms are
     few, and a list sorted by distinct symbols is the result's order. *)
  let rec put v f = function
    | [] -> [v,f Z.zero]
    | ((w,x) as p)::rest -> let o=compare v w in
      if o=0 then (v,f x)::rest else if o<0 then (v,f Z.zero)::p::rest else p::put v f rest in
  let rec sorted = function
    | (v,_)::(((w,_)::_) as rest) -> compare v w<0 && sorted rest
    | _ -> true in
  (* Both lists sorted by distinct symbols (as [combine] leaves them): one merge, with the same
     sums ([limited_z] on every term of [b], a term of [a] alone kept as it is) and the same order
     as the insertions below; otherwise the insertions. *)
  if sorted a.terms && sorted b.terms then (
    let rec merge xs ys = match xs, ys with
      | [], [] -> []
      | (v,k)::xs', [] -> if Z.equal k Z.zero then merge xs' [] else (v,k)::merge xs' []
      | [], (w,k)::ys' -> let x=limited_z line (signed k) in if Z.equal x Z.zero then merge [] ys' else (w,x)::merge [] ys'
      | ((v,k)::xs' as l1), ((w,j)::ys' as l2) ->
        let o=compare v w in
        if o=0 then (let x=limited_z line (Z.add k (signed j)) in if Z.equal x Z.zero then merge xs' ys' else (v,x)::merge xs' ys')
        else if o<0 then (if Z.equal k Z.zero then merge xs' l2 else (v,k)::merge xs' l2)
        else (let x=limited_z line (signed j) in if Z.equal x Z.zero then merge l1 ys' else (w,x)::merge l1 ys') in
    {c;terms=merge a.terms b.terms})
  else
  let terms=if sorted a.terms then a.terms else List.fold_left (fun t (v,k)->put v (fun _->k) t) [] a.terms in
  let terms=List.fold_left (fun t (v,k)->put v (fun x->limited_z line (Z.add x (signed k))) t) terms b.terms in
  {c;terms=List.filter (fun (_,k)->not (Z.equal k Z.zero)) terms}
let scale line k a = if Z.equal k Z.zero then scalar 0 else
  {c=limited_z line (Z.mul k a.c);terms=List.map(fun(v,n)->v,limited_z line (Z.mul k n))a.terms}
(* Abstract classical call arguments: a value that is exact per trip but not
   affine in a loop index (for example cst*2^i % 2^n) is bound to a symbol with
   interval bounds. Only interval reasoning may use it (0/1 guards become
   all-taken bounds); any exact use refuses. The name encodes the bounds, so a
   cached callee summary can never be reused under wider bounds. *)
let abstract_bounds : (string, Z.t * Z.t) Hashtbl.t = Hashtbl.create 16
let abstract_prefix = "abstract#"
let exact_call_lines : (int * string, unit) Hashtbl.t = Hashtbl.create 16
(* Parametric call summaries. A callee formal that occurs only inside operand
   or table brackets and in call arguments may be walked as a universally
   quantified parameter symbol with domain [0, 2^128]. Every rule that consults
   a symbol's bounds is already sound for all values in them (loop bodies rely
   on the same property), so the summary holds for every parameter value; it is
   instantiated by substituting the actual arguments. Register-bound and
   bounded-table extent checks on parameter-dependent indices cannot hold for
   the whole domain; they are deferred as obligations carried in the summary and
   checked exactly once the parameters are substituted. Any refusal of the
   parametric walk falls back to the exact walk. *)
let param_prefix = "param#"
(* Formals a gadget's parametric walk showed must stay concrete (a parameter times a loop index). *)
let param_excluded : (string, string list) Hashtbl.t = Hashtbl.create 16
(* Formals kept concrete together with others because all were numbers at that call
   ([param_joint]), each one's first numeric argument since and whether a later call gave another
   ([param_seen]), and the formals walked as parameters again ([param_reinstated]). A joint formal
   whose argument then varies from call to call is walked as a parameter again, once: kept, it
   costs a walk per value (m = 2*u + 1 at each trip of u, beside t = 1024 at every call). *)
let param_joint : (string * string, unit) Hashtbl.t = Hashtbl.create 16
let param_seen : (string * string, Z.t * bool) Hashtbl.t = Hashtbl.create 64
let param_reinstated : (string * string, unit) Hashtbl.t = Hashtbl.create 16
exception Retry_param of int (* the depth of the walk whose parameters changed *)
let param_big = Z.shift_left Z.one 128
let is_param v = starts param_prefix v
let has_param a = List.exists (fun (v,_) -> is_param v) a.terms
let param_symbol depth f =
  let s = param_prefix ^ string_of_int depth ^ "#" ^ f in
  if not (Hashtbl.mem abstract_bounds s) then Hashtbl.replace abstract_bounds s (Z.zero, param_big); s
type obligation = string * affine * Z.t
type obligation_table = (string * (string * Z.t) list, Z.t * Z.t) Hashtbl.t
let obligation_add (t:obligation_table) (reg,base,count) =
  let key=(reg,base.terms) and stop=Z.add base.c count in
  match Hashtbl.find_opt t key with
  | None->Hashtbl.replace t key (base.c,stop)
  | Some(a,b)->Hashtbl.replace t key (Z.min a base.c,Z.max b stop)
let obligation_list (t:obligation_table) =
  Hashtbl.fold (fun (reg,terms) (a,b) acc->(reg,{c=a;terms},Z.sub b a)::acc) t []
(* Disjointness obligations ("D:read width:write width:serial", E for qubits) carry a serial so
   the interval table never takes their hull; [merge_disjointness] merges them exactly. *)
let disjoint_serial = ref 0
(* "K:rw:ww:_" on X + [c, c + count - 1] holds iff X avoids [-ww - c - count + 2, rw - c - 1].
   One obligation per maximal union interval of each (kind, shape), rewritten with c = 0 and
   count = 1: rw = hi + 1, ww = 1 - lo. *)
let merge_disjointness l =
  let groups=Hashtbl.create 8 and rest=ref [] and plain=ref true in
  List.iter (fun ((reg,base,count) as o) ->
    match String.split_on_char ':' reg with
    | [kind; rw; ww; _] when kind="D" || kind="E" || kind="U" || starts "B#" kind ->
      plain:=false;
      let fl=Z.sub (Z.sub (Z.of_int 2) (Z.add (Z.of_string ww) base.c)) count
      and fh=Z.sub (Z.pred (Z.of_string rw)) base.c in
      if Z.leq fl fh then (
        let key=(kind,base.terms) in
        Hashtbl.replace groups key ((fl,fh)::Option.value ~default:[] (Hashtbl.find_opt groups key)))
    | _ -> rest:=o :: !rest) l;
  if !plain then l else
  Hashtbl.fold (fun (kind,terms) ivs acc ->
    let sorted=List.sort (fun (a,_) (b,_) -> Z.compare a b) ivs in
    let merged=List.fold_left (fun acc (a,b) -> match acc with
      | (x,y)::tl when Z.leq a (Z.succ y) -> (x,Z.max y b)::tl
      | _ -> (a,b)::acc) [] sorted in
    List.fold_left (fun acc (fl,fh) ->
      incr disjoint_serial;
      (Printf.sprintf "%s:%s:%s:%d" kind (Z.to_string (Z.succ fh)) (Z.to_string (Z.sub Z.one fl)) !disjoint_serial,
       {c=Z.zero;terms}, Z.one) :: acc) acc merged) groups (List.rev !rest)
let compact_obligations l = match l with
  | [] -> l
  | [_] -> merge_disjointness l
  | _ -> let t=Hashtbl.create 8 in List.iter (obligation_add t) l; merge_disjointness (obligation_list t)
let obligation_sink : obligation_table ref = ref (Hashtbl.create 1)
let defer o = obligation_add !obligation_sink o
(* "B#id:rw:ww:_": two borrowed groups of a loop whose shapes differ through a parameter, assumed
   disjoint in a parametric summary and checked once the parameters are concrete. [id] names the
   two groups for the refusal. *)
let borrow_groups : (int, string) Hashtbl.t = Hashtbl.create 16
let borrow_ids : (string, int) Hashtbl.t = Hashtbl.create 16
let borrow_serial = ref 0
(* One id per loop (not per group pair): a loop borrowing thousands of groups from two parametric
   bases yields thousands of obligations on the same difference of parameters, differing only in
   constants and widths. They share a kind, so [merge_disjointness] replaces them by the exact
   union of their forbidden intervals; a refusal names the loop and its first such pair. *)
let borrow_id line description =
  match Hashtbl.find_opt borrow_ids (string_of_int line) with
  | Some i -> i
  | None -> incr borrow_serial; Hashtbl.replace borrow_ids (string_of_int line) !borrow_serial;
    Hashtbl.replace borrow_groups !borrow_serial description; !borrow_serial
let interval line bounds a = List.fold_left(fun(lo,hi)(v,k)->
  let l,h=match List.assoc_opt v bounds with
    | Some (l,h)->Z.of_int l,Z.of_int h
    | None->(match Hashtbl.find_opt abstract_bounds v with
      | Some x->x
      | None->fail line "INTERNAL" ("missing binder "^v)) in
  Z.add lo (Z.mul k (if Z.sign k>=0 then l else h)),
  Z.add hi (Z.mul k (if Z.sign k>=0 then h else l))) (a.c,a.c) a.terms
let constant_z line what a = if a.terms<>[] then fail line "NONUNIFORM_LOOP" (what^" varies with a loop index; no closed-form summary rule is implemented for this shape ["^String.concat "," (List.map fst a.terms)^"]");
  if Z.sign a.c<0 then fail line "ARITHMETIC_OVERFLOW" "negative natural or integer overflow"; a.c
let constant line what a = zint line what (constant_z line what a)
(* The relational range of an affine value (installed with the symbolic evaluator). *)
let relational_range : (int -> (string * (int * int)) list -> affine -> (Z.t * Z.t) option) ref =
  ref (fun _ _ _ -> None)
(* The same for the non-constant part alone (the memo [relational_memo] of Step Y3), and how many
   times that memo has been emptied: a value read from it stays its value until it is emptied. *)
let relational_terms_range : (int -> (string * (int * int)) list -> (string * Z.t) list -> (Z.t * Z.t) option) ref =
  ref (fun _ _ _ -> None)
let relational_generation = ref 0
(* The box interval of d, narrowed by triangular step-loop bounds when [decided] fails on it. *)
let refined_interval line bounds d decided =
  let lo,hi=interval line bounds d in
  if decided lo hi then lo,hi else
  let () = probe_bump "relational refinement" in
  match !relational_range line bounds d with
  | Some (l,h) -> Z.max lo l,Z.min hi h
  | None -> lo,hi
let table_interval line name values lo hi =
  if lo<0 || hi>=Array.length values then fail line "TABLE_BOUNDS"
    (Printf.sprintf "table %s needs indices %d..%d but has %d supplied entries" name lo hi (Array.length values))
let bounded_table_interval line name extent maximum lo hi =
  if lo<0 || (if maximum then hi>extent else hi>=extent) then fail line "TABLE_BOUNDS"
    (Printf.sprintf "bounded table %s needs indices %d..%d outside declared extent %d" name lo hi extent)
let nonaffine_prefix = "nonaffine loop-dependent operand on "
(* Strict parameters. Before the rule of [eval] for "x and y differ", a formal that stands in a
   loop bound, a time or a selector was never a parameter, so no parameter could reach the places
   where a bound that has no exact value is taken another way (a trip that may run, a selector by
   its interval, a count read as a symbolic value, a refusal answered by cutting a loop). With
   that rule such a formal is tried as one when it stands there only inside that form
   ([param_formals]). Those are the strict parameters of the walk, by their symbols, for the time
   of the walk, and the rule is taken on them alone. A strict parameter is read by the affine
   evaluator only: the interval evaluator and the symbolic evaluator refuse where they would
   read one. A refusal that names one, from any of the three, is raised as [Param_refusal],
   which no handler between the evaluation and the nearest parametric walk takes (the one probe
   that asks whether an `every` loop reads as a step loop answers no). It names strict
   parameters only ([refuse_on_params]). A parametric walk that owns none of them lets it
   through as it is; at the walk that owns one it becomes the ordinary refusal on a parameter
   there, and that walk keeps the strict formal at the caller's values, as it was before the
   rule, and is made again. A formal refused once stays at the
   caller's values for its gadget for the rest of the run. *)
exception Param_refusal of string * int
let strict_params : (string, unit) Hashtbl.t = Hashtbl.create 16
let strict_among (a:affine) =
  if Hashtbl.length strict_params=0 then [] else
  List.filter_map (fun (v,_) -> if Hashtbl.mem strict_params v then Some v else None) a.terms
let refuse_on_params line params =
  (* Where a strict parameter is among them, the refusal names the strict ones alone. Before the
     rule that formal was a number: only its walk has to keep it at the caller's values. A
     parameter that is not strict and is named with it is not this refusal's matter (the walk
     that owns it would keep it concrete for the rest of the run, where before the rule it stayed
     a parameter); if the operand still refuses once the strict one is a number, it is named then. *)
  match List.filter (Hashtbl.mem strict_params) params with
  | [] -> fail line "NONUNIFORM_LOOP" (nonaffine_prefix^String.concat "," params)
  | strict -> raise (Param_refusal (nonaffine_prefix^String.concat "," strict,line))
(* The symbolic or the interval evaluator about to read a value that holds a strict parameter. *)
let strict_read line (a:affine) = match strict_among a with
  | [] -> ()
  | params -> raise (Param_refusal (nonaffine_prefix^String.concat "," (List.sort_uniq compare params),line))
let table_affine line bounds name maximum index =
  (* Every covered entry is checked. A nonuniform table is partitioned exactly,
     subject to the existing region limit, never inferred from samples. *)
  if maximum && index.terms=[] && Z.equal(scalar_value index) Z.zero then scalar 0 else
  let values=table_values line name maximum in
  let lo,hi=if index.terms=[] then let i=constant line "table index" index in i,i
    else (
      (* A parameter of a parametric walk stands for every natural up to 2^128, so the interval of
         an index that holds one is the summary domain, not a set of table positions: it says
         nothing about the entry read. Name the parameters (as every other operation that needs a
         parameter's value does); the walk that owns them keeps those formals at the caller's
         values, where the index is read, and bounds-checked, exactly as without the walk. *)
      if has_param index then refuse_on_params line
        (List.sort_uniq compare (List.filter_map (fun (v,_) -> if is_param v then Some v else None) index.terms));
      let l,h=interval line bounds index in
      let l,h=match !relational_range line bounds index with Some (rl,rh)->Z.max l rl,Z.min h rh | None->l,h in
      zint line "table index" l,zint line "table index" h) in
  table_interval line name values lo hi;
  if lo=hi then scalar_z values.(lo) else
  let slope=Z.sub values.(lo+1) values.(lo) in
  let linear=ref true in
  for i=lo+2 to hi do
    if not(Z.equal (Z.sub values.(i) values.(i-1)) slope) then linear:=false
  done;
  if !linear then (
    if Z.equal slope Z.zero then scalar_z values.(lo) else
    let shift=Z.sub values.(lo) (Z.mul slope (Z.of_int lo)) in
    combine line 1 (scalar_z shift) (scale line slope index))
  else match (table_blocked:=Some (name,false); index.terms) with
  | [v,_]->(match List.assoc_opt v bounds with
      | Some (first,last) ->
        (* a sum's binder is not a loop: the sum takes its terms one by one (F4) *)
        if first<last && not (starts "sum#" v) then raise(split_request ("table-index "^name) v (first+(last-first)/2+1));
        fail line "NONUNIFORM_LOOP" "nonuniform table index"
      | None -> fail line "NONUNIFORM_LOOP" "nonuniform table index on a lifted argument")
  | terms->
    (* X14: several loop indices, as for a truncated subtraction in several (eval_bin '-'): split
       the one with the smallest remaining range first (down to single trips if needed), until
       one index is left or the entries read are uniform. A sum's binder is not a loop. *)
    let candidates=List.filter_map (fun (v,_)->match List.assoc_opt v bounds with
      | Some (l,h) when l<h && not (starts "sum#" v) -> Some (h-l,v,l,h) | _ -> None) terms in
    (match List.sort compare candidates with
     | (_,v,l,h)::_ -> raise (split_request ("table-indices "^name) v (l+(h-l)/2+1))
     | [] -> fail line "NONUNIFORM_LOOP" "nonuniform table depends on multiple loop indices")
(* A failure a parameter caused: name the parameters, so the parametric walk keeps them concrete. *)
let fail_on_params line reason (operands:affine list) =
  match List.sort_uniq compare (List.concat_map (fun a -> List.filter_map (fun (v,_) ->
      if is_param v then Some v else None) a.terms) operands) with
  | [] -> fail line "NONUNIFORM_LOOP" reason
  | params -> refuse_on_params line params
(* Bindings introduced inside one gadget frame (shared-expression singletons and
   loop binders) live in a scoped table: pushed on entry, popped on exit, so the
   innermost binding wins exactly as in the former association list. A callee
   frame starts with an empty table; formals and globals stay in [env]. *)
let frame_bindings : (string, affine) Hashtbl.t ref = ref (Hashtbl.create 64)
let lookup_var env v = match Hashtbl.find_opt !frame_bindings v with
  | Some a -> Some a
  | None -> List.assoc_opt v env
let with_binding v a run =
  let saved_pins = !pins in
  (match saved_pins with [] -> () | ps -> pins := List.filter (fun (e,_) -> not (expr_mentions v e)) ps);
  Hashtbl.add !frame_bindings v a;
  Fun.protect ~finally:(fun () -> Hashtbl.remove !frame_bindings v; pins := saved_pins) run
(* A contract's fields read the contract's own scope (its formals in [env], and the globals), never
   the bindings of the frame being walked, which would shadow them. *)
let with_contract_scope run =
  let saved = !frame_bindings and saved_pins = !pins in
  frame_bindings := Hashtbl.create 8; pins := [];
  Fun.protect ~finally:(fun () -> frame_bindings := saved; pins := saved_pins) run
let with_fresh_frame run =
  let saved = !frame_bindings and saved_pins = !pins in
  frame_bindings := Hashtbl.create 64; pins := [];
  Fun.protect ~finally:(fun () -> frame_bindings := saved; pins := saved_pins) run
let symbolic_sum : (int -> (string * affine) list -> (string * (int * int)) list -> expr -> Z.t option) ref =
  ref (fun _ _ _ _ -> None)
let wires_differ_on = Sys.getenv_opt "FORMALRV_VM_NO_WIRES_DIFFER"<>Some "1"
(* Above 0 while a contract's fields are evaluated ([spec_value], [spec_time]): the general case
   only. Those figures are compared and charged from the caller's frame and then kept with the
   callee's summary, which another caller finds again without them being evaluated; an
   obligation deferred there would stay with the first caller alone. *)
let wires_differ_hold = ref 0
let without_wires_differ f =
  incr wires_differ_hold;
  match f () with v -> decr wires_differ_hold; v | exception e -> decr wires_differ_hold; raise e
(* the constant quotient rule of [seval] (FORMALRV_VM_NO_FLOOR_CONSTANT=1: floors kept as atoms) *)
let floor_constant = ref (Sys.getenv_opt "FORMALRV_VM_NO_FLOOR_CONSTANT" <> Some "1")
(* the product rule of [eval] (FORMALRV_VM_NO_PRODUCT_ZERO=1: products from the left only) *)
let product_zero = ref (Sys.getenv_opt "FORMALRV_VM_NO_PRODUCT_ZERO" <> Some "1")
let rec eval line env bounds e = match pinned e with Some z -> scalar_z z | None -> match e with
 | Sum _ as e->
   (match !symbolic_sum line env bounds e with
    | Some z->scalar_z z
    | None->fail line "NONUNIFORM_LOOP" "a sum varies with a loop index; it is exact only where spans and steps are read")
 | N n->scalar n
 | Large n->scalar_z n
 | V v->(match lookup_var env v with Some n->n |None->fail line "UNBOUND_PARAMETER" ("no value for "^v))
 | Table(name,index)->table_affine line bounds name false (eval line env bounds index)
 | TableMax(name,bound)->table_affine line bounds name true (eval line env bounds bound)
 | Bin('%',(Bin('^',x,y) as power),n) ->
   (* A modular power whose three operands are numbers: (x^y) % n by modular exponentiation. It
      is the number the general case computes, without building x^y (textbook Shor's
      a^(2^k) % N, whose power alone is over the evaluation limit). The condition is exactly the
      case the general case computes that way: three naturals, the divisor not 0 (x % 0 = x, so
      there the power itself is the value). The work is bounded as the evaluator's other steps
      are: bits of the exponent times bits of the divisor at most a thousand times the evaluation
      limit (4,096 by 2,048 for RSA-2048). When the condition holds each operand is evaluated
      once. When it does not, the general case evaluates the operands again and raises what it
      raised before; an operand that holds a sum is then counted twice by the sum evaluator's
      budget, which no verdict reads. *)
   let number z = match (try Some (eval line env bounds z)
                         with Error _ | Split_loop _ | Residue_split _ | Not_found -> None) with
     | Some (a:affine) when a.terms=[] && Z.sign a.c>=0 -> Some a.c
     | _ -> None in
   let divisor=number n in
   let exponent=match divisor with Some d when Z.sign d>0 -> number y | _ -> None in
   let base=match divisor, exponent with
     | Some d, Some k when Z.numbits k*Z.numbits d<=1000*large_limit -> number x
     | _ -> None in
   (match divisor, exponent, base with
    | Some d, Some k, Some b -> scalar_z (Z.powm b k d)
    | _ -> eval_bin line env bounds '%' power n)
 | Bin('-',N 1,(Bin('-',N 1,Bin('+',Bin('-',x,y),Bin('-',y',x'))) as inner))
   when wires_differ_on && !wires_differ_hold=0 && x=x' && y=y' ->
   (* "x and y differ", as the compiler prints it: 1 - (1 - (x - y + (y - x))), the subtractions
      truncated. On integers (x - y) + (y - x) is |x - y|, so the value is 1 where x <> y and 0
      where x = y. When x - y is an expression in strict parameters only ([strict_params]: the
      formals that are parameters on account of this form), and 0 lies in its interval, the
      general case below gives no value: a truncated subtraction in it
      refuses on the parameters, and the walk that owns them is made again with those formals at
      the caller's values (a gadget on two wires is then walked once per pair of wires). Here the
      value is 1, under an obligation that x - y is not 0 wherever the summary is used: the
      obligation of two operands a parametric summary takes as distinct (`U:1:1` on x - y, as an
      operand list defers it). It is deferred to the frame being walked, whose summary it joins,
      reaches a caller's summary by substitution, and is checked when the parameters get their
      values; where it fails the summary is not used and the call is walked exactly.
      The value is given only where the frame being walked is the one whose summary depends on it.
      A contract's fields are evaluated for the callee's kept summary from the caller's frame, so
      they take the general case ([wires_differ_hold]). In every other case (a difference with a
      loop index, an abstracted argument or a parameter that is not strict in it, an interval
      without 0, operands that do not evaluate) the general case runs, and a refusal of it that
      names a strict parameter ends the parametric walk for that strict formal ([Param_refusal];
      a parameter that is not strict is not named with it, and stays what it was).
      What a parametric walk under this value reaches (a trip, a call) is reached by the program
      only where the summary is used: the end-of-run checks MAINTENANCE_MODE and UNCHECKED_SPEC
      and the report's lists of gadgets (unreached, measured, called without a contract) read
      what the program's summary reached ([reach]). Three things in a report are still taken over
      every walk that was made, used or not, as before the rule: the prediction
      `would_refuse_require_specs` of a run without the option (the first refusal met,
      [rs_check]), the figures measured for a gadget in `contracts` (largest over its measured
      instances), and the interval of a bounded-table read in `bounded_table_envelope`.
      FORMALRV_VM_NO_WIRES_DIFFER=1: the general case always, and no formal tried as a parameter
      on account of the form. The switch is the rule's alone: what a summary reached is read from
      the program's summary with it as without it. *)
   let d=(try Some (combine line (-1) (eval line env bounds x) (eval line env bounds y))
          with Error _ | Split_loop _ | Residue_split _ | Not_found -> None) in
   (match d with
    | Some d when d.terms<>[] && List.for_all (fun (v,_) -> Hashtbl.mem strict_params v) d.terms
                  && (let lo,hi=interval line bounds d in Z.sign lo<=0 && Z.sign hi>=0) ->
      probe_bump "wires differ: 1 under an obligation";
      incr disjoint_serial;
      defer (Printf.sprintf "U:1:1:%d" !disjoint_serial, d, Z.one);
      scalar 1
    | _ -> eval_bin line env bounds '-' (N 1) inner)
 | Bin('*',_,_) as e when !product_zero ->
   (* A product, factor by factor from the left as before, with its constant factors folded
      together: a constant factor 0 makes it 0 whatever its other factors are, and constants
      scale a single factor that varies.  The compiler prints guarded terms in that form,
      42823*(i*m*wExp*(1 - (1 - (1 - nA)))*tablemax(...)), whose guard is 0 at nA = 2026: two
      loop indices met before the guard and were refused as nonlinear.  Where two varying
      factors remain the refusal is the one before, and a factor that cannot be evaluated after
      two varying ones keeps it too (the product refused there before that factor was read). *)
   let rec factors acc = function Bin('*',a,b) -> factors (factors acc b) a | f -> f :: acc in
   let nonlinear (a:affine) (b:affine) =
     if Sys.getenv_opt "V44_TRACE"=Some "1" then (let show x=String.concat "+" (List.map (fun (v,k)->Z.to_string k^"*"^v) x.terms)^"+"^Z.to_string x.c in
       Printf.eprintf "NONLINEAR line %d: (%s) * (%s)\n%!" line (show a) (show b));
     fail_on_params line "nonlinear loop-dependent resource expression" [a;b] in
   let rec go c varying = function
     | [] ->
       if Z.equal c Z.zero then scalar 0 else
       (match varying with
        | [] -> scalar_z c
        | [a] -> scale line c a
        | a :: b :: _ -> nonlinear b a)
     | f :: rest ->
       let a=match varying with
         | _ :: _ :: _ ->
           (try eval line env bounds f with Time_limit _ as t -> raise t
              | _ -> (match varying with a :: b :: _ -> nonlinear b a | _ -> assert false))
         | _ -> eval line env bounds f in
       if a.terms=[] then go (limited_z line (Z.mul c a.c)) varying rest else go c (a :: varying) rest in
   (* A factor's range split asked of a residue class: the product may be exact on the class
      (2*(m/2) is m - rho on class rho), as eval_bin finds for a product it evaluates. *)
   (try go Z.one [] (factors [] e)
    with Split_loop (v,_) as request when Hashtbl.mem residue_info v ->
      (match class_quotients line env bounds e with
       | Some a -> probe_bump "class quotient: exact on a residue class"; a
       | None -> raise request))
 | Bin(op,x,y)->eval_bin line env bounds op x y
and eval_bin line env bounds op x y =
  if op<>'+' && op<>'-' && op<>'*' then eval_affine_bin line env bounds op x y else
  try eval_affine_bin line env bounds op x y
  with Split_loop (v,_) as request when Hashtbl.mem residue_info v ->
    (match class_quotients line env bounds (Bin(op,x,y)) with
     | Some a -> probe_bump "class quotient: exact on a residue class"; a
     | None -> raise request)
(* Quotients on a residue class (step U). Where v = mv*t + rho on every trip of a class and b
   divides k*mv, (c + k*v)/b = floor((c + k*rho)/b) + k*(v - rho)/b exactly: affine in v with
   the rational coefficient k/b, which no affine value holds, so a quotient alone still asks for
   a range split. A sum, truncated difference or constant multiple of such quotients whose
   coefficients come out whole (338*((x)/2): a wire's block address; (x)/2 - (y)/2: two wires'
   blocks compared) is the same value as an affine form in v, on every trip of the class. Values
   are kept as n/d with n affine and d > 0 dividing n at every point of the region; the result
   is given only when d divides every coefficient of n. Anything else gives None, and the
   caller raises the request it had. *)
and class_quotients line env bounds e =
  let plain e = try Some (eval line env bounds e, Z.one)
    with Error _ | Split_loop _ | Residue_split _ | Not_found | Param_refusal _ -> None in
  let rec rat e = match e with
    | Bin('/',x,y) ->
      (match plain e with Some r -> Some r | None ->
       match plain x, plain y with
       | Some (a,_), Some (b,_) when b.terms=[] && Z.sign b.c>0 ->
         (match a.terms, (match a.terms with [v,_] -> Hashtbl.find_opt residue_info v | _ -> None) with
          | [v,k], Some (mv,rho,_) when List.mem_assoc v bounds && Z.equal (Z.erem (Z.mul k mv) b.c) Z.zero
                                        && Z.sign (fst (interval line bounds a))>=0 ->
            let g=Z.gcd k b.c in
            let d=Z.divexact b.c g and kn=Z.divexact k g in
            let q0=Z.fdiv (Z.add a.c (Z.mul k rho)) b.c in
            Some ({c=Z.sub (Z.mul d q0) (Z.mul kn rho);terms=[v,kn]}, d)
          | _ -> None)
       | _ -> None)
    | Bin(('+'|'-'|'*') as op,x,y) ->
      (match rat x, rat y with
       | Some (a,da), Some (b,db) ->
         if op='*' then
           (if a.terms=[] then Some (scale line a.c b, Z.mul da db)
            else if b.terms=[] then Some (scale line b.c a, Z.mul da db) else None)
         else
           let d=Z.lcm da db in
           let n=combine line (if op='+' then 1 else -1) (scale line (Z.divexact d da) a) (scale line (Z.divexact d db) b) in
           if op='+' then Some (n,d) else
           (* truncated: n/d has the sign of n *)
           let lo,hi=interval line bounds n in
           let lo,hi=match (if Z.sign lo<0 && Z.sign hi>0 then !relational_range line bounds n else None) with
             | Some (l,h)->Z.max lo l,Z.min hi h | None->lo,hi in
           if Z.sign lo>=0 then Some (n,d) else if Z.sign hi<=0 then Some (scalar 0, Z.one) else None
       | _ -> None)
    | _ -> plain e in
  match (try rat e with Error _ | Split_loop _ | Residue_split _ | Not_found | Param_refusal _ -> None) with
  | Some (n,d) when Z.equal (Z.erem n.c d) Z.zero && List.for_all (fun (_,k) -> Z.equal (Z.erem k d) Z.zero) n.terms ->
    Some (if Z.equal d Z.one then n else {c=Z.divexact n.c d;terms=List.map (fun (v,k) -> v,Z.divexact k d) n.terms})
  | _ -> None
and eval_affine_bin line env bounds op x y =
   let a=eval line env bounds x and b=eval line env bounds y in
   match op with
   | '+'->combine line 1 a b
   | '-'->let d=combine line (-1) a b in let lo,hi=interval line bounds d in
     (* A triangular region can fix the sign the box cannot: consult relational bounds first. *)
     let lo,hi=match (if Z.sign lo<0 && Z.sign hi>0 then !relational_range line bounds d else None) with
       | Some (l,h)->Z.max lo l,Z.min hi h | None->lo,hi in
     if Z.sign lo>=0 then d else if Z.sign hi<=0 then scalar 0 else (
       (* A parameter decides the sign: no loop partition can. *)
       if has_param d then fail_on_params line "truncated subtraction depends on a parameter" [d];
       match d.terms with
       | [v,k] when Z.sign k>0 && Z.sign d.c<0 -> raise(split_request "monus" v (zint line "loop partition" (Z.cdiv (Z.neg d.c) k)))
       | [v,k] when Z.sign k<0 && Z.sign d.c>=0 -> raise(split_request "monus" v (zint line "loop partition" (Z.succ (Z.div d.c (Z.neg k)))))
       | terms ->
         (* Several loop indices: split the one with the smallest remaining
            range first (down to single trips if needed); the survivor then
            takes the ordinary single-index sign partition. *)
         let candidates=List.filter_map(fun (v,_)->match List.assoc_opt v bounds with
           | Some (l,h) when l<h -> Some (h-l,v,l,h) | _ -> None) terms in
         (match List.sort compare candidates with
          | (_,v,l,h)::_ -> raise(split_request "monus-indices" v (l+(h-l)/2+1))
          | [] -> fail_on_params line "truncated subtraction requires a multi-index partition" [d]))
   | '*' when a.terms=[]->scale line a.c b
   | '*' when b.terms=[]->scale line b.c a
   | '*'->
     if Sys.getenv_opt "V44_TRACE"=Some "1" then (let show x=String.concat "+" (List.map (fun (v,k)->Z.to_string k^"*"^v) x.terms)^"+"^Z.to_string x.c in
       Printf.eprintf "NONLINEAR line %d: (%s) * (%s)
%!" line (show a) (show b));
     fail_on_params line "nonlinear loop-dependent resource expression" [a;b]
   | ('/'|'%') when b.terms=[] && Z.sign b.c>0 &&
       (match a.terms with [v,k] -> Z.sign k<>0 && List.mem_assoc v bounds | _ -> false) ->
     (* Floor division/remainder of an index affine in one loop index by a
        positive constant is piecewise affine: constant quotient between
        multiples of the divisor. Evaluate exactly, or split the loop exactly
        where the quotient first changes. *)
     let v,k=List.hd a.terms in
     if Z.equal (Z.erem k b.c) Z.zero then
       (* The divisor divides the index coefficient: the remainder is the
          constant c mod b and the quotient is affine, exactly, on every trip. *)
       (if op='%' then scalar_z (Z.erem a.c b.c)
        else {c=Z.fdiv a.c b.c;terms=[v,Z.divexact k b.c]})
     else
     let residue=Hashtbl.find_opt residue_info v in
     (match residue with
     | Some (mv,rho,_) when op='%' && Z.equal (Z.erem (Z.mul k mv) b.c) Z.zero ->
       (* v = mv*t + rho and b divides k*mv: the remainder is (k*rho + c) mod b on every trip. *)
       scalar_z (Z.erem (Z.add (Z.mul k rho) a.c) b.c)
     | _ ->
     let first,_=List.assoc v bounds in
     let lo,hi=interval line bounds a in
     if Z.sign lo<0 then fail line "NONUNIFORM_LOOP" "negative dividend in a loop-dependent quotient";
     let ql=Z.fdiv lo b.c and qh=Z.fdiv hi b.c in
     if Z.equal ql qh then
       (if op='/' then scalar_z ql else combine line (-1) a (scalar_z (Z.mul ql b.c)))
     else (
       (* Many blocks and a short period: the owning loop partitions by residue class. *)
       let owner=residue_owner v in
       let period=Z.div b.c (Z.gcd k b.c) in
       let period=match residue with Some (mv,_,_) -> Z.lcm mv period | None -> period in
       if op='%' && Hashtbl.mem residue_capable owner && not (Hashtbl.mem no_residue owner)
          && Z.leq period (Z.of_int 64) && Z.gt (Z.sub qh ql) (Z.of_int 4) then
         raise (Residue_split (owner, Z.to_int period));
       let at_first=Z.add a.c (Z.mul k (Z.of_int first)) in
       let q_first=Z.fdiv at_first b.c in
       let pivot=if Z.sign k>0 then Z.cdiv (Z.sub (Z.mul (Z.succ q_first) b.c) a.c) k
         else Z.cdiv (Z.succ (Z.sub a.c (Z.mul q_first b.c))) (Z.neg k) in
       raise (split_request (Printf.sprintf "quotient line %d (%s*v + %s) %c %s" line (Z.to_string k) (Z.to_string a.c) op (Z.to_string b.c)) v (zint line "loop partition" pivot))))
   | ('/'|'%') when b.terms=[] && Z.sign b.c>0 && a.terms<>[] &&
       (let lo,hi=interval line bounds a in Z.sign lo>=0 && Z.equal (Z.fdiv lo b.c) (Z.fdiv hi b.c)) ->
     (* A natural dividend (any number of loop indices) whose whole range over
        the region lies in one block of the divisor has a constant quotient and
        an affine remainder, exactly, at every point of the region. *)
     let lo,_=interval line bounds a in
     let q=Z.fdiv lo b.c in
     if op='/' then scalar_z q else combine line (-1) a (scalar_z (Z.mul q b.c))
   | _->
     (* A classical value such as cst*2^i % 2^n is exact per trip but not affine
        in i. Name the loop symbols so only the owning loop partitions exactly. *)
     if a.terms<>[] || b.terms<>[] then
       fail line "NONUNIFORM_LOOP" (nonaffine_prefix^String.concat "," (List.sort_uniq compare (List.map fst (a.terms@b.terms))));
     scalar_z(zbin line op (constant_z line "arithmetic operand" a) (constant_z line "arithmetic operand" b))
let value line env bounds text = eval line env bounds (expression line text)
let natural line env bounds what text = constant line what (value line env bounds text)

(* ── Symbolic evaluation (engine stage 1) ──────────────────────────────────
   Spans, steps and timestamps are evaluated to Symsum polynomials: a table read at a
   loop-dependent index and a sum stay terms, never split into trips. A truncated
   subtraction is exact only where its sign is fixed over the region; otherwise it refuses. *)
let poly_of_affine (a:affine) =
  List.fold_left (fun p (v,k) -> Symsum.add p (Symsum.scale (Q.of_bigint k) (Symsum.sym v)))
    (Symsum.of_z a.c) a.terms
let affine_of_poly (p:Symsum.poly) : affine option =
  try Some (List.fold_left (fun (acc:affine) (m,q) ->
      if not (Z.equal (Q.den q) Z.one) then raise Exit;
      match m with
      | [] -> {acc with c=Z.add acc.c (Q.num q)}
      | [ (Symsum.Sym v, 1) ] -> combine 0 1 acc {c=Z.zero;terms=[v,Q.num q]}
      | _ -> raise Exit) {c=Z.zero;terms=[]} p)
  with Exit -> None
let symbol_bounds line bounds v = match List.assoc_opt v bounds with
  | Some (l,h) -> Z.of_int l, Z.of_int h
  | None -> (match Hashtbl.find_opt abstract_bounds v with
    | Some x -> x
    | None -> fail line "INTERNAL" ("missing binder "^v))
(* Relational bounds of a step-loop symbol: lo <= v <= hi - 1 with lo, hi expressions in the
   enclosing symbols (a triangular iteration space is not a box). *)
let relational : (string, Symsum.poly * Symsum.poly) Hashtbl.t = Hashtbl.create 64
(* Bounds of [p] over the region, innermost symbol first: an expression affine in a symbol with
   relational bounds takes its extremes at the substituted endpoints (exact for affine terms);
   table indices and floors inside are bounded the same way. *)
let triangular_symbol v = match Hashtbl.find_opt relational v with
  | Some (lo,hi) -> not (Symsum.is_const lo && Symsum.is_const hi)
  | None -> false
let rec rinterval line bounds p =
  (* Step IQ1: numeric recorded bounds are the loop's range; the box (a region of it) decides. *)
  let inner=List.find_opt (fun (v,_) -> triangular_symbol v && Symsum.mentions v p) bounds in
  match inner with
  | Some (s,_) ->
    (match Symsum.affine_in s p with
     | Some (a, _) when not (Q.equal a Q.zero) ->
       let lo_p,hi_p=Hashtbl.find relational s in
       let at x=Symsum.subst s x p in
       let endpoints () =
         let l1,h1=rinterval line bounds (at lo_p)
         and l2,h2=rinterval line bounds (at (Symsum.sub hi_p (Symsum.of_int 1))) in
         (* Monotone in s: the minimum at one end of every nonempty range, the maximum at the other. *)
         if Q.sign a>0 then (l1, h2) else (l2, h1) in
       (* The endpoints are points of the region only where the range is nonempty. *)
       let nonempty=try Q.geq (fst (rinterval line bounds (Symsum.sub hi_p lo_p))) Q.one
         with Error _ | Symsum.Unsupported _ -> false in
       if nonempty then endpoints () else
       (match enumerate_interval ~limit:10_000 line bounds p with Some iv -> iv | None -> endpoints ())
     | _ -> box line bounds p)
  | None -> box line bounds p
and box line bounds p =
  try Symsum.interval ~idx:(rinterval line bounds) (symbol_bounds line bounds) p
  with Symsum.Unsupported m ->
    (* Bounds that would read a table outside its entries come from points no trip reaches
       (an empty range's endpoint). Evaluate the formula at the region's actual points instead,
       respecting relational bounds, when there are at most a million of them. *)
    match enumerate_interval line bounds p with
    | Some iv -> iv
    | None -> fail line "NONUNIFORM_LOOP" ("symbolic bound: "^m)
and enumerate_interval ?(limit=1_000_000) line bounds p =
  let rec syms acc (q:Symsum.poly) = List.fold_left (fun acc (mm,_) -> List.fold_left (fun acc (a,_) -> match a with
      | Symsum.Sym v -> if List.mem v acc then acc else v :: acc
      | Symsum.Tab (_, i) -> syms acc i
      | Symsum.Floor (x, _) -> syms acc x) acc mm) acc q in
  let mentioned=syms [] p in
  (* close under the symbols that relational bounds depend on *)
  let rec close vs = let more=List.concat_map (fun v -> match Hashtbl.find_opt relational v with
      | Some (lo,hi) -> syms (syms [] lo) hi | None -> []) vs in
    let vs'=List.sort_uniq compare (vs @ more) in if List.length vs'=List.length vs then vs else close vs' in
  let vs=close (List.sort_uniq compare mentioned) in
  (* outermost first: the order of [bounds] is innermost first *)
  (* Lifted arguments are fixed before any loop of the callee: they come first. *)
  let order=List.filter (fun v -> not (List.mem_assoc v bounds)) vs
    @ List.rev (List.filter_map (fun (v,_) -> if List.mem v vs then Some v else None) bounds) in
  let size=List.fold_left (fun n v -> let l,h=symbol_bounds line bounds v in Z.mul n (Z.succ (Z.max Z.zero (Z.sub h l)))) Z.one order in
  if Z.gt size (Z.of_int limit) then None else
  let lo=ref None and hi=ref None and ok=ref true in
  let rec go env = function
    | [] ->
      time_probe "enumerate_interval";
      (try let x=Symsum.eval (fun v -> List.assoc v env) p in
        lo:=Some (match !lo with None->x | Some y->Q.min x y);
        hi:=Some (match !hi with None->x | Some y->Q.max x y)
      with Symsum.Unsupported _ | Not_found -> ok:=false)
    | v :: rest ->
      let l,h=symbol_bounds line bounds v in
      let l,h=match Hashtbl.find_opt relational v with
        | Some (rl,rh) -> (try let at q=Q.num (Symsum.eval (fun x -> List.assoc x env) q) in Z.max l (at rl), Z.min h (Z.pred (at rh))
                           with Symsum.Unsupported _ | Not_found -> l,h)
        | None -> l,h in
      let x=ref l in while !ok && Z.leq !x h do go ((v,!x)::env) rest; x:=Z.succ !x done in
  go [] order;
  if not !ok then None else match !lo,!hi with
    | Some l,Some h -> Some (l,h)
    | _ -> Some (Q.zero,Q.zero)   (* no point of the region: the quantity never occurs *)
let sinterval = rinterval
let q_floor q = Z.fdiv (Q.num q) (Q.den q)
(* Every feasible integer point of the region spanned by the symbols of [polys] (closed under the
   symbols their relational bounds mention), outermost symbol first; [f env] must hold at each.
   None when the region has more than a million points (the caller then refuses). *)
let for_all_points line bounds polys f =
  let rec syms acc (q:Symsum.poly) = List.fold_left (fun acc (mm,_) -> List.fold_left (fun acc (a,_) -> match a with
      | Symsum.Sym v -> if List.mem v acc then acc else v :: acc
      | Symsum.Tab (_, i) -> syms acc i
      | Symsum.Floor (x, _) -> syms acc x) acc mm) acc q in
  let rec close vs = let more=List.concat_map (fun v -> match Hashtbl.find_opt relational v with
      | Some (lo,hi) -> syms (syms [] lo) hi | None -> []) vs in
    let vs'=List.sort_uniq compare (vs @ more) in if List.length vs'=List.length vs then vs else close vs' in
  let vs=close (List.sort_uniq compare (List.fold_left syms [] polys)) in
  (* Lifted arguments are fixed before any loop of the callee: they come first. *)
  let order=List.filter (fun v -> not (List.mem_assoc v bounds)) vs
    @ List.rev (List.filter_map (fun (v,_) -> if List.mem v vs then Some v else None) bounds) in
  let size=List.fold_left (fun n v -> let l,h=symbol_bounds line bounds v in Z.mul n (Z.succ (Z.max Z.zero (Z.sub h l)))) Z.one order in
  if Z.gt size (Z.of_int 1_000_000) then None else
  let ok=ref true in
  let rec go env = function
    | [] -> time_probe "for_all_points"; if not (f env) then ok:=false
    | v :: rest ->
      let l,h=symbol_bounds line bounds v in
      let l,h=match Hashtbl.find_opt relational v with
        | Some (rl,rh) -> (try let at q=Q.num (Symsum.eval (fun x -> List.assoc x env) q) in Z.max l (at rl), Z.min h (Z.pred (at rh))
                           with Symsum.Unsupported _ | Not_found -> l,h)
        | None -> l,h in
      let x=ref l in while !ok && Z.leq !x h do go ((v,!x)::env) rest; x:=Z.succ !x done in
  go [] order; Some !ok
(* The loop symbols a polynomial mentions, through table indices and floors. *)
let rec poly_symbols acc (q:Symsum.poly) = List.fold_left (fun acc (m,_) -> List.fold_left (fun acc (a,_) -> match a with
    | Symsum.Sym v -> if List.mem v acc then acc else v :: acc
    | Symsum.Tab (_, i) -> poly_symbols acc i
    | Symsum.Floor (x, _) -> poly_symbols acc x) acc m) acc q
(* Does the step cover the selected arm's span at every integer point of the region?  Labels a
   selector never takes are ignored; a point whose selector matches no arm runs nothing. *)
let case_fit line bounds sel spans step =
  let check env =
    try
      let at p = Symsum.eval (fun v -> List.assoc v env) p in
      let label = at sel in
      match List.find_opt (fun (l,_) -> Q.equal (Q.of_bigint l) label) spans with
      | None -> true
      | Some (_, span) -> Q.geq (at step) (at span)
    with Symsum.Unsupported _ | Not_found -> false in
  let r=for_all_points line bounds (sel :: step :: List.map snd spans) (fun env -> let ok=check env in
    if not ok && Sys.getenv_opt "V44_TRACE"=Some "1" then Printf.eprintf "case_fit fails at %s
%!"
      (String.concat ", " (List.map (fun (v,x) -> v^"="^Z.to_string x) env)); ok) in
  if Sys.getenv_opt "V44_TRACE"=Some "1" then Printf.eprintf "case_fit result %s; symbols %s
%!"
    (match r with None->"too large" | Some b->string_of_bool b)
    (String.concat ", " (List.map (fun (v,(l,h)) -> Printf.sprintf "%s[%d,%d]" v l h) (List.filter (fun (v,_) -> Symsum.mentions v sel || Symsum.mentions v step) bounds)));
  r = Some true
(* Is [p] >= 0 at every integer point of its symbols' region? Evaluates the formula (never the
   program) at each point, and only when the region has at most a million points. *)
let domain_nonnegative line bounds p =
  for_all_points line bounds [p] (fun env ->
    try Q.sign (Symsum.eval (fun v -> List.assoc v env) p) >= 0 with Symsum.Unsupported _ | Not_found -> false) = Some true
let q_ceil q = Z.cdiv (Q.num q) (Q.den q)
(* Proto F5: the largest value of a polynomial over every point of the region's index domain
   (the same finite enumeration as [domain_nonnegative], at most 10^6 points); None when the
   domain is too large or a point has no value. *)
let domain_max line bounds p =
  let best=ref None in
  match for_all_points line bounds [p] (fun env ->
    try let v=Symsum.eval (fun x -> List.assoc x env) p in
      best:=Some (match !best with Some b -> Q.max b v | None -> v); true
    with Symsum.Unsupported _ | Not_found -> false) with
  | Some true -> !best
  | _ -> None
(* Step Y3: the range of the non-constant part, per (terms, bounds); the constant shifts it. *)
let relational_memo : ((string * Z.t) list * (string * (int * int)) list, (Z.t * Z.t) option) Hashtbl.t =
  Hashtbl.create 4096
let relational_terms line bounds terms =
  let key=(terms,bounds) in
  match Hashtbl.find_opt relational_memo key with
  | Some r -> r
  | None ->
    let r=(try let l,h=rinterval line bounds (poly_of_affine {c=Z.zero;terms}) in Some (q_ceil l, q_floor h)
           with Error _ -> None) in
    if Hashtbl.length relational_memo > 200_000 then (Hashtbl.reset relational_memo; incr relational_generation);
    Hashtbl.replace relational_memo key r; r
let () = relational_terms_range := relational_terms
let () = relational_range := (fun line bounds (a:affine) ->
  if List.exists (fun (v,_) -> Hashtbl.mem relational v) a.terms then
    Option.map (fun (l,h) -> Z.add l a.c, Z.add h a.c) (relational_terms line bounds a.terms)
  else None)
let sum_serial = ref 0
(* max(0, d) for d affine in one loop symbol with numeric coefficients, as d times an exact floor
   indicator over the symbol's range; None for any other difference. *)
let monus_piecewise line bounds (d:Symsum.poly) =
  match poly_symbols [] d with
  | [s] ->
    (match Symsum.affine_in s d with
     | Some (c, r) when Symsum.is_const r && not (Q.equal c Q.zero) ->
       let lo,hi=symbol_bounds line bounds s in
       let at_least v0 =
         let width=Z.max Z.one (Z.max (Z.sub v0 lo) (Z.succ (Z.sub hi v0))) in
         Symsum.floor_ (Symsum.add (Symsum.sym s) (Symsum.of_z (Z.sub width v0))) width in
       let root=Q.div (Q.neg (Symsum.const_value r)) c in
       let indicator=if Q.sign c > 0 then at_least (q_ceil root)
         else Symsum.sub (Symsum.of_int 1) (at_least (Z.succ (q_floor root))) in
       Some (Symsum.mul d indicator)
     | _ ->
       (* Any other difference in one symbol (floors, table reads): its sign at every point of
          the symbol's range, the indicator a sum of exact steps at the sign changes. *)
       let lo,hi=symbol_bounds line bounds s in
       if Z.gt (Z.sub hi lo) (Z.of_int 1_000_000) then None else
       (try
         let nonneg v=Q.sign (Symsum.eval (fun x -> if x=s then v else raise Not_found) d) >= 0 in
         let at_least v0 =
           let width=Z.max Z.one (Z.max (Z.sub v0 lo) (Z.succ (Z.sub hi v0))) in
           Symsum.floor_ (Symsum.add (Symsum.sym s) (Symsum.of_z (Z.sub width v0))) width in
         let first=nonneg lo in
         let indicator=ref (if first then Symsum.of_int 1 else Symsum.zero) and prev=ref first and v=ref (Z.succ lo) in
         while Z.leq !v hi do
           time_probe "monus sign scan";
           let now=nonneg !v in
           if now<>(!prev) then indicator:=(if now then Symsum.add else Symsum.sub) !indicator (at_least !v);
           prev:=now; v:=Z.succ !v
         done;
         Some (Symsum.mul d !indicator)
       with Symsum.Unsupported _ | Not_found -> None))
  | _ -> None
(* Proto F2 (patch A1 of design/nonuniform.md, checked in nonuniform.check.md; user decision
   2026-10-04: VM changes only as general, sound refinements). A sign-changing difference affine in
   loop indices with integer coefficients and no parameter: the same partition the affine evaluator
   requests for it (eval, '-'), restricted to indices a loop region owns ("loop#N", not a residue
   class, a sum binder or an abstracted argument). One index: split exactly where the sign changes.
   Several: halve the index with the smallest remaining range; once the others are single trips the
   survivor takes the exact split. Only a partition request: the owning loop re-walks each region
   with every check, and a request no loop accepts still ends in a refusal. *)
let monus_partition bounds (d:Symsum.poly) =
  match affine_of_poly d with
  | None -> None
  | Some a when has_param a -> None
  | Some a ->
    let owned v = starts "loop#" v && not (Hashtbl.mem residue_info v) in
    let ranged=List.filter_map (fun (v,k) -> match List.assoc_opt v bounds with
      | Some (l,h) when l<h && owned v -> Some (h-l,v,l,h,k) | _ -> None) a.terms in
    match a.terms, ranged with
    | [_], [(_,v,l,h,k)] ->
      let pivot=if Z.sign k>0 then Z.cdiv (Z.neg a.c) k else Z.succ (Z.div a.c (Z.neg k)) in
      if Z.fits_int pivot && l < Z.to_int pivot && Z.to_int pivot <= h then Some (v,Z.to_int pivot) else None
    | _, [] -> None
    | _, _ -> (match List.sort compare (List.map (fun (r,v,l,h,_) -> (r,v,l,h)) ranged) with
        | (_,v,l,h)::_ -> Some (v,l+(h-l)/2+1)
        | [] -> None)
(* Proto F4 (user decision 2026-10-04: VM changes only as general, sound refinements). A sum
   `Σ v < n . body` whose closed form does not exist (for example a table read at a table-valued
   index) is evaluated term by term when its bound n is a numeric integer at the point: exactly
   Σ_{i<n} body[v := i], each term evaluated by seval with v bound to the number i. Nothing is
   widened or sampled; a term that still has no value refuses as before. The result is cached when
   every free variable of the sum is a number (it is then a number fixed by those values and the
   global tables). A global term budget (FORMALRV_VM_SUM_TERMS, default 400 000 000) bounds the work;
   past it the original refusal stands. *)
let sum_terms_budget = match Sys.getenv_opt "FORMALRV_VM_SUM_TERMS" with
  | Some n -> (try int_of_string n with Failure _ -> 400_000_000) | None -> 400_000_000
let sum_terms = ref 0 and sum_fallbacks = ref 0
let sum_memo : (expr * (string * Z.t) list, Symsum.poly) Hashtbl.t = Hashtbl.create 256
let rec expr_free bound acc = function
  | N _ | Large _ -> acc
  | V v -> if List.mem v bound || List.mem v acc then acc else v :: acc
  | Bin (_, a, b) -> expr_free bound (expr_free bound acc a) b
  | Table (_, i) | TableMax (_, i) -> expr_free bound acc i
  | Sum (v, n, b) -> expr_free (v :: bound) (expr_free bound acc n) b
let sum_memo_key env e =
  let vals = List.map (fun v -> match lookup_var env v with
    | Some a when a.terms = [] -> Some (v, a.c) | _ -> None) (List.sort compare (expr_free [] [] e)) in
  if List.for_all Option.is_some vals then Some (e, List.map Option.get vals) else None
(* Integer bounds of a sum's bound over the region, for Symsum's prefix sum tables (Proto F7). *)
let sum_range line bounds (p:Symsum.poly) =
  try let l,h=sinterval line bounds p in Some (q_floor l, q_ceil h)
  with Error _ | Split_loop _ | Residue_split _ | Symsum.Unsupported _ | Not_found | Failure _ | Invalid_argument _ -> None
let rec seval line env bounds e =
  let guard f = try f () with Symsum.Unsupported m -> fail line "NONUNIFORM_LOOP" ("symbolic: "^m) in
  match pinned e with Some z -> Symsum.of_z z | None ->
  match e with
  | N n -> Symsum.of_int n
  | Large n -> Symsum.of_z n
  | V v -> (match lookup_var env v with Some a -> strict_read line a; poly_of_affine a
    | None -> fail line "UNBOUND_PARAMETER" ("no value for "^v))
  | Table (name, index) ->
      ignore (table_values line name false);
      let i = seval line env bounds index in guard (fun () -> Symsum.tab name i)
  | TableMax _ -> poly_of_affine (eval line env bounds e)
  | Sum (v, n, body) as whole ->
      (* a value computed while pins are active depends on the pinned values, which the key
         does not record: no memo read or write under pins *)
      let key = if !pins <> [] then None else sum_memo_key env whole in
      (match Option.bind key (Hashtbl.find_opt sum_memo) with Some p -> p | None ->
      let bound = seval line env bounds n in
      let closed () =
        let _, hi = sinterval line bounds bound in
        incr sum_serial;
        let symbol = "sum#" ^ string_of_int !sum_serial in
        let last = zint line "sum bound" (Z.pred (q_floor hi)) in
        Hashtbl.replace relational symbol (Symsum.zero, bound);
        (* F6 (memory): the binder's relational range is needed only while its body is evaluated;
           the closed form no longer mentions the fresh symbol, which is never used again. *)
        Fun.protect ~finally:(fun () -> Hashtbl.remove relational symbol) (fun () ->
        if last < 0 then Symsum.zero else
        let body = with_binding v {c=Z.zero;terms=[symbol,Z.one]}
            (fun () -> seval line env ((symbol,(0,last))::bounds) body) in
        guard (fun () -> Symsum.sum ~range:(sum_range line bounds) symbol Symsum.zero bound body)) in
      let numeric = Symsum.is_const bound && Z.equal (Q.den (Symsum.const_value bound)) Z.one in
      let count = if numeric then Q.num (Symsum.const_value bound) else Z.zero in
      let budget l reason =
        if Z.gt (Z.add (Z.of_int !sum_terms) count) (Z.of_int sum_terms_budget) then
          (try fail l "NONUNIFORM_LOOP" (reason ^ " (its term-by-term value exceeds the sum term budget)")
           with Error _ as e -> local_limit_raise "SUM_TERMS_LIMIT" l e) in
      (* every term a number, by the affine evaluator (exact on numbers: the same monus, floor
         division, powers and table entries as here); None when a term is not a number *)
      let direct () =
        try
          let total = ref Z.zero in
          for i = 0 to Z.to_int count - 1 do
            incr sum_terms; time_probe "sum terms";
            let a = with_binding v (scalar i) (fun () -> eval line env bounds body) in
            if a.terms <> [] then raise Exit;
            total := Z.add !total a.c
          done;
          Some (Symsum.of_z !total)
        with Error _ | Split_loop _ | Residue_split _ | Symsum.Unsupported _ | Exit | Not_found
           | Failure _ | Invalid_argument _ -> None in
      let p, fallback =
        if key <> None && numeric && Z.sign count > 0 && Z.leq count (Z.of_int 64)
           && Z.leq (Z.add (Z.of_int !sum_terms) count) (Z.of_int sum_terms_budget)
        then (match direct () with Some p -> p, false | None -> closed (), false)
        else try closed (), false with
        | Error ("NONUNIFORM_LOOP", _, _) as refusal when not numeric ->
          (* No closed form and no number of terms: the loop index of the bound with the smallest
             range is cut, down to single trips if needed (an exact partition), until the bound
             is a number and the terms are taken one by one. *)
          (match List.sort compare (List.filter_map (fun x -> match List.assoc_opt x bounds with
             | Some (l,h) when l<h && not (starts "sum#" x) -> Some (h-l,x,l,h) | _ -> None)
             (List.sort_uniq compare (poly_symbols [] bound))) with
           | (_,x,l,h)::_ -> raise (Split_loop (x,l+(h-l)/2+1))
           | [] -> raise refusal)
        | Error ("NONUNIFORM_LOOP", reason, l) when numeric ->
          (* F4: the exact term-by-term value at this point *)
          if Z.sign count <= 0 then Symsum.zero, true else (
          budget l reason;
          incr sum_fallbacks;
          match (if key <> None then direct () else None) with
          | Some p -> p, true
          | None ->
            budget l reason;
            let total = ref Symsum.zero in
            for i = 0 to Z.to_int count - 1 do
              incr sum_terms; time_probe "sum terms";
              total := Symsum.add !total (with_binding v (scalar i) (fun () -> seval line env bounds body))
            done;
            !total, true) in
      (match key with Some k when fallback && Symsum.is_const p -> Hashtbl.replace sum_memo k p | _ -> ());
      p)
  | Bin (op, x, y) ->
      let a = seval line env bounds x and b = seval line env bounds y in
      guard (fun () -> match op with
        | '+' -> Symsum.add a b
        | '-' ->
            let d = Symsum.sub a b in
            let lo, hi = sinterval line bounds d in
            if Q.sign lo >= 0 then d else if Q.sign hi <= 0 then Symsum.zero
            else (match monus_piecewise line bounds d with
              | Some p -> p
              | None when monus_partition bounds d<>None ->
                (* F2: the affine evaluator's exact partition (eval, '-'): the owning loop re-walks
                   each region separately; nothing is merged, widened or sampled. *)
                let v,pivot=Option.get (monus_partition bounds d) in raise (split_request "symbolic-monus" v pivot)
              | None -> fail line "NONUNIFORM_LOOP" ("symbolic truncated subtraction changes sign over the region: "
                  ^ (let s=Symsum.to_string d in if String.length s > 300 then String.sub s 0 300 ^ "..." else s)))
        | '*' -> Symsum.mul a b
        | ('/'|'%') when Symsum.is_const b && Q.sign (Symsum.const_value b) > 0
                         && Z.equal (Q.den (Symsum.const_value b)) Z.one ->
            let q = Q.num (Symsum.const_value b) in
            let f = Symsum.floor_ a q in
            (* X13: a quotient that one value holds over the whole region is that value (the
               affine evaluator's rule for a constant quotient): (3m + i) % 2026 is 3m + i
               before the remainder wraps, and a sum over i of it then has a closed form *)
            let f = if Symsum.is_const f || not !floor_constant then f else
              (match sinterval line bounds a with
               | lo, hi when Z.equal (Z.fdiv (q_floor lo) q) (Z.fdiv (q_floor hi) q) ->
                 Symsum.of_z (Z.fdiv (q_floor lo) q)
               | _ -> f
               | exception (Error _ | Split_loop _ | Residue_split _ | Symsum.Unsupported _ | Not_found) -> f) in
            if op='/' then f else Symsum.sub a (Symsum.scale (Q.of_bigint q) f)
        | '^' when Symsum.is_const b && Z.equal (Q.den (Symsum.const_value b)) Z.one ->
            Symsum.pow a (zint line "exponent" (Q.num (Symsum.const_value b)))
        | _ when Symsum.is_const a && Symsum.is_const b ->
            let int x = Q.num (Symsum.const_value x) in
            Symsum.of_z (zbin line op (int a) (int b))
        | _ ->
          (* No closed form over the region: a power whose exponent, or a quotient or remainder
             whose divisor, varies (`(t + 1) % 2^(k + 1)` under a loop over k). The operand is a
             nonaffine operand on the symbols it varies with: the loop that owns one cuts its
             range until the operand is fixed (exact trips at worst), and the parametric walk
             that owns a parameter keeps it concrete, as for every nonaffine operand. With no
             symbol to name (a fixed operand outside the rules above) the refusal stands. *)
          let symbols = List.sort_uniq compare (List.concat_map (fun v -> match lookup_var env v with
              | Some (a:affine) -> List.map fst a.terms | None -> []) (expr_free [] [] y)) in
          if symbols=[] then fail line "NONUNIFORM_LOOP" ("symbolic operator "^String.make 1 op^" has no closed form here")
          else refuse_on_params line symbols)
let () = symbolic_sum := (fun line env bounds e -> let p = seval line env bounds e in
  if Symsum.is_const p then Some (Q.num (Symsum.const_value p)) else None)
(* A symbolic quantity whose value is fixed over the region, as an exact natural. *)
let sconstant line what p =
  if Symsum.is_const p then (
    let q = Symsum.const_value p in
    if not (Z.equal (Q.den q) Z.one) || Z.sign (Q.num q) < 0 then fail line "ARITHMETIC_OVERFLOW" (what^" is not a natural");
    Some (Q.num q))
  else None
(* Independent interval arithmetic is used only to recognize optional 0/1
   repetitions. Taking a closed body once is an upper bound for either branch.
   It is not used to invent concrete addresses or release quantities. *)
let rec range_eval_z line env bounds e = match pinned e with Some z -> z,z | None -> match e with
 | N n->Z.of_int n,Z.of_int n
 | Large n->n,n
 | V v->(match lookup_var env v with
     | Some a->strict_read line a; interval line bounds a
     | None->fail line "UNBOUND_PARAMETER" v)
 | Table(name,index) when Hashtbl.mem bounded_tables name &&
     (match (try Some (eval line env bounds index) with Error _ | Split_loop _ | Not_found -> None) with
      | Some a when has_param a -> defer ("T:"^name,a,Z.one); true
      | _ -> false) ->
   let _,lower,upper=Hashtbl.find bounded_tables name in lower,upper
 | Table(name,index)->
   let lo,hi=range_eval_z line env bounds index in
   let lo=zint line "table interval" lo and hi=zint line "table interval" hi in
   (match Hashtbl.find_opt bounded_tables name with
   | Some(extent,lower,upper)->bounded_table_interval line name extent false lo hi;lower,upper
   | None->let values=table_values line name false in table_interval line name values lo hi;
   let lower=ref values.(lo) and upper=ref values.(lo) in
   for i=lo+1 to hi do lower:=Z.min !lower values.(i);upper:=Z.max !upper values.(i) done;
   !lower,!upper)
 | TableMax(name,bound)->
   let lo,hi=range_eval_z line env bounds bound in
   if Z.equal hi Z.zero then Z.zero,Z.zero else
   let lo=zint line "table maximum bound" lo and hi=zint line "table maximum bound" hi in
   (match Hashtbl.find_opt bounded_tables name with
   | Some(extent,lower,upper)->bounded_table_interval line name extent true lo hi;
     (if lo=0 then Z.zero else lower),upper
   | None->let values=table_values line name true in table_interval line name values lo hi;
     values.(lo),values.(hi))
 | Bin('%',(Bin('^',x,y) as a),b)->
   (* A modular power, a^2^k % N. Every value of this language is a natural number, and x % n is
      below n for a divisor n of at least 1 whatever x is. So where the divisor's lower end is at
      least 1 and the power alone exceeds the evaluation limit, the remainder is in [0, bh - 1].
      The base, the exponent and the divisor are evaluated first, outside the handler: a refusal
      of theirs stands, and so does the limit for a divisor that may be 0 (x % 0 = x). *)
   let bl,bh=range_eval_z line env bounds b in
   ignore (range_eval_z line env bounds x); ignore (range_eval_z line env bounds y);
   let ah=try Some (snd (range_eval_z line env bounds a))
     with Error("ARITHMETIC_LIMIT",_,_) when Z.sign bl>0 -> None in
   Z.zero,(match ah with
     | None->Z.pred bh
     | Some ah->if Z.equal bl Z.zero then ah else Z.min ah (Z.pred bh))
 | Bin(op,a,b)->
   let al,ah=range_eval_z line env bounds a and bl,bh=range_eval_z line env bounds b in
   let apply=zbin line op in
   match op with
   | '+'|'*'->apply al bl,apply ah bh
   | '-'->apply al bh,apply ah bl
   | '/'->(if Z.equal bl Z.zero then Z.zero else apply al bh),
       (if Z.equal bh Z.zero then Z.zero else apply ah (Z.max Z.one bl))
   | '%'->Z.zero,(if Z.equal bl Z.zero then ah else Z.min ah (Z.pred bh))
   | '^'->let corners=[apply al bl;apply al bh;apply ah bl;apply ah bh] in
       List.fold_left Z.min (List.hd corners) corners,List.fold_left Z.max (List.hd corners) corners
   | _->fail line "NONUNIFORM_LOOP" "unsupported interval expression"
let range_eval line env bounds e = let lo,hi=range_eval_z line env bounds e in
  zint line "interval lower endpoint" lo,zint line "interval upper endpoint" hi
let units = ["ns",1;"us",1000;"µs",1000;"ms",1000000;"s",1000000000]
(* A probability per state (a factory contract's error_rate) in parts per 10^6, 10^9 or 10^12, kept in
   parts per 10^15 (ppq). *)
let rate_units = ["ppm",1000000000;"ppb",1000000;"ppt",1000]
let quantity line expected text =
  let i=try String.rindex (trim text) ' ' with Not_found->fail line "UNIT" ("explicit "^expected^" unit required") in
  let a,b=cut (trim text) i in
  let factor=if b=expected then 1 else if expected="ns" then
    (match List.assoc_opt b units with Some n->n | None->fail line "UNIT" ("expected ns, found "^b))
    else if expected="ppq" then
    (match List.assoc_opt b rate_units with Some n->n | None->fail line "UNIT" ("expected ppq, found "^b))
    else fail line "UNIT" ("expected "^expected^", found "^b) in
  Bin('*',expression line a,N factor)
(* `decoder_latency_model: F ns` (owner decision 2026-10-10): the decoder's latency as an expression in
   a decode job's input bits `n`, the record bits it reads (the compiler's Decoder_latency, the same
   rules): naturals, `n`, `+`, `*`, `/` by a positive constant (floor), `^` by an exponent that does not
   read `n`, and `log2[x]` = ceil(log2 x) (0 for x <= 1).  `-` and `%` are refused, so F is
   nondecreasing in n.  A decode then lasts F(n) after its input; without the field, the constant
   decoder_latency_ns. *)
let decoder_model : (string * expr) option ref = ref None
let rec check_decoder_model line = function
  | N _ | Large _ -> ()
  | V "n" -> ()
  | V v -> fail line "DECODER_MODEL" ("decoder_latency_model reads "^v^"; only n is defined")
  | Bin (('+'|'*'),a,b) -> check_decoder_model line a; check_decoder_model line b
  | Bin ('/',a,b) -> check_decoder_model line a;
    (match b with N d when d>0 -> () | Large z when Z.sign z>0 -> ()
     | _ -> fail line "DECODER_MODEL" "a divisor of decoder_latency_model must be a positive constant")
  | Bin ('^',a,b) -> check_decoder_model line a; check_decoder_model line b;
    if expr_mentions "n" b then fail line "DECODER_MODEL" "an exponent of decoder_latency_model must not read n"
  | Table ("log2",a) -> check_decoder_model line a
  | Bin (('-'|'%'),_,_) -> fail line "DECODER_MODEL" "decoder_latency_model refuses - and % (the latency must not decrease as the input grows)"
  | _ -> fail line "DECODER_MODEL" "decoder_latency_model: constants, n, +, *, /, ^ and log2[...] only"
let decoder_model_latency line f n =
  let rec ev = function
    | N c -> Z.of_int c | Large z -> z | V _ -> Z.of_int n
    | Bin ('+',a,b) -> Z.add (ev a) (ev b)
    | Bin ('*',a,b) -> Z.mul (ev a) (ev b)
    | Bin ('/',a,b) -> Z.div (ev a) (ev b)
    | Bin ('^',a,b) -> let k=ev b in
      if Z.gt k (Z.of_int 64) && Z.gt (ev a) Z.one then fail line "DECODER_MODEL" "decoder latency exceeds the integer range";
      Z.pow (ev a) (Z.to_int k)
    | Table (_,a) -> let x=ev a in if Z.leq x Z.one then Z.zero else Z.of_int (Z.numbits (Z.sub x Z.one))
    | _ -> fail line "DECODER_MODEL" "unsupported decoder_latency_model term" in
  let z=ev f in
  if Z.sign z>=0 && Z.fits_int z then Z.to_int z else fail line "DECODER_MODEL" "decoder latency exceeds the integer range"
let qvalue line env bounds expected text = constant line expected (eval line env bounds (quantity line expected text))
let qvalue_z line env bounds expected text =
  let a=eval line env bounds (quantity line expected text) in
  (* A time that is affine in one enclosing loop index (for example a guarded
     branch that starts later only on the first trip) makes trips non-uniform.
     Partition that loop exactly, as for truncated-subtraction sign changes. *)
  (match a.terms with
   | [v,_] -> (match List.assoc_opt v bounds with
       | Some (l,h) when l<h -> raise (split_request "time-affine" v (l+(h-l)/2+1))
       | _ -> ())
   | _ -> ());
  if a.terms<>[] then fail line "NONUNIFORM_LOOP" (Printf.sprintf
    "%s varies with a loop index; no closed-form summary rule is implemented for this shape [c=%s; %s]" expected
    (Z.to_string a.c) (String.concat "; " (List.map (fun (v,k) ->
      let range=match List.assoc_opt v bounds with Some (l,h)->Printf.sprintf "%d..%d" l h | None->"?" in
      Printf.sprintf "%s*%s in %s" (Z.to_string k) v range) a.terms)));
  constant_z line expected a
let service_names=[|"max_parallel_gates";"factories";"decoders";"classical_data_bandwidth";"qubit_routing_bandwidth";"ancilla_bandwidth"|]
let service_fields=[|"gates";"factories";"decoders";"classical_data_bandwidth";"qubit_routing_bandwidth";"ancilla_bandwidth"|]
let machine_units = ["qubits","total";"factories","total";"max_parallel_gates","total";"decoders","total";
 "classical_data_bandwidth","bits/us";"qubit_routing_bandwidth","qubits/us";"ancilla_bandwidth","qubits/us"] @
 List.map(fun k->k,"ns")["gate1q_ns";"gate2q_ns";"measure_ns";"reset_ns";"route_latency_ns";"decoder_latency_ns";"magic_state_latency_ns";"pauli_frame_update_ns"]
let spec_units = ["qubits","total";"runtime","ns";"qubits_min","total";"runtime_min","ns";"pending_syndrome_bits","total";
 "returned_ancilla_qubits","total";"gates","total";"factories","total";"decoders","total";
 "classical_data_bandwidth","bits/us";"qubit_routing_bandwidth","qubits/us";"ancilla_bandwidth","qubits/us";
 "output_qubits","total";"workspace_qubits","total";"latency","ns";"error_rate","ppq";
 "block_qubits","total";"measure_qubits","total";"round","ns";
 "classical_memory","bits";"buffer_bits","bits";"decoder_window_rounds","total";
 "period","ns";"syndrome_bits","total";"blocks","total";"logical_ancilla","total";
 (* The declared service window of a gadget contract (owner decision 2026-10-05):
    `service_window: <lo> .. <hi> ns`, the half-open window [lo, hi) from the gadget's start that
    holds every nonzero service reservation. Kept as the two fields below. A later
    `<service>_window` would override it for one service; no such field exists yet. *)
 "service_window","ns";
 (* maintenance contract: the rounds of one decode batch of an idle block *)
 "decode_batch_rounds","total"]
let window_lo="service_window.lo" and window_hi="service_window.hi"
(* Rule 2's two fields belong to the factory contracts alone; a field no check reads is refused elsewhere. *)
let factory_contract_names=["factory";"factory_ccz";"factory_autoccz";"factory_y"]
(* The premise rule (docs/design/PREMISE_LAYER.md): `spec premise.NAME`, a paper's undemonstrated construction priced at its
   own claim; a `premise name=NAME` operation is charged exactly these fields, and its `source` line is the claim *)
let premise_units=["latency","ns";"workspace_qubits","total";"gates","total";"decoders","total";
  "classical_data_bandwidth","bits/us";"qubit_routing_bandwidth","qubits/us";"ancilla_bandwidth","qubits/us"]
let premise_name name=if String.length name>8 && String.sub name 0 8="premise." then Some (String.sub name 8 (String.length name-8)) else None
let premise_source_of t=
  let n=String.length t in
  if n>=9 && String.sub t 0 8="source \"" && t.[n-1]='"' then
    (let s=String.sub t 8 (n-9) in if String.contains s '"' || String.trim s="" then None else Some s) else None
(* a premise's name: letters, digits and _ *)
let premise_name_ok n=n<>"" && String.for_all (fun c->c='_' || (c>='a' && c<='z') || (c>='A' && c<='Z') || (c>='0' && c<='9')) n
(* JSON text: every string the verdict prints is escaped *)
let json_string s = "\"" ^ String.concat "" (List.init(String.length s)(fun i->match s.[i] with
 | '"'->"\\\"" | '\\'->"\\\\" | '\n'->"\\n" | '\r'->"\\r" | '\t'->"\\t" | c when Char.code c<32->Printf.sprintf "\\u%04x" (Char.code c) | c->String.make 1 c)) ^ "\""
let json_int n=string_of_int n
let obj fields="{"^String.concat "," (List.map(fun(k,v)->json_string k^":"^v)fields)^"}"
(* the end of a run that is no verdict (exit 4) *)
let vm_failure code message =
  print_endline (obj ["status",json_string "VM_FAILURE";"code",json_string code;"message",json_string message]); exit 4
let () = vm_failure_hook := (fun c m -> vm_failure c m)
let local_limits_json () =
  "["^String.concat "," (List.map (fun (c,l,_) -> obj ["code",json_string c;"line",json_int l]) !local_limits)^"]"
let local_limits_raised () = if !local_limits=[] then [] else ["work_limits_raised",local_limits_json ()]
(* the listing's premises: name -> source, in the listing's order *)
let premise_sources : (string*string) list ref = ref []
(* the verdict's `premises_used` and `conditional_on_premises`, set once the program's counts are known *)
let premise_verdict : (string*string) list ref = ref []
let units_of_spec name=if premise_name name<>None then premise_units
  else if List.mem name factory_contract_names
  then spec_units @ ["output_period","ns";"delivery","ns"]
  (* rule 3's field: the idle cadence of spec maintenance, one code's blocks; restated as a model input *)
  else if name="maintenance" || name="inputs.maintenance" then spec_units @ ["idle_period","ns";"round_credit","total";"check_bases","total"]
  else spec_units
let optional_machine_units = ["decoder_bandwidth","bits/us";"classical_memory","bits";"decoder_window_rounds","total"]
let fields line allowed s =
  let prefix,s=split_at line s "{" in let s,suffix=split_at line s "}" in
  if not(List.mem prefix ["machine";"resource"]) || suffix<>"" then fail line "SPEC_SYNTAX" "unexpected text outside quantity block";
  let models=ref 0 in
  if List.mem_assoc "decoder_latency_ns" allowed then decoder_model:=None;
  let result=List.concat(List.map(fun field->let k,v=split_at line field ":" in
    if k="decoder_latency_model" && List.mem_assoc "decoder_latency_ns" allowed then (
      (* the machine's latency model: kept apart from the integer fields *)
      let t=trim v in
      let i=try String.rindex t ' ' with Not_found->fail line "UNIT" "decoder_latency_model needs its unit ns" in
      let a,u=cut t i in
      if trim u<>"ns" then fail line "UNIT" ("decoder_latency_model is in ns, found "^u);
      incr models; if !models>1 then fail line "DUPLICATE_FIELD" "duplicate decoder_latency_model";
      let f=expression line (trim a) in check_decoder_model line f;
      decoder_model:=Some (trim a,f); []) else
    let unit=match List.assoc_opt k allowed with Some u->u | None->fail line "SPEC_FIELD" ("unknown field "^k) in
    if k<>"service_window" then [k,quantity line unit v] else (
      (* both ends carry the one written unit *)
      let lo,hi=match find v ".." with
        | Some i->trim(sub v 0 i),trim(sub v (i+2) (String.length v))
        | None->fail line "SPEC_SYNTAX" "service_window is <lo> .. <hi> ns" in
      let u=match String.rindex_opt hi ' ' with
        | Some i->sub hi (i+1) (String.length hi)
        | None->fail line "UNIT" "explicit ns unit required" in
      if lo="" || find hi ".."<>None then fail line "SPEC_SYNTAX" "service_window is <lo> .. <hi> ns";
      [window_lo,quantity line unit (lo^" "^u);window_hi,quantity line unit hi])) (split s)) in
  let names=List.map fst result in if List.length names<>List.length(List.sort_uniq compare names) then fail line "DUPLICATE_FIELD" "duplicate quantity"; result

(* Protocol findings (report only; owner decision of 2026-10-11, docs/maintenance/VM_RULES_PYTHON_ONLY_2026-10-11.md).
   Rules of the retired Python VM that this VM does not enforce are counted and reported in the
   verdict's `protocol_findings`, in every configuration, with the least offending line. Nothing
   here refuses, and nothing here is read by any check: every other field of the verdict is what it
   was. What each count means is in ftq_vm/SYMBOLIC_OCAML.md ("Protocol findings") and in the
   object's own `scope` text. The parts, where the checks they belong to are:
     comment_lines               [parse]: lines of the listing that hold a `#`
     would_refuse_require_specs  [rs_check]: the first refusal the checks of --require-specs reach
     gate_without_route          [check_frame]: two-qubit gate statements without a live route
     read_unwritten, read_before_decode, syndrome_never_decoded, record_overwrite  [check_records] *)
let pf_comments=ref 0 and pf_comment_line=ref 0
type node={text:string;line:int;children:node list}
(* A `case` arm whose body is only bare `skip` statements: it runs nothing. *)
let is_skip_arm (arm:node) =
  arm.children<>[] && List.for_all (fun (c:node) -> c.text="skip" && c.children=[]) arm.children
type gadget={name:string;formals:string list;span:expr;span_text:string;body:node list;line:int;
 extents:string (* the header's register extents, text; read only for a maintenance round body *)}
type source={machine:(string*int)list; specs:(string*(string*expr)list)list; env:(string*affine)list;
 gadgets:(string*gadget)list; body:node list; widths:(string*expr)list; data:expr; path:string;
 mraw:(string*expr)list (* the machine block as written: fields with their units *);
 mmode:string option (* the declared maintenance mode: `maintenance background|explicit|none` *);
 mround:(string*int) option (* the round call an explicit declaration names, line *);
 interfaces:(string*(string*int))list (* spec -> its `resource_interface` line as written, line *);
 round_bodies:(string*(string*int))list (* maintenance contract -> its `round_body` call text, line *)}
(* A program stage may be a source folder (owner decision 2026-10-01): its text is the files listed in
   `sources`, joined in order.  Line numbers in diagnostics then count lines of the joined stage. *)
let stage_text dir =
  let read p = let c=open_in_bin p in
    Fun.protect ~finally:(fun ()->close_in_noerr c) (fun ()->really_input_string c (in_channel_length c)) in
  let names=String.split_on_char '
' (read (Filename.concat dir "sources"))
    |> List.map String.trim |> List.filter ((<>) "") in
  let present=Sys.readdir dir |> Array.to_list |> List.filter ((<>) "sources") in
  if List.exists (fun n->not (List.mem n present)) names || List.exists (fun n->not (List.mem n names)) present then
    fail 0 "STAGE_FOLDER" (dir^": `sources` must list exactly the folder's files");
  String.concat "" (List.map (fun n->read (Filename.concat dir n)) names)
(* Rule 7 (owner approval of the table count certificate, 2 November 2026; Pinnacle F22): a listing
   line `certificate T pop=P pos=Q base=B width=W [md5=H]` ties the listing tables P and Q to the
   universally bounded table T: P[i] is the number of set bits of T[B + i], row i of Q (Q[i*W .. i*W + W))
   lists those bits' positions from the top down, and H is the digest of T the evaluator that made them
   computed.  The listing reads P and Q as it reads any listing table, so its verdict is the verdict of
   the listing as written: a loop `for t < P[e - B]` over the certified set bits runs exactly P[e - B]
   trips, each checked like any trip.  What no rule here can check is that T's words have these bits,
   since T is known only by its bounds: that rests on the evaluator and is named in the verdict by H.
   What contradicts T's declaration is refused (CERTIFICATE): T not universally bounded, P or Q not
   listing tables, Q of the wrong length, words past T's extent, a count above W, positions not strictly
   descending below W, or a certified word (the sum of 2^position over its row) outside T's bounds. *)
let certificate_lines : (int * string) list ref = ref []
(* the checked certificates: table, pop, pos, base, width, words, set bits, digest *)
let certificates_checked : (string * string * string * Z.t * int * int * int * string option) list ref = ref []
let check_certificates () =
  (* the words certified so far, by table and index: two certificates of one table agree *)
  let certified = Hashtbl.create 16 in
  certificates_checked := List.rev_map (fun (line, rest) ->
      match List.filter (fun w -> w <> "") (String.split_on_char ' ' (trim rest)) with
      | [] -> fail line "CERTIFICATE" "a certificate names its table"
      | t :: fields ->
        let kv = List.map (fun f -> split_at line f "=") fields in
        let get k = match List.assoc_opt k kv with
          | Some v -> v | None -> fail line "CERTIFICATE" ("a certificate needs "^k^"=") in
        (* every count and index in exact integers *)
        let nat k = input_natural line (get k) in
        let pop = get "pop" and pos = get "pos" and base = nat "base" and width = nat "width" in
        let extent,lower,upper = match Hashtbl.find_opt bounded_tables t with
          | Some b -> b | None -> fail line "CERTIFICATE" (t^" is not a universally bounded table") in
        let entries name = match Hashtbl.find_opt input_tables name with
          | Some x -> x.entries | None -> fail line "CERTIFICATE" (name^" is not a listing table") in
        let p = entries pop and q = entries pos in
        let words = Array.length p in
        if Z.sign width <= 0 || not (Z.equal (Z.of_int (Array.length q)) (Z.mul width (Z.of_int words))) then
          fail line "CERTIFICATE" (Printf.sprintf "%s holds %d entries; %d words of width %s need %s" pos (Array.length q) words
                                     (Z.to_string width) (Z.to_string (Z.mul width (Z.of_int words))));
        if Z.gt (Z.add base (Z.of_int words)) (Z.of_int extent) then
          fail line "CERTIFICATE" (Printf.sprintf "words %s..%s are past %s's extent %d" (Z.to_string base)
                                     (Z.to_string (Z.add base (Z.of_int (words-1)))) t extent);
        if not (Z.fits_int width) then
          fail line "CERTIFICATE" (Printf.sprintf "a width of %s is past the machine integers" (Z.to_string width));
        let w = Z.to_int width in
        let set = ref 0 in
        Array.iteri (fun i c ->
            if Z.sign c < 0 || Z.gt c width then
              fail line "CERTIFICATE" (Printf.sprintf "%s[%d] = %s set bits in a word of width %d" pop i (Z.to_string c) w);
            let c = Z.to_int c in
            let v = ref Z.zero and prev = ref width in
            for k = 0 to w - 1 do
              let b = q.(i*w+k) in
              if k < c then (
                if Z.sign b < 0 || Z.geq b !prev then
                  fail line "CERTIFICATE" (Printf.sprintf "row %d of %s is not strictly descending below %d" i pos w);
                prev := b; v := Z.add !v (Z.shift_left Z.one (Z.to_int b)))
              (* past the set bits, the row is padded with zeros *)
              else if Z.sign b <> 0 then
                fail line "CERTIFICATE" (Printf.sprintf "row %d of %s is not padded with zeros past its %d set bits" i pos c)
            done;
            let at = Z.add base (Z.of_int i) in
            if Z.lt !v lower || Z.gt !v upper then
              fail line "CERTIFICATE" (Printf.sprintf "the certified word %s = %s is outside %s's bounds [%s, %s]"
                                         (Printf.sprintf "%s[%s]" t (Z.to_string at)) (Z.to_string !v) t (Z.to_string lower) (Z.to_string upper));
            (match Hashtbl.find_opt certified (t, at) with
             | Some u when not (Z.equal u !v) ->
               fail line "CERTIFICATE" (Printf.sprintf "two certificates of %s disagree on %s[%s]: %s and %s" t t (Z.to_string at) (Z.to_string u) (Z.to_string !v))
             | _ -> Hashtbl.replace certified (t, at) !v);
            set := !set + c) p;
        (t, pop, pos, base, w, words, !set, List.assoc_opt "md5" kv))
      !certificate_lines
let parse path =
  premise_sources:=[];
  let folder=(try Sys.is_directory path with Sys_error _->false) in
  let channel=if folder then stdin else open_in_bin path in
  let pending=ref (if folder then
    (let parts=String.split_on_char '
' (stage_text path) in
     match List.rev parts with ""::r->List.rev r | _->parts) else []) in
  let input_line channel=if not folder then input_line channel else
    match !pending with []->raise End_of_file | l::r->pending:=r; l in
  let close_in channel=if not folder then close_in channel in
  let lines=ref [] and n=ref 0 in
  (try while true do incr n; let s=input_line channel in
    let s=if !n=1 && starts "\239\187\191" s then sub s 3 (String.length s) else s in
    if starts "# cycle" s then fail !n "HEADER" "independent QEC cycle is forbidden";
    if String.contains s '#' then (incr pf_comments; if !pf_comment_line=0 then pf_comment_line:= !n);
    let s=List.hd(String.split_on_char '#' s) in
    if trim s<>"" then (
      let depth=ref 0 in while !depth<String.length s && s.[!depth]=' ' do incr depth done;
      if !depth<String.length s && s.[!depth]='\t' then fail !n "INDENTATION" "use spaces";
      lines:=(!depth,trim s,!n)::!lines)
    done with End_of_file->close_in channel);
  let a=Array.of_list(List.rev !lines) and i=ref 0 in
  let rec block parent =
    let nodes=ref [] and indent=ref None in
    while !i<Array.length a && let d,_,_=a.(!i) in d>parent do
      let depth,text,line=a.(!i) in incr i;
      (match !indent with None->indent:=Some depth | Some d when d=depth->() | _->fail line "INDENTATION" "inconsistent body indentation");
      let children=block depth in nodes:={text;line;children}::!nodes
    done; List.rev !nodes in
  let machine=ref None and specs=ref [] and env=ref(List.map(fun(k,n)->k,scalar_z n) !input_scalars)
    and params=ref None and gadgets=ref [] and program=ref None and mraw=ref [] and round_bodies=ref [] and mmode=ref None and mround=ref None and interfaces=ref [] in
  let closed text =
    let b=Buffer.create 200 in Buffer.add_string b text;
    while not(String.contains (Buffer.contents b) '}') && !i<Array.length a do
      let _,t,_=a.(!i) in incr i; Buffer.add_char b ' ';Buffer.add_string b t done;
    Buffer.contents b in
  while !i<Array.length a do
    let indent,text,line=a.(!i) in incr i;
    if indent<>0 then fail line "INDENTATION" "unexpected top-level indentation";
    if starts "machine " text then (
      if !machine<>None then fail line "MACHINE" "duplicate machine";
      let fs=fields line (machine_units @ optional_machine_units) (closed text) in
      let values=List.map(fun(k,e)->k,constant line k (eval line [] [] e))fs in
      List.iter(fun(k,u)->match List.assoc_opt k values with
        | None->fail line "MACHINE" ("missing "^k)
        | Some 0 when u="ns"->fail line "DURATION" (k^" must be positive") | _->()) machine_units;
      mraw:=fs;
      machine:=Some values)
    else if starts "spec " text && ends ":" text then (
      let name=trim(sub text 5 (String.length text-1)) in
      if List.mem_assoc name !specs then fail line "SPEC" ("duplicate spec "^name);
      if !i>=Array.length a then fail line "SPEC" "missing resource clause";
      let d,t,l=a.(!i) in incr i;
      if d=0 || not(starts "resource " t) then fail l "SPEC" "expected indented resource clause";
      specs:=(name,fields l (units_of_spec name) (closed t))::!specs;
      (* the premise rule: a premise names the paper's claim it rests on *)
      if premise_name name<>None then (
        if not (premise_name_ok (Option.get (premise_name name))) then
          fail l "PREMISE" ("spec "^name^": a premise's name is letters, digits and _");
        let source=if !i<Array.length a then (let d,t,_=a.(!i) in if d>0 then premise_source_of t else None) else None in
        match source with
        | Some s -> incr i;
          (* at most 8, the counters [premise_slots] keeps *)
          if List.length !premise_sources>=8 then fail l "PREMISE" "a listing declares at most 8 premises";
          premise_sources:= !premise_sources @ [Option.get (premise_name name),s]
        | None -> fail l "PREMISE" ("spec "^name^": the resource clause is followed by source \"<the paper's claim>\""));
      if !i<Array.length a then (let d,t,l=a.(!i) in if d>0 && starts "resource_interface " t then (
        interfaces:=(name,(t,l)):: !interfaces; incr i));
      (* `round_body <gadget>(<literal arguments>)`: one round of one maintained block is this call
         (a maintenance contract only; the VM measures the call against the contract). *)
      if !i<Array.length a then (let d,t,l=a.(!i) in if d>0 && starts "round_body " t then (
        incr i;
        if not (name="maintenance" || starts "maintenance." name || starts "maintenance@" name) then
          fail l "SPEC_SYNTAX" ("round_body belongs to a maintenance contract, not spec "^name);
        round_bodies:=(name,(trim(sub t 11 (String.length t)),l)):: !round_bodies)))
    else if starts "maintenance " text then (
      (* The maintenance mode of the listing, declared: `background` (idle blocks are kept alive by
         the reservation of spec maintenance), `explicit` (idle rounds and their decodes are
         operations of the listing) or `none` (nothing keeps idle data alive). *)
      if !mmode<>None then fail line "MAINTENANCE_MODE" "duplicate maintenance declaration";
      let m=trim(sub text 12 (String.length text)) in
      (* `maintenance explicit <gadget>(<literal arguments>)` names the listing's round call *)
      let m=if starts "explicit " m then (
          let call=trim(sub m 9 (String.length m)) in
          if find call "("=None || not (ends ")" call) then
            fail line "MAINTENANCE_MODE" "an explicit declaration names its round call: `maintenance explicit <gadget>(<literal arguments>)`";
          mround:=Some (call,line); "explicit")
        else m in
      if not (List.mem m ["background";"explicit";"none"]) then
        fail line "MAINTENANCE_MODE" "the declaration is `maintenance background`, `maintenance explicit [<round call>]` or `maintenance none`";
      mmode:=Some m)
    else if starts "params " text then (
      if !params<>None then fail line "PARAMETER" "duplicate params"; params:=Some(split(sub text 7 (String.length text))))
    else if starts "witness " text then List.iter(fun item->
      let k,v=split_at line item "=" in if List.mem_assoc k !env then fail line "WITNESS" ("duplicate "^k);
      env:=(k,scalar_z(natural_z line v))::!env) (split(sub text 8 (String.length text)))
    else if starts "gadget " text then (
      let name,rest=split_at line (sub text 7 (String.length text)) "[" in
      let extents,rest=split_at line rest "](" in let args,span=split_at line rest ") spans " in
      if not(ends ":" span) || List.mem_assoc name !gadgets then fail line "GADGET" "invalid or duplicate gadget";
      let formals=split args in
      if List.length formals<>List.length(List.sort_uniq compare formals) then fail line "GADGET" "duplicate formal";
      let g={name;formals;span=quantity line "ns" (sub span 0 (String.length span-1));span_text=sub span 0 (String.length span-1);body=block 0;line;extents} in
      if g.body=[] then fail line "GADGET" "empty body requires skip";
      gadgets:=(name,g)::!gadgets)
    else if starts "program[" text && ends "]:" text then (
      if !program<>None then fail line "PROGRAM" "duplicate program";
      let widths=split(sub text 8 (String.length text-2)) |> List.map(fun x->split_at line x ":") in
      let names=List.sort compare (List.map fst widths) in
      if names<>["ancilla";"c";"data";"syndrome"] then fail line "PROGRAM" "declare all four register widths exactly once";
      let widths=List.map(fun(k,v)->k,expression line v)widths in program:=Some(widths,block 0))
    else if starts "table " text then (
      (* A listing table: constants the compiler derived and signed off with the listing. *)
      let name,value=split_at line (sub text 6 (String.length text)) "=" in
      if match_re "[a-zA-Z_][a-zA-Z0-9_']*" name=None then fail line "TABLE" "a listing table needs an identifier";
      if Hashtbl.mem input_tables name || Hashtbl.mem bounded_tables name then fail line "TABLE" ("table "^name^" is declared twice");
      if not(starts "[" value && ends "]" value) then fail line "TABLE" "a listing table is [n0, n1, ...]";
      let entries=Array.of_list(List.map(input_natural line) (split(sub value 1 (String.length value-1)))) in
      let prefix_max=Array.make (Array.length entries+1) Z.zero in
      Array.iteri(fun i n->prefix_max.(i+1)<-Z.max prefix_max.(i) n) entries;
      Hashtbl.add input_tables name {entries;prefix_max};
      Symsum.set_table name entries)
    else if starts "resource {" text then ()
    else if starts "certificate " text then certificate_lines := (line, sub text 12 (String.length text)) :: !certificate_lines
    else fail line "SYNTAX" ("unsupported top-level construct: "^sub text 0 (min 100 (String.length text)))
  done;
  let machine=match !machine with Some m->m | None->fail 0 "MACHINE" "missing machine" in
  check_certificates ();
  let widths,body=match !program with Some p->p | None->fail 0 "PROGRAM" "missing program" in
  let data=List.assoc "data" widths in
  if body=[] then fail 0 "PROGRAM" "empty program requires skip";
  let declared=Option.value ~default:[] !params and supplied=List.map fst !env in
  (* Missing execution inputs cannot admit a program. They also cannot rescue
     an initial data register whose width is already exactly known to exceed
     the machine. Report this necessary failure without guessing absent values.
     Unexpected inputs and duplicate declarations retain witness rejection. *)
  if List.sort compare declared <> List.sort compare supplied &&
     List.length declared=List.length(List.sort_uniq compare declared) &&
     List.for_all(fun k->List.mem k declared)supplied then (
    let initial=try Some(constant 0 "initial data width" (eval 0 !env [] data))
      with Error _ -> None in
    match initial with
    | Some n when n>List.assoc "qubits" machine ->
        fail 0 "QUBIT_CAPACITY" (Printf.sprintf
          "initial data qubits %d exceed machine capacity %d; this necessary rejection uses only supplied inputs, not a complete execution witness"
          n (List.assoc "qubits" machine))
    | _ -> ());
  if List.sort compare declared <> List.sort compare supplied then
    fail 0 "WITNESS" ("witness must bind exactly the parameters; missing: "^
      String.concat ", " (List.filter(fun k->not(List.mem k supplied)) declared)^
      "; unexpected: "^String.concat ", " (List.filter(fun k->not(List.mem k declared)) supplied));
  (* the listing's statements, for FORMALRV_VM_PROGRESS_EVERY's coverage *)
  (if Vm_progress.on then
     let rec count (ns:node list) = List.fold_left (fun a (n:node) -> a + 1 + count n.children) 0 ns in
     Vm_progress.set_statements (List.fold_left (fun a (_,(g:gadget)) -> a + count g.body) (count body) !gadgets));
  {machine;specs= !specs;env= !env;gadgets= !gadgets;body;widths;data;path;mraw= !mraw;round_bodies= !round_bodies;mmode= !mmode;mround= !mround;interfaces= !interfaces}

(* Formals of [g] that occur only inside table brackets (every enclosing bracket is a table
   read, none is a register operand) or as arguments of calls. Such a formal can be lifted to a
   fresh symbol over its argument's range without changing any address. *)
let symbolic_formal_cache : (string, string list) Hashtbl.t = Hashtbl.create 16
(* The gadgets above ([visiting]) change an answer only where the examination meets one of them
   again and is cut. An examination that met no cut is the one made from the top, and is
   remembered the same way: otherwise every call site examines its callee's whole body again,
   and that callee its own, which multiplies along the call tree. *)
let symbolic_formal_cuts = ref 0
let rec symbolic_formals ?(visiting=[]) (lookup : string -> gadget option) (g:gadget) =
  match Hashtbl.find_opt symbolic_formal_cache g.name with Some l -> l | None ->
  if List.mem g.name visiting then (incr symbolic_formal_cuts; []) else
  let cuts_before= !symbolic_formal_cuts in
  let registers=["data";"ancilla";"c";"syndrome";"s";"a";"d";"source"] in
  let bad=Hashtbl.create 8 in
  let ident c=match c with 'a'..'z'|'A'..'Z'|'0'..'9'|'_'|'\'' -> true | _ -> false in
  let words text=let n=String.length text and acc=ref [] and i=ref 0 in
    while !i<n do
      if ident text.[!i] then (let j=ref !i in while !j<n && ident text.[!j] do incr j done;
        acc:=String.sub text !i (!j - !i) :: !acc; i:= !j) else incr i done; !acc in
  (* Occurrences inside brackets: allowed only when every enclosing bracket is a table read. *)
  let scan text =
    let n=String.length text in
    let stack=ref [] and last_ident=ref "" and i=ref 0 in
    while !i<n do
      let c=text.[!i] in
      if ident c then (
        let j=ref !i in while !j<n && ident text.[!j] do incr j done;
        let w=String.sub text !i (!j - !i) in
        if List.mem w g.formals && !stack<>[] && not (List.for_all (fun o -> o) !stack) then Hashtbl.replace bad w ();
        last_ident:=w; i:= !j)
      else (
        (match c with
         | '[' -> stack:=(not (List.mem !last_ident registers) && Hashtbl.mem input_tables !last_ident) :: !stack
         | ']' -> (match !stack with _ :: r -> stack:=r | [] -> ())
         | ' ' | '	' -> ()
         | _ -> last_ident:="");
        incr i)
    done in
  (* Outside brackets a formal may only be an argument of a call whose formal is itself
     symbolic-only; any other bare use (timestamps, loop bounds, counts) disqualifies it. *)
  let bare text =
    let n=String.length text in
    let buf=Buffer.create n and depth=ref 0 in
    String.iter (fun c -> if c='[' then incr depth; if !depth=0 then Buffer.add_char buf c else Buffer.add_char buf ' ';
      if c=']' then decr depth) text;
    let outside=Buffer.contents buf in
    ignore n;
    match (try Some (Str.search_forward (Str.regexp_string "call ") outside 0) with Not_found -> None) with
    | Some k ->
      let before=String.sub outside 0 k and after=String.sub outside (k+5) (String.length outside-k-5) in
      List.iter (fun w -> if List.mem w g.formals then Hashtbl.replace bad w ()) (words before);
      (match String.index_opt after '(' with
       | None -> ()
       | Some p ->
         let callee=String.trim (String.sub after 0 p) in
         let callee=if String.length callee>10 && String.sub callee 0 10="uncompute " then "!rev!"^String.trim (String.sub callee 10 (String.length callee-10)) else callee in
         let inner=String.sub after (p+1) (String.length after-p-1) in
         let inner=match String.rindex_opt inner ')' with Some q -> String.sub inner 0 q | None -> inner in
         let args=split inner in
         let target=lookup callee in
         let ok_formals=match target with
           | Some c -> symbolic_formals ~visiting:(g.name :: visiting) lookup c
           | None -> [] in
         List.iteri (fun k a -> List.iter (fun w -> if List.mem w g.formals then (
             match target with
             | Some c when k < List.length c.formals && List.mem (List.nth c.formals k) ok_formals -> ()
             | _ -> Hashtbl.replace bad w ())) (words a)) args)
    | None -> List.iter (fun w -> if List.mem w g.formals then Hashtbl.replace bad w ()) (words outside) in
  let rec walk_nodes nodes = List.iter (fun (nd:node) -> scan nd.text; bare nd.text; walk_nodes nd.children) nodes in
  scan g.span_text; walk_nodes g.body;
  let l=List.filter (fun f -> not (Hashtbl.mem bad f)) g.formals in
  if visiting=[] || !symbolic_formal_cuts=cuts_before then Hashtbl.replace symbolic_formal_cache g.name l; l
let diag_walks : (string, int) Hashtbl.t = Hashtbl.create 64
let diag_partitions : (string, int) Hashtbl.t = Hashtbl.create 64
let diag_bump t k = Hashtbl.replace t k (1 + Option.value ~default:0 (Hashtbl.find_opt t k))
(* Inclusive cpu milliseconds per walk kind and gadget (diagnostics only). *)
let diag_cpu : (string, int) Hashtbl.t = Hashtbl.create 64
let diag_timed k f =
  let t0=Sys.time () in
  let saved= !diag_active in
  diag_active:=k :: saved;
  let finish () = diag_active:=saved; Hashtbl.replace diag_cpu k (int_of_float ((Sys.time () -. t0) *. 1000.)
    + Option.value ~default:0 (Hashtbl.find_opt diag_cpu k)) in
  match f () with v -> finish (); v | exception e -> finish (); raise e
let write_diag () = match Sys.getenv_opt "FORMALRV_VM_DIAG" with
  | None -> ()
  | Some path ->
    let o = open_diag_out "FORMALRV_VM_DIAG" path in
    Printf.fprintf o "at line %d cpu %.1f\n" !diag_line (Sys.time ());
    Printf.fprintf o "active %s\n" (String.concat " > " (List.rev !diag_active));
    (* the 400 largest of each table; the uses of the abstract-case rule and the trip-by-trip
       fallbacks are written whatever their rank, so that a file without such a line says the rule
       was not taken *)
    let dump label t = Hashtbl.fold (fun k n acc -> (n,k)::acc) t [] |> List.sort compare |> List.rev
      |> List.iteri (fun i (n,k) -> if i < 400 || starts "abstract-case " k || starts "step-trips " k
        then Printf.fprintf o "%s %d %s\n" label n k) in
    dump "walks" diag_walks; dump "partitions" diag_partitions; dump "cpu_ms" diag_cpu; dump "probe" probe_sites; close_out o
let () = at_exit write_diag
let () =
  match Option.map float_of_string (Sys.getenv_opt "FORMALRV_VM_DIAG_EVERY") with
  | None -> ()
  | Some every ->
    let next = ref every in
    diag_tick := (fun () -> if Sys.time () > !next then (next := Sys.time () +. every; write_diag ()))
let measured_services : (string, int array) Hashtbl.t = Hashtbl.create 64
(* Measurement mode also records the program-level totals before the machine
   and program budgets are compared, so a refused budget still reports them. *)
let program_measure : string option ref = ref None
let measured_footprint : (string, Z.t) Hashtbl.t = Hashtbl.create 64
let () = at_exit (fun () -> match Sys.getenv_opt "FORMALRV_VM_MEASURE" with
  | None -> ()
  | Some path ->
    let o = open_diag_out "FORMALRV_VM_MEASURE" path in
    Hashtbl.iter (fun name a -> Printf.fprintf o "%s qubits=%s %s
" name
      (Z.to_string (Option.value ~default:Z.zero (Hashtbl.find_opt measured_footprint name)))
      (String.concat " " (Array.to_list (Array.mapi (fun i n -> Printf.sprintf "%s=%d" service_fields.(i) n) a)))) measured_services;
    (match !program_measure with Some line -> output_string o (line^"
") | None -> ());
    close_out o)
(* [top]: an exclusive affine upper cut, every qubit of the band lies below it (step W). *)
type site = {reg:string; base:affine; count:Z.t; top:affine option}
(* The text of an operand list and of each operand depends only on that text (and, for an operand,
   on whether the list holds records): the list's operand texts, and an operand's register and
   endpoint texts, are cut once and kept (successful cuts only: malformed text fails each time it
   is read, with its own line; the tables are emptied past 100,000 entries). What the endpoints
   evaluate to is computed at every use, as before. *)
let operand_list_cache : (string, string list) Hashtbl.t = Hashtbl.create 4096
let operand_cache : (bool * string, string * string list) Hashtbl.t = Hashtbl.create 4096
let cached_put t k v = if Hashtbl.length t>=100000 then Hashtbl.reset t; Hashtbl.add t k v
let operand_list text = match Hashtbl.find_opt operand_list_cache text with
  | Some parts -> parts
  | None -> let parts=split text in cached_put operand_list_cache text parts; parts
let operand_syntax line ~records part = match Hashtbl.find_opt operand_cache (records,part) with
  | Some r -> r
  | None ->
    let allowed=if records then ["c";"syndrome";"source c";"source m"] else ["data";"ancilla"] in
    let prefix,rest=split_at line part "[" in
    if not(ends "]" rest) then fail line "OPERAND" "operand must end with ]";
    let reg=match String.split_on_char ' ' prefix |> List.filter((<>)"") with
      | [r]->r | [axis;r] when List.mem axis ["X";"Y";"Z"] && not records->r
      (* A source record register cell: mutable classical memory in source coordinates. *)
      | ["source";r] when records->"source "^r
      | _->fail line "OPERAND" "malformed register or Pauli prefix" in
    let reg=match reg with "d"->"data"|"a"->"ancilla"|"s"->"syndrome"|r->r in
    if not(List.mem reg allowed) then fail line "REGISTER_KIND" ("unexpected register "^reg);
    let endpoint=sub rest 0 (String.length rest-1) in
    let r=(reg,split ~sep:':' endpoint) in
    cached_put operand_cache (records,part) r; r
let parse_sites line env bounds ~records ?(fallback=1) text =
  let one part =
    let reg,endpoints=operand_syntax line ~records part in
    let base,count=match endpoints with
      | [lo]->value line env bounds lo,Z.of_int fallback
      | [lo;hi]->let lo=value line env bounds lo and hi=value line env bounds hi in
        let delta=combine line (-1) hi lo in
        let l,h=interval line bounds delta in
        lo,(if Z.sign h<0 then Z.zero else if Z.sign l<0 then fail line "NONUNIFORM_LOOP" "range emptiness varies"
            else Z.succ (constant_z line "range width" delta))
      | _->fail line "OPERAND" "unsupported range syntax" in
    let lo,_=interval line bounds base in
    if Z.sign lo<0 then fail line "OPERAND" "negative physical index";
    {reg;base;count;top=None} in
  let sites=List.map one (operand_list text) in
  let every_pair () =
  List.iteri(fun i a->List.iteri(fun j b->if i<j && a.reg=b.reg && Z.sign a.count>0 && Z.sign b.count>0 then (
    let d=combine line (-1) b.base a.base in
    if d.terms=[] && Z.lt d.c a.count && Z.gt d.c (Z.neg b.count) then
      fail line "DUPLICATE_OPERAND" "overlapping ranges within one operand list"
    else if d.terms<>[] && (has_param a.base || has_param b.base) then (
      let lo,hi=refined_interval line bounds d (fun lo hi -> Z.geq lo a.count || Z.leq hi (Z.neg b.count)) in
      if not (Z.geq lo a.count || Z.leq hi (Z.neg b.count)) then (
        (* Distinct at every instantiation the summary is used for: checked there (step V). *)
        incr disjoint_serial;
        defer (Printf.sprintf "U:%s:%s:%d" (Z.to_string a.count) (Z.to_string b.count) !disjoint_serial, d, Z.one)))))sites)sites in
  (* A long operand list (a route statement names hundreds of qubits): when the operands of each
     register all have one shape, every pair of one register differs by a constant, so the only
     thing [every_pair] can do is refuse two overlapping ranges, and two ranges of a register overlap
     exactly when two that are next to each other by start do. Constants and widths that are machine
     integers only: then no difference can meet the evaluation limit that [every_pair] would report
     first. Anything else is [every_pair]. *)
  (match sites with
   | _::_::_::_::_::_::_::_::_ ->
     (try
        let regs=Hashtbl.create 4 in
        (* terms as [combine] leaves them (symbols increasing, none twice, no zero): equal lists
           then cancel to a constant, as [every_pair] finds *)
        let rec plain = function
          | (v,k)::(((w,_)::_) as rest) -> compare v w<0 && Z.sign k<>0 && plain rest
          | [(_,k)] -> Z.sign k<>0
          | [] -> true in
        List.iter (fun (s:site) -> if Z.sign s.count>0 then (
          if not (Z.fits_int s.base.c && Z.fits_int s.count && plain s.base.terms) then raise Exit;
          match Hashtbl.find_opt regs s.reg with
          | None -> Hashtbl.replace regs s.reg (s.base.terms,ref [s])
          | Some (terms,l) -> if terms<>s.base.terms then raise Exit; l:=s:: !l)) sites;
        Hashtbl.iter (fun _ (_,l) ->
          let a=Array.of_list !l in
          Array.stable_sort (fun (x:site) (y:site) -> Z.compare x.base.c y.base.c) a;
          for i=0 to Array.length a-2 do
            if Z.gt (Z.add a.(i).base.c a.(i).count) a.(i+1).base.c then
              fail line "DUPLICATE_OPERAND" "overlapping ranges within one operand list"
          done) regs
      with Exit -> every_pair ())
   | _ -> every_pair ());
  sites
(* A record parity's family `⊕ v < n . (b₁ ∧ … ∧ mask)`: per term v below n whose mask is nonzero, its
   bands as [band] reads them with v bound (a term whose mask is 0 is left out); None when the text has
   no such family or [count], [mask] or [band] fails. *)
let parity_family line ~count ~mask ~band rest=match find rest "\xe2\x8a\x95" with
  | None->None
  | Some i->(try
      let body=trim (sub rest (i+3) (String.length rest)) in
      let binder,after=split_at line body "<" in
      let count_text,inner=split_at line after " . (" in
      if not (ends ")" inner) then raise Exit;
      let parts=List.map trim (Str.split (literal_re "\xe2\x88\xa7") (sub inner 0 (String.length inner-1))) in
      let mask_text=List.nth parts (List.length parts-1) and bands=List.filteri(fun j _->j<List.length parts-1)parts in
      let n=count count_text in
      if n>4096 || bands=[] then raise Exit;
      Some (List.filter ((<>) []) (List.init n (fun k->with_binding (trim binder) (scalar k) (fun ()->
        if mask mask_text then List.map band bands else []))))
    with Exit | Error _ | Not_found | Failure _ | Invalid_argument _->None)
let site_count line sites = List.fold_left(fun n s->Z.add n s.count) Z.zero sites
let site_count_int line sites = zint line "physical site count" (site_count line sites)

type action={time:Z.t;stop:Z.t;order:int;line:int;kind:string;qubits:site list;work:site list}
(* Protocol findings on records: what a frame still owes when it ends, beside its record ports.
   [nw]: record cells a statement reads for which no earlier write was found in the frame, with the
   first and last time of the read and the reading statement's line; [nd]: the same for a value
   read (a parity, a frame update, a guard) and an earlier decode; [np]: cells of the syndrome
   register a statement writes for which no decode at or after the write was found in the frame
   ([nfirst]: the write's start, [nlast]: its completion); [nall]: no decode reads a syndrome cell
   anywhere in the frame, so every syndrome write of it is pending: they are the syndrome cells of
   its write port, and instead of needs the frame keeps this mark, the least line of such a write
   statement and its clause (one word in a summary, where a need would be kept in every cached
   instance of a round); [dq]: cells a parity writes (a parity's output is a decoded value), with
   the completion time. Times are on the clock of the record ports beside them. Read by
   [check_records] only, for the report.
   For the report's `first` item a need also keeps where it comes from: [nline] the statement that
   reads (for [np]: writes) the cells, [ntext] its clause as the listing writes it, and [nvia] the statement of
   the frame the need is now in through which it arrived (a call's or loop's line; 0 while the need
   is in the frame of its own statement).
   Rule U1 (docs/design/VM_SOURCE_RECORD_ORDER.md) reads three more facts of a need of [nw]:
   [nread] its cells hold a cell a statement reads (the two ends of a hull do); [ndense] every cell
   of it is read; [nfirm] no write that comes before the read in the listing's order (an earlier
   owner of a frame it has left, an earlier trip of a loop it has left) may meet its cells;
   [nunless] the pairs (the need's cells, an earlier write's cells) that only gadget formals or
   parameters do not tell apart: the need is firm once each pair is shown apart where they are
   numbers, and not before; [nmet] a write of a frame the need has left may meet its cells (no
   initial value), other than the reading statement's own write on its own trip (after its read);
   [nlater] cells of it that a write listed later, in a frame it has left, writes, run or not, its
   cells known exactly (a later statement, a later trip, the statement's own write on a later
   trip), at most [later_cap] sites, fewer being the reporting side; with the trips of an enclosing
   loop the write runs on, until that loop takes them (None: every trip). *)
(* the trips of a loop a write piece runs on (rule U1; [gw] below) *)
type wtag=Classes of string*int*int (* loop symbol, modulus, class *)
  | Trips of string*int list*int (* loop symbol, trips, an offset added to each (the list is shared) *) | Mixed
  | Unknown of string list option (* an arm whose trips are not listed: the symbols its selector reads, None if not known *)
type pf_need={nsite:site;nfirst:Z.t;nlast:Z.t;nline:int;ntext:string;nvia:int;nread:bool;ndense:bool;nfirm:bool;
  nunless:(site*site) list;nmet:bool;nlater:(site*wtag option) list}
let later_cap=16
(* [gw]: every piece of the frame's source record write port, with its time as the port gives it
   (the piece is told from another of the same cells by it), and two sets of its cells (rule U1,
   docs/design/VM_SOURCE_RECORD_ORDER.md): those it may leave unwritten (for a cover: between a
   strided loop's trips, between clustered pieces; every cell of a piece written under a guard, in
   one alternative or in a loop whose trips may not all run), and those it writes in no execution
   (for a write that may meet a read), with whether they are known exactly (where not, the piece
   writes none of its other cells for certain: rule U1 refuses only on exact cells); and for a
   piece written on some trips of a loop only, the loop's symbol and those trips (a residue class's,
   or a case arm's where its exact selector takes its label; [Mixed]: pieces of other trips merged,
   which cover nothing and meet as if on every trip, not exactly). Gap lists are kept to [gap_cap]
   runs a piece; past that a piece may leave every cell unwritten (covers) and may write every cell,
   not exactly (meets). *)
type pf_ports={nw:pf_need list;nd:pf_need list;np:pf_need list;nall:(int*string) option;dq:(site*Z.t) list;
  gw:(site*Z.t*site list*(site list*bool)*wtag option) list}
let gap_cap=4096
let pf_none={nw=[];nd=[];np=[];nall=None;dq=[];gw=[]}
(* Ports dropped because a site could not be moved or a comparison failed: a count above 0 says
   the record findings may miss a read (reported as `untracked_ports`). *)
let pf_lost=ref 0
(* A read of a source record register was checked (rules U1 and U2 of
   docs/design/VM_SOURCE_RECORD_ORDER.md): with ports dropped, U1 cannot be shown. *)
let pf_source_read=ref false
(* the case arms taken in place, numbered (rule U1's arm contexts) *)
let arm_serial=ref 0
(* A frame left more needs than are kept apart: they left as hulls ([pf_compact]). *)
let pf_coarse=ref false
(* A piece's trip tag under [fs], which may put a loop's symbol for a gadget's formal (rule U1): a
   symbol taken to another plus a constant keeps its trips, shifted; to a constant, the arm runs or
   not; to any other form, its trips are not listed ([Unknown] with the symbols it reads). *)
let pf_map_tag fs (s:site) (g:wtag option) =
  let image v=try Some (fs {s with base={c=Z.zero;terms=[(v,Z.one)]};count=Z.one;top=None}).base
    with Time_limit _ as e -> raise e | _ -> None in
  let syms v=match image v with Some b -> Some (List.map fst b.terms) | None -> None in
  match g with
  | None | Some Mixed -> g
  | Some (Trips (v,l,o)) -> (match image v with
    | Some {c;terms=[(v',k)]} when Z.equal k Z.one && Z.sign c=0 && v'=v -> g
    | Some {c;terms=[(v',k)]} when Z.equal k Z.one && Z.fits_int c -> Some (Trips (v',l,o-Z.to_int c))
    | Some {c;terms=[]} -> if Z.fits_int c && List.mem (Z.to_int c-o) l then None else Some (Unknown (Some []))
    | Some b -> Some (Unknown (Some (List.map fst b.terms)))
    | None -> Some (Unknown None))
  | Some (Classes (v,md,rho)) -> (match image v with
    | Some {c;terms=[(v',k)]} when Z.equal k Z.one && Z.sign c=0 && v'=v -> g
    | Some {c;terms=[(v',k)]} when Z.equal k Z.one && Z.fits_int c ->
      let c=Z.to_int c in Some (Classes (v',md,((rho-c) mod md+md) mod md))
    | Some {c;terms=[]} -> if md>0 && Z.fits_int c && ((Z.to_int c) mod md+md) mod md=rho then None else Some (Unknown (Some []))
    | Some b -> Some (Unknown (Some (List.map fst b.terms)))
    | None -> Some (Unknown None))
  | Some (Unknown None) -> g
  | Some (Unknown (Some l)) ->
    let rec all acc=function [] -> let l'=List.sort_uniq compare acc in if l'=l then g else Some (Unknown (Some l'))
      | v::rest -> (match syms v with Some l' -> all (l' @ acc) rest | None -> Some (Unknown None)) in
    all [] l
(* Findings ports with sites moved by [fs] and times by [ft]. A site [fs] cannot move is dropped
   and counted: a finding never refuses and never asks for another walk. *)
let pf_map fs ft (p:pf_ports) =
  if p==pf_none then p else
  let keep f x=try Some (f x) with Time_limit _ as e -> raise e | _ -> incr pf_lost; None in
  let need (n:pf_need)={n with nsite=fs n.nsite;nfirst=ft n.nfirst;nlast=ft n.nlast;
    nunless=List.map (fun (a,b)->(fs a,fs b)) n.nunless;nlater=List.map (fun (s,g)->(fs s,pf_map_tag fs s g)) n.nlater} in
  {nw=List.filter_map (keep need) p.nw;nd=List.filter_map (keep need) p.nd;np=List.filter_map (keep need) p.np;
   nall=p.nall;
   dq=List.filter_map (keep (fun (s,t)->(fs s,ft t))) p.dq;gw=List.filter_map (keep (fun (s,t,c,m,r)->(fs s,ft t,List.map fs c,(List.map fs (fst m),snd m),pf_map_tag fs s r))) p.gw}
(* The pending writes of a frame that carries the mark [nall], as needs: the syndrome cells of its
   write port [writes], each with its completion. *)
let pf_all_pending (line,text) (writes:(site*Z.t) list) =
  List.filter_map (fun ((s:site),t)->if s.reg="syndrome" && Z.sign s.count>0
    then Some {nsite=s;nfirst=t;nlast=t;nline=line;ntext=text;nvia=0;nread=false;ndense=false;nfirm=false;nunless=[];nmet=true;nlater=[]} else None) writes
type ports={borrowed:site list;returned:site list;consumed:site list;private_names:site list;
  windows:(site*Z.t*Z.t) list;unwindowed:site list;
  rreads:(site*(Z.t*Z.t)) list;rraw:(site*(Z.t*Z.t)) list;rwrites:(site*Z.t) list;rdecodes:(site*Z.t) list;
  (* the frame table's updates: when each is issued and when it completes (a record's write keeps
     only its completion; a guard in a pipelined loop is told from a later trip's update by both) *)
  fw:(Z.t*Z.t) list;
  pf:pf_ports}
(* Update windows: sorted, overlapping and abutting ones merged, at most 64 (the closest merged).
   Wider windows refuse more, never less. *)
let fw_compact l =
  let rec merge=function
    | (a,b)::(c,d)::r when Z.leq c b -> merge ((a,Z.max b d)::r)
    | x::r -> x::merge r
    | [] -> [] in
  let rec cap l=if List.length l<=64 then l else (
    let rec gap best=function
      | (_,b)::((c,_)::_ as r) -> gap (match best with Some g when Z.leq g (Z.sub c b) -> best | _ -> Some (Z.sub c b)) r
      | _ -> best in
    let g=Option.get (gap None l) in
    let rec close=function
      | (a,b)::(c,d)::r when Z.equal (Z.sub c b) g -> (a,d)::r
      | x::r -> x::close r
      | [] -> [] in
    cap (close l)) in
  cap (merge (List.sort compare l))
let no_ports={borrowed=[];returned=[];consumed=[];private_names=[];windows=[];unwindowed=[];
  rreads=[];rraw=[];rwrites=[];rdecodes=[];fw=[];pf=pf_none}
(* [akind]: 1 a route statement, 2 a two-qubit gate statement, 0 anything else (read for the
   protocol finding `gate_without_route` only). *)
type frame_action={at_time:Z.t;until:Z.t;rank:int;at_line:int;owner:int;akind:int;
  allocate:site list;borrow:site list;release:site list;private_frame:site list;give:site list;take:site list;
  aslack:Z.t (* as [rec_event.rslack]: what leaves the frame starts this much earlier than laid *)}
(* Rule 3: the program frame's actions, kept for the idle cadence (see [idle_cadence]) *)
let root_frame_actions : frame_action list option ref = ref None
(* Rule 3b: a program-frame `every` loop's window of an affine data site stands for every trip's use,
   so for the idle cadence alone it is replaced by one window per trip (the hull window action, the
   trips' actions). The qubit checker keeps the hull. Set from the program's `idle_period`. *)
let idle_trips_on = ref false
let idle_replace : (frame_action * frame_action list) list ref = ref []
(* Rule 4b (`round_credit: 1 total` on spec maintenance): the round body gadget, block qubits, data
   blocks and one block's service load of the one maintained code; None without the field. *)
let round_credit : (string * int * int * int array) option ref = ref None
(* the services a block's round carries in the rates of a round: gates, classical data, routing,
   ancilla bandwidth (decoders and factories stay charged) *)
let round_credit_services=[0;3;4;5]
(* The hull over trips first .. first+count-1 of a site affine in [symbol] ([repeat_ports]' hull). *)
let loop_hull_site symbol first count (s:site) =
  let k=Option.value ~default:Z.zero (List.assoc_opt symbol s.base.terms) in
  let offset=Z.mul k (Z.of_int (if Z.sign k>=0 then first else first+count-1)) in
  {s with base={c=Z.add s.base.c offset;terms=List.remove_assoc symbol s.base.terms};
    count=Z.add s.count (Z.mul (Z.abs k) (Z.of_int (count-1)));
    top=(match s.top with Some tp when List.mem_assoc symbol tp.terms -> None | tp -> tp)}
(* Rule 3b: a loop region's windows, keyed as [repeat_ports] lays them for an `every` loop (times from
   the region's start, the last trip's at (count-1)*period), each with one window per trip when its
   site is a data site affine in [symbol] alone with a nonzero coefficient: trip j (index first+j)
   names data[c + k*(first+j), +count) over [f + j*period, l + j*period]. The trips start exactly
   every [period] (the caller admits no charged period, gap base or residue class), so every use of
   that site by trip j lies in its window. Other windows, and loops past the work cap, keep the hull. *)
let idle_trip_windows symbol first count period origin stop (ports:ports) =
  let budget=ref 1_000_000 in
  (* one entry per window of [repeat_ports]' list, in its order: the window as laid, and its trips' *)
  List.map (fun ((s:site),f,l) ->
      let k=Option.value ~default:Z.zero (List.assoc_opt symbol s.base.terms) in
      let f'=Z.sub f origin and l'=Z.sub l origin in
      let key=(loop_hull_site symbol first count s,f',Z.add l' (Z.mul (Z.of_int (count-1)) period)) in
      if s.reg<>"data" || Z.sign k=0 || List.length s.base.terms<>1 || count<1 || count> !budget then key,None
      else (
        budget:= !budget-count;
        key,Some (List.init count (fun j ->
            let shift=Z.mul (Z.of_int j) period in
            ({s with base={c=Z.add s.base.c (Z.mul k (Z.of_int (first+j)));terms=[]};top=None},
             Z.add f' shift,Z.add l' shift)))))
    (ports.windows @ List.map (fun s->(s,origin,stop)) ports.unwindowed)

(* Allocation summaries are checked independently of quantitative event counts.
   A callee exports required live inputs, exact returned allocations and a private
   identity footprint. The caller checks these interfaces as one reservation.
   Convex hulls may overstate borrows/private footprints; returned allocations
   must be exact, so a hull can never manufacture an allocated qubit. *)
let merge_sites line sites =
 (* By register, then shape, then start (the order of [compare] on the pair (register, shape),
    compared field by field without building the pairs). *)
 let sorted=List.sort(fun a b->
     let c=compare a.reg b.reg in if c<>0 then c else
     let c=compare a.base.terms b.base.terms in if c<>0 then c else Z.compare a.base.c b.base.c)
   (List.filter(fun s->Z.sign s.count>0)sites) in
 let rec go acc=function
 | []->List.rev acc
 | x::xs->(match acc with
   | y::ys when x.reg=y.reg && x.base.terms=y.base.terms && Z.leq x.base.c (Z.add y.base.c y.count) ->
       let stop=Z.max (Z.add x.base.c x.count) (Z.add y.base.c y.count) in
       let top=match x.top,y.top with
         | Some a,Some b when a.terms=b.terms -> Some (if Z.gt a.c b.c then a else b)
         | _ -> None in
       go ({y with count=Z.sub stop y.base.c;top}::ys) xs
   | _->go (x::acc) xs) in go [] sorted
(* Box tests on the hot path; the [_refined] forms (triangular bounds too) only where an overlap
   would refuse (step Y4). *)
(* [t] lies at or above [s]'s cut (step W). *)
let above_cut line bounds (s:site) (t:site) = match s.top with
  | None -> false
  | Some top -> (try let lo,_=interval line bounds (combine line (-1) t.base top) in Z.sign lo>=0 with _ -> false)
(* The box interval of [b - a] for two bases of different shapes. [interval] is additive in the
   constant, so it is the interval of the difference of the two term lists, which depends only on
   the two shapes and the region, shifted by the difference of the constants. A frame compares
   thousands of sites of a few shapes: the shape part is computed once per pair of shapes and
   region (the same [combine] and [interval] as before, so the same value and the same refusals)
   and the difference itself is built only where the triangular refinement needs it. *)
(* Cost C3: the memo also keeps the terms of the shape difference. [combine line (-1) b a] has
   exactly those terms (the terms of a combination do not depend on the constants) and the constant
   [dc] computed here, and [interval] of it is the shifted shape interval; so the refinement is given
   that difference without building it again, and [refined_interval]'s own box test, which would
   recompute the same [lo, hi] that [decided] has just refused, is not repeated. *)
(* [srel]: the relational range of [sterms] as read from [relational_memo], with the
   [relational_generation] it was read at ([srel_gen], -1 before it is read). *)
type shape_memo_entry = {sl:Z.t; sh:Z.t; sterms:(string*Z.t) list; mutable srel_gen:int; mutable srel:(Z.t*Z.t) option}
let shape_memo : ((string*Z.t) list * (string*Z.t) list, shape_memo_entry) Hashtbl.t = Hashtbl.create 64
let shape_memo_bounds : (string * (int * int)) list ref = ref []
(* The shape part of [b - a] (memoized) and the constant part [dc]: the interval of [b - a] is
   (l + dc, h + dc). *)
let shape_part line bounds (b:affine) (a:affine) =
  if bounds != !shape_memo_bounds then (Hashtbl.reset shape_memo; shape_memo_bounds := bounds);
  let dc=limited_z line (Z.sub b.c a.c) in
  let r=match Hashtbl.find_opt shape_memo (b.terms,a.terms) with
    | Some r -> r
    | None ->
      let d=combine line (-1) {c=Z.zero;terms=b.terms} {c=Z.zero;terms=a.terms} in
      let l,h=interval line bounds d in
      let r={sl=l;sh=h;sterms=d.terms;srel_gen=(-1);srel=None} in
      Hashtbl.replace shape_memo (b.terms,a.terms) r; r in
  dc,r
let shape_difference line bounds (b:affine) (a:affine) =
  let dc,r=shape_part line bounds b a in
  Z.add r.sl dc,Z.add r.sh dc,{c=dc;terms=r.sterms}
let shape_interval line bounds (b:affine) (a:affine) =
  let lo,hi,_=shape_difference line bounds b a in lo,hi
(* [decided] asked of the box interval (l + dc, h + dc) of [b - a] as [shifted l h dc], the test
   written with the constants on the other side (l and h can be far larger than dc and the counts,
   and the sums are then not formed); where it fails and [refine] is set, the triangular
   refinement as before, and [decided] of the refined interval. *)
(* The refinement reads [!relational_range] of the difference, which is the relational range of its
   terms read from [relational_memo] shifted by dc (where a symbol of the terms has relational
   bounds): that read is kept on the shape's entry and taken again while the memo has not been
   emptied since, the memo's own value for the same key in the meantime; and decided (max (l, l')
   + dc) (min (h, h') + dc) is [shifted] of (max (l, l'), min (h, h')). *)
let difference_decided refine line bounds (b:affine) (a:affine) shifted decided =
  let dc,r=shape_part line bounds b a in
  shifted r.sl r.sh dc || (refine && (
    let () = probe_bump "relational refinement" in
    let rel=if List.exists (fun (v,_) -> Hashtbl.mem relational v) r.sterms then (
        if r.srel_gen = !relational_generation then r.srel else (
          let x = !relational_terms_range line bounds r.sterms in
          r.srel <- x; r.srel_gen <- !relational_generation; x))
      else None in
    match rel with
    | Some (l',h') -> shifted (Z.max r.sl l') (Z.min r.sh h') dc
    | None -> false))
let sites_disjoint refine line bounds a b =
 if a.reg<>b.reg || Z.equal a.count Z.zero || Z.equal b.count Z.zero then true else
 (if a.base.terms=b.base.terms then
   Z.leq (Z.add a.base.c a.count) b.base.c || Z.leq (Z.add b.base.c b.count) a.base.c else
 (* lo >= a.count or hi <= -b.count, with lo = l + dc and hi = h + dc *)
 let decided lo hi=Z.geq lo a.count || Z.leq hi (Z.neg b.count) in
 let shifted l h dc=Z.geq l (Z.sub a.count dc) || Z.leq h (Z.sub (Z.neg b.count) dc) in
 difference_decided refine line bounds b.base a.base shifted decided) || above_cut line bounds a b || above_cut line bounds b a
let site_contains refine line bounds outer inner =
 if outer.reg<>inner.reg then false else
 (if outer.base.terms=inner.base.terms then Z.leq outer.base.c inner.base.c &&
   Z.leq (Z.add inner.base.c inner.count) (Z.add outer.base.c outer.count) else
 (* lo >= 0 and hi <= outer.count - inner.count, with lo = l + dc and hi = h + dc *)
 let decided lo hi=Z.sign lo>=0 && Z.leq hi (Z.sub outer.count inner.count) in
 let shifted l h dc=Z.geq l (Z.neg dc) && Z.leq h (Z.sub (Z.sub outer.count inner.count) dc) in
 difference_decided refine line bounds inner.base outer.base shifted decided)
 && (match outer.top with
     | None -> true
     | Some top -> (try let lo,_=interval line bounds (combine line (-1) top (combine line 1 inner.base (scalar_z inner.count)))
                        in Z.sign lo>=0 with _ -> false))
let disjoint_sites line bounds a b = sites_disjoint false line bounds a b
let disjoint_sites_refined line bounds a b = sites_disjoint true line bounds a b
let contains_site line bounds outer inner = site_contains false line bounds outer inner
let contains_site_refined line bounds outer inner = site_contains true line bounds outer inner
(* Indexed allocation state for the compositional frame checker. Entries are
   grouped by register and symbolic shape (the non-constant affine terms); within
   a group sites differ only by their constant, so overlap is an interval query.
   Other groups of the same register are pruned by a sound hull test and then
   checked exactly with [disjoint_sites]. Every answer equals the former
   whole-list scan; only the search is indexed. Sequence numbers reproduce the
   former recency order wherever a fold over candidates is order sensitive. *)
module ZMap = Map.Make(struct type t=Z.t let compare=Z.compare end)
(* The entries of one size class by start (and the index's other ordered tables): an AVL tree
   (Stdlib Map's balance rule) changed in place, with the operations the index uses: [update]
   (Map.update's meaning; it returns the tree's root, and the tree given to it is not to be used
   again; [push] and [drop] are two of its cases), [fold] (increasing keys, as Map.fold), and
   [fold_range], which visits a range of keys in increasing order without allocating: the search
   of [same_group_overlapping] visits the same keys in the same order as a Map.to_seq_from scan,
   which allocates a cell per key. Every tree is changed only through the field or reference that
   holds it, which keeps the returned root; nothing else holds one. *)
module Starts = struct
  type 'a t = Empty | Node of {mutable l:'a t; k:Z.t; mutable v:'a; mutable r:'a t; mutable h:int}
  let empty = Empty
  let is_empty = function Empty -> true | Node _ -> false
  let height = function Empty -> 0 | Node {h;_} -> h
  let fix = function Node n -> let hl=height n.l and hr=height n.r in n.h <- (if hl>=hr then hl+1 else hr+1) | Empty -> ()
  (* [t]'s children are balanced trees whose heights differ by at most 3: the balanced tree with
     the same in-order keys, by the rotations of Map's [bal]. *)
  let bal t = match t with
    | Empty -> t
    | Node n ->
      let hl=height n.l and hr=height n.r in
      if hl>hr+2 then (match n.l with
        | Node ln as l ->
          if height ln.l>=height ln.r then (n.l <- ln.r; fix t; ln.r <- t; fix l; l)
          else (match ln.r with
            | Node lrn as lr -> ln.r <- lrn.l; n.l <- lrn.r; fix l; fix t; lrn.l <- l; lrn.r <- t; fix lr; lr
            | Empty -> invalid_arg "Starts.bal")
        | Empty -> invalid_arg "Starts.bal")
      else if hr>hl+2 then (match n.r with
        | Node rn as r ->
          if height rn.r>=height rn.l then (n.r <- rn.l; fix t; rn.l <- t; fix r; r)
          else (match rn.l with
            | Node rln as rl -> rn.l <- rln.r; n.r <- rln.l; fix r; fix t; rln.r <- r; rln.l <- t; fix rl; rl
            | Empty -> invalid_arg "Starts.bal")
        | Empty -> invalid_arg "Starts.bal")
      else (n.h <- (if hl>=hr then hl+1 else hr+1); t)
  (* The least node of a nonempty [t], taken out: the node and the rest of the tree. *)
  let rec take_min t = match t with
    | Node ({l=Empty;_} as n) -> t, n.r
    | Node n -> let m,l=take_min n.l in n.l <- l; m, bal t
    | Empty -> invalid_arg "Starts.take_min"
  let join l r = match l,r with
    | Empty,t | t,Empty -> t
    | _ -> (match take_min r with
      | (Node mn as m), r -> mn.l <- l; mn.r <- r; bal m
      | Empty, _ -> invalid_arg "Starts.join")
  let rec update x f t = match t with
    | Empty -> (match f None with None -> Empty | Some v -> Node{l=Empty;k=x;v;r=Empty;h=1})
    | Node n ->
      let c=Z.compare x n.k in
      if c=0 then (match f (Some n.v) with
        | None -> join n.l n.r
        | Some data -> n.v <- data; t)
      else if c<0 then (n.l <- update x f n.l; bal t)
      else (n.r <- update x f n.r; bal t)
  (* [update x (fun l -> Some (e :: Option.value ~default:[] l))] for a tree of lists. *)
  let rec push x e t = match t with
    | Empty -> Node{l=Empty;k=x;v=[e];r=Empty;h=1}
    | Node n ->
      let c=Z.compare x n.k in
      if c=0 then (n.v <- e :: n.v; t)
      else if c<0 then (n.l <- push x e n.l; bal t)
      else (n.r <- push x e n.r; bal t)
  (* [update x] taking [e] (physically) out of the list at [x], and [x] out with a list left
     empty, for a tree of lists. *)
  let rec drop x e t = match t with
    | Empty -> Empty
    | Node n ->
      let c=Z.compare x n.k in
      if c=0 then (match List.filter (fun y -> y != e) n.v with [] -> join n.l n.r | l -> n.v <- l; t)
      else if c<0 then (n.l <- drop x e n.l; bal t)
      else (n.r <- drop x e n.r; bal t)
  let rec fold f m acc = match m with
    | Empty -> acc
    | Node{l;k;v;r;_} -> fold f r (f k v (fold f l acc))
  (* [f] folded over the keys [lo <= k < hi] in increasing order. *)
  let rec fold_range lo hi f m acc = match m with
    | Empty -> acc
    | Node{l;k;v;r;_} ->
      if Z.lt k lo then fold_range lo hi f r acc
      else (let acc=fold_range lo hi f l acc in if Z.lt k hi then fold_range lo hi f r (f k v acc) else acc)
  (* [f] folded over the keys [lo <= k] (and [k <= hi] when [hi] is given) in increasing order:
     a fold over Map.to_seq_from lo, stopped at the first key above [hi]. *)
  let rec fold_from ?hi lo f m acc = match m with
    | Empty -> acc
    | Node{l;k;v;r;_} ->
      if Z.lt k lo then fold_from ?hi lo f r acc
      else (let acc=fold_from ?hi lo f l acc in
        match hi with
        | Some h when Z.gt k h -> acc
        | _ -> fold_from ?hi lo f r (f k v acc))
  let rec min_binding_opt = function
    | Empty -> None
    | Node{l=Empty;k;v;_} -> Some (k,v)
    | Node{l;_} -> min_binding_opt l
end
module ISet = Set.Make(Int)
(* [igrp]: the group of the index the entry was added to (the group of its register and shape). *)
type 'a ientry = {isite:site; ipay:'a; iseq:int; iwin:(Z.t*Z.t) option; iown:int; igrp:'a igroup}
(* Cost C1: the entries of one owner in a timed index, by measure, with the least issue and
   the greatest measure of every entry the owner was ever given. *)
and 'a iowner = {mutable oent:'a ientry list Starts.t; mutable oissue:Z.t; mutable omeas:Z.t}
(* Entries of a group are kept per size class k (2^(k-1) <= count < 2^k),
   each class ordered by start. An entry of class k that meets [tlo, thi)
   starts in (tlo - 2^k, thi), so every query visits only near neighbours in
   each class instead of everything within the group's largest length. The
   set of reported entries is unchanged. *)
and 'a igroup = {mutable cls:(int * 'a ientry list Starts.t) list;
  mutable hlo:Z.t; mutable hhi:Z.t; gterms:(string*Z.t) list; greg:string;
  (* An upper bound of the measure (a time) of every entry ever added, when each had one. *)
  mutable gtop:Z.t option; mutable gmeasured:bool;
  (* Cost C1: in an index created [~timed:true], every entry carries a window (issue,
     measure) and an owner. The owners of the group are kept per class j of their span (greatest
     measure - least issue: 2^(j-1) <= it < 2^j, class 0 when it is at most 0), ordered by least
     issue. An owner of class j with an entry whose measure exceeds [lo] has its least issue after
     [lo - 2^j]. *)
  owners:(int,'a iowner) Hashtbl.t; mutable obycls:(int * ISet.t Starts.t) list;
  (* Cost C2: entries taken out of [cls] by [index_expire]; still part of [group_entries]. *)
  mutable expired:'a ientry list}
(* [byreg]: the groups of each register, the most recently created first. *)
type 'a index = {groups:(string*(string*Z.t) list,'a igroup) Hashtbl.t;
  byreg:(string,'a igroup list) Hashtbl.t; mutable seq:int; timed:bool}
let index_create ?(timed=false) () = {groups=Hashtbl.create 8;byreg=Hashtbl.create 4;seq=0;timed}
let index_group ix s =
  let key=(s.reg,s.base.terms) in
  match Hashtbl.find_opt ix.groups key with
  | Some g->g
  | None->
    let g={cls=[];hlo=s.base.c;hhi=Z.add s.base.c s.count;gterms=s.base.terms;greg=s.reg;gtop=None;gmeasured=true;
      owners=Hashtbl.create 1;obycls=[];expired=[]} in
    Hashtbl.add ix.groups key g;
    Hashtbl.replace ix.byreg s.reg (g::Option.value ~default:[] (Hashtbl.find_opt ix.byreg s.reg)); g
(* Entry [e] put in (or taken out of) the tree of class [k] at start [x]. The class changed moves
   to the front of [cls] (a class left empty is dropped); when it is already in front and its tree
   keeps its root, the list stays as it is. *)
let class_change g k x e push =
  let m0=match g.cls with (k0,m0)::_ when k0=k -> m0 | _ -> Option.value ~default:Starts.empty (List.assoc_opt k g.cls) in
  let m=if push then Starts.push x e m0 else Starts.drop x e m0 in
  match g.cls with
  | (k0,_)::rest when k0=k -> if Starts.is_empty m then g.cls<-rest else if m!=m0 then g.cls<-(k,m)::rest
  | _ -> g.cls<-(if Starts.is_empty m then List.remove_assoc k g.cls else (k,m)::List.remove_assoc k g.cls)
let span_class issue m = let d=Z.sub m issue in if Z.sign d<=0 then 0 else Z.numbits d
let owner_place g id o add =
  let k=span_class o.oissue o.omeas in
  let m=Starts.update o.oissue (fun l->let l=Option.value ~default:ISet.empty l in
      let l=if add then ISet.add id l else ISet.remove id l in if ISet.is_empty l then None else Some l)
    (Option.value ~default:Starts.empty (List.assoc_opt k g.obycls)) in
  g.obycls<-(if Starts.is_empty m then List.remove_assoc k g.obycls else (k,m)::List.remove_assoc k g.obycls)
let rec index_add_seq ?measure ?issue ?owner ix s p seq = ignore (index_add_entry ?measure ?issue ?owner ix s p seq)
and index_add_entry ?measure ?issue ?(owner=0) ix s p seq =
  if Z.sign s.count<=0 then None else (
    let iwin=match issue,measure with Some i,Some m when ix.timed -> Some (i,m) | _ -> None in
    let g=index_group ix s in
    let e={isite=s;ipay=p;iseq=seq;iwin;iown=owner;igrp=g} in
    (match measure with
     | Some m when g.gmeasured -> (match g.gtop with Some x when Z.geq x m -> () | _ -> g.gtop<-Some m)
     | _ -> g.gmeasured<-false; g.gtop<-None);
    (match iwin with
     | None -> ()
     | Some (i,m) ->
       let o=match Hashtbl.find_opt g.owners owner with
         | Some o ->
           if Z.lt i o.oissue || Z.gt m o.omeas then (
             owner_place g owner o false;
             o.oissue<-Z.min o.oissue i; o.omeas<-Z.max o.omeas m;
             owner_place g owner o true); o
         | None ->
           let o={oent=Starts.empty;oissue=i;omeas=m} in
           Hashtbl.add g.owners owner o; owner_place g owner o true; o in
       o.oent<-Starts.push m e o.oent);
    g.hlo<-Z.min g.hlo s.base.c; g.hhi<-Z.max g.hhi (Z.add s.base.c s.count);
    class_change g (Z.numbits s.count) s.base.c e true;
    Some e)
let index_add ?measure ?issue ?owner ix s p = ix.seq<-ix.seq+1; index_add_seq ?measure ?issue ?owner ix s p ix.seq
let index_add_get ?measure ?issue ?owner ix s p = ix.seq<-ix.seq+1; index_add_entry ?measure ?issue ?owner ix s p ix.seq
(* [index_remove ix e] and [index_expire ix e] take an entry [e] of [ix]: [e.igrp] is the group of
   [ix] that holds it. *)
let index_remove ix e =
    let g=e.igrp in
    (match e.iwin,Hashtbl.find_opt g.owners e.iown with
     | Some (_,m),Some o -> o.oent<-Starts.drop m e o.oent
     | _ -> ());
    class_change g (Z.numbits e.isite.count) e.isite.base.c e false
(* Cost C2: [index_expire] takes an entry out of the per-start search ([cls], read by the
   same-shape path and the constant-by-constant path) and keeps it in [group_entries]. Only for an
   index whose every query is made at a time [t] by a caller that drops, by a first test with no
   effect, every entry whose measure is at most [t], and only for entries whose measure is at most
   the time of every later query. *)
let index_expire ix e =
    let g=e.igrp in
    class_change g (Z.numbits e.isite.count) e.isite.base.c e false;
    g.expired<-e::g.expired
let group_entries g = List.fold_left(fun acc (_,m)->Starts.fold(fun _ l acc->List.rev_append l acc) m acc) g.expired g.cls
let index_all ix = Hashtbl.fold(fun _ g acc->List.rev_append (group_entries g) acc) ix.groups []
let same_group_overlapping g t =
  let tlo=t.base.c and thi=Z.add t.base.c t.count in
  (* The entries met, each put in front as it is visited. *)
  let rec keep acc = function
    | [] -> acc
    | e::l -> keep (if Z.lt tlo (Z.add e.isite.base.c e.isite.count) then e::acc else acc) l in
  let visit _ l acc = keep acc l in
  List.fold_left (fun acc (k,m)->Starts.fold_range (Z.sub tlo (Z.shift_left Z.one k)) thi visit m acc) [] g.cls
(* [above]: the caller uses only entries whose measure exceeds this time. A group whose every
   entry was added with a measure at most that time holds none of them: its entries are not
   reported (the hull test still runs, as before).
   A group of another symbolic shape is scanned by constants: [disjoint_sites t e] for an entry e
   of the group is the box test on (shape interval) + (e.c - t.c), with the shape interval of the
   group against the target computed once (the one the hull test has just used), and the cut test
   only where a site has a cut. The entries reported, and their order, are those of the former
   filter over [group_entries]. *)
(* Cost C1: [window] (lo, hi, skip), for an index created [~timed:true] whose entries were all
   added by [index_add] with an issue, a measure and an owner. The caller drops, by tests that come
   before any other and have no effect, every entry whose measure is at most [lo], (when [hi] is
   given) whose issue exceeds [hi], or (when [skip] is given) whose owner is [skip]. In a group of
   another symbolic shape that takes the constant-by-constant path below, the search then visits
   only the entries with a measure above [lo] of the owners other than [skip] whose least issue is
   after [lo - 2^j] (j the owner's span class) and by [hi]: that is every entry the caller keeps.
   Sequence numbers are distinct (index_add), so the reported order, by sequence number, is that of
   the full search, and the entries that reach the caller's later tests, in their order, are the
   same. The same-shape path and the path for large constants are unchanged. *)
let small_constant z = Z.numbits z <= 500000
let index_overlapping ?above ?window line bounds ix t =
  if Z.sign t.count=0 then [] else
  let groups=Option.value ~default:[] (Hashtbl.find_opt ix.byreg t.reg) in
  let search g=
    let unused=match above,g.gtop with Some time,Some top -> g.gmeasured && Z.leq top time | _ -> false in
    if g.gterms==t.base.terms || g.gterms=t.base.terms then (if unused then [] else same_group_overlapping g t)
    else (
      let hull={reg=g.greg;base={c=g.hlo;terms=g.gterms};count=Z.sub g.hhi g.hlo;top=None} in
      (* constants far below the evaluation limit: no difference of two of them reaches it *)
      let small=small_constant g.hlo && small_constant g.hhi && small_constant t.base.c in
      if disjoint_sites line bounds t hull then []
      else if not small then List.filter(fun e->not(disjoint_sites line bounds t e.isite)) (group_entries g)
      else if unused then []
      else (
        let l,h=shape_interval line bounds {c=Z.zero;terms=g.gterms} {c=Z.zero;terms=t.base.terms} in
        let lo_need=Z.add t.base.c t.count in
        (* the two bounds of the test below with the shape interval moved to the target's side once:
           l + s.c >= lo_need is s.c >= lo_need - l, and h + s.c + s.count <= t.c is
           s.c + s.count <= t.c - h (l and h can be far larger than the constants of the entries) *)
        let below=Z.sub lo_need l and from=Z.sub t.base.c h in
        let keep acc e =
          let s=e.isite in
          (* disjoint: lo >= t.count or hi <= -s.count, with lo = l + s.c - t.c and hi = h + s.c - t.c *)
          if Z.geq s.base.c below || Z.leq (Z.add s.base.c s.count) from then acc
          else if t.top=None && s.top=None then e::acc
          else if above_cut line bounds t s || above_cut line bounds s t then acc else e::acc in
        match window with
        | Some (lo,hi,skip) when ix.timed ->
          let entries acc id =
            if skip=Some id then acc else
            let o=Hashtbl.find g.owners id in
            if Z.leq o.omeas lo then acc else
            Starts.fold_from (Z.succ lo) (fun _ es acc->List.fold_left keep acc es) o.oent acc in
          List.fold_left(fun acc (j,m)->
            Starts.fold_from ?hi (Z.succ (Z.sub lo (Z.shift_left Z.one j))) (fun _ ids acc->ISet.fold (fun id acc->entries acc id) ids acc) m acc) [] g.obycls
        | _ -> List.fold_left(fun acc (_,m)->Starts.fold(fun _ es acc->List.fold_left keep acc es) m acc) [] g.cls)) in
  (* A register's groups searched in order and their hits concatenated (one group's hits as they
     are). *)
  let hits=match groups with [g] -> search g | _ -> List.concat_map search groups in
  (* Hits by decreasing sequence number, equal numbers in the order found (a stable sort); a list
     already in that order, as most are, is the sort's own result and is not sorted again. *)
  let rec ordered = function
    | a::(b::_ as rest) -> a.iseq>=b.iseq && ordered rest
    | _ -> true in
  if ordered hits then hits else List.sort(fun a b->compare b.iseq a.iseq) hits
(* Retired private identities are only ever added and asked whether a target
   intersects any of them. Each (register, symbolic shape) group keeps the exact
   union of its constant intervals as merged disjoint intervals, so a same-group
   query is one ordered lookup. Other groups of the register use the same sound
   hull test and then [disjoint_sites] per merged interval, which is exact
   because a merged interval is precisely the union of the entries it replaces. *)
type rgroup = {mutable ivs:Z.t ZMap.t; mutable rlo:Z.t; mutable rhi:Z.t; rterms:(string*Z.t) list; rreg:string}
type rindex = {rgroups:(string*(string*Z.t) list,rgroup) Hashtbl.t; rbyreg:(string,rgroup list) Hashtbl.t;
  mutable rcuts:site list}
let rindex_create () = {rgroups=Hashtbl.create 8; rbyreg=Hashtbl.create 4; rcuts=[]}
let rindex_add ix s =
  if s.top<>None then (if Z.sign s.count>0 then ix.rcuts<-s :: ix.rcuts) else
  if Z.sign s.count>0 then (
    let key=(s.reg,s.base.terms) in
    let g=match Hashtbl.find_opt ix.rgroups key with
      | Some g->g
      | None->let g={ivs=ZMap.empty;rlo=s.base.c;rhi=Z.add s.base.c s.count;rterms=s.base.terms;rreg=s.reg} in
        Hashtbl.add ix.rgroups key g;
        Hashtbl.replace ix.rbyreg s.reg (g::Option.value ~default:[] (Hashtbl.find_opt ix.rbyreg s.reg)); g in
    let lo=ref s.base.c and hi=ref (Z.add s.base.c s.count) in
    (match ZMap.find_last_opt (fun k->Z.leq k !lo) g.ivs with
     | Some (a,b) when Z.geq b !lo -> g.ivs<-ZMap.remove a g.ivs; lo:=a; hi:=Z.max !hi b
     | _->());
    let rec absorb () = match ZMap.find_first_opt (fun k->Z.geq k !lo) g.ivs with
      | Some (a,b) when Z.leq a !hi -> g.ivs<-ZMap.remove a g.ivs; hi:=Z.max !hi b; absorb ()
      | _->() in
    absorb ();
    g.ivs<-ZMap.add !lo !hi g.ivs;
    g.rlo<-Z.min g.rlo !lo; g.rhi<-Z.max g.rhi !hi)
let rindex_overlaps ?(disjoint=disjoint_sites) line bounds ix t =
  Z.sign t.count>0 &&
  let groups=Option.value ~default:[] (Hashtbl.find_opt ix.rbyreg t.reg) in
  List.exists (fun g->
    if g.rterms=t.base.terms then (
      let tlo=t.base.c and thi=Z.add t.base.c t.count in
      match ZMap.find_last_opt (fun k->Z.lt k thi) g.ivs with
      | Some (_,b) -> Z.gt b tlo
      | None -> false)
    else (
      let hull={reg=g.rreg;base={c=g.rlo;terms=g.rterms};count=Z.sub g.rhi g.rlo;top=None} in
      not (disjoint line bounds t hull) &&
      ZMap.exists (fun a b->not (disjoint line bounds t {reg=g.rreg;base={c=a;terms=g.rterms};count=Z.sub b a;top=None})) g.ivs)) groups
  || List.exists (fun s -> not (disjoint line bounds t s)) ix.rcuts
(* Pieces of used sites with their use windows: split every group at all use
   endpoints, give each elementary piece the hull of the windows covering it,
   and join neighbouring pieces only when their windows are equal. *)
let absorb_owner=ref 0
let window_sites uses =
 (* One hash per use: a group's list is extended in place ([Hashtbl.add] for a new group puts it
    where [Hashtbl.replace] did, and the groups are folded in the same order). *)
 let groups=Hashtbl.create 8 in
 List.iter(fun (s,t0,t1)->if Z.sign s.count>0 then (
   let key=s.reg,s.base.terms and r=(s.base.c,Z.add s.base.c s.count,t0,t1) in
   match Hashtbl.find_opt groups key with
   | Some l -> l:=r:: !l
   | None -> Hashtbl.add groups key (ref [r])))uses;
 Hashtbl.fold(fun (reg,terms) recs acc->
   let recs= !recs in
   let points=Array.of_list (List.sort_uniq Z.compare (List.fold_left(fun ps (a,b,_,_)->a::b::ps) [] recs)) in
   let n=Array.length points in
   (* Piece i's window: the least first time ([lf]) and greatest last time ([ll]) of the uses
      covering it, when [covered]. *)
   let covered=Array.make (max 0 (n-1)) false and lf=Array.make (max 0 (n-1)) Z.zero and ll=Array.make (max 0 (n-1)) Z.zero in
   let find x=let rec go l h=if l>=h then l else let m=(l+h)/2 in if Z.lt points.(m) x then go (m+1) h else go l m in go 0 n in
   List.iter(fun (a,b,t0,t1)->
     for i=find a to find b-1 do
       if covered.(i) then (lf.(i)<-Z.min lf.(i) t0; ll.(i)<-Z.max ll.(i) t1)
       else (covered.(i)<-true; lf.(i)<-t0; ll.(i)<-t1)
     done)recs;
   let pieces=ref [] in
   for i=0 to n-2 do if covered.(i) then (
     let f=lf.(i) and l=ll.(i) in
     match !pieces with
       | (a,b,f2,l2)::rest when Z.equal b points.(i) && Z.equal f f2 && Z.equal l l2->pieces:=(a,points.(i+1),f,l)::rest
       | _->pieces:=(points.(i),points.(i+1),f,l)::!pieces)
   done;
   List.rev_append (List.map(fun (a,b,f,l)->({reg;base={c=a;terms};count=Z.sub b a;top=None},f,l)) !pieces) acc)groups []
(* Protocol findings counted per walked frame: 0 two-qubit gate statements without a route
   ([check_frame]), 1 record bits written again ([check_records], and a loop's trips), 2 record
   bits read after a later statement, child or loop trip has written them again
   ([check_records]; across a loop's trips [pf_repeat_rewrites]). A frame's counts ride in
   three more cells of its summary's opcode counts, so they compose as those do: a child's are
   added, a loop's are its body's times its trips, alternatives give the larger.
   [pf_first]: the least line a counted finding was met at, in any walked frame. *)
let pf_frame=[|Z.zero;Z.zero;Z.zero|]
let pf_first=[|0;0;0|]
(* The loops being walked, innermost first: a loop's internal symbol and its binder as the listing
   writes it, for the report's `first` item only. [walk] drops a frame's loops when the frame
   ends, so the list is as long as the loops around the frame being walked, and nothing is kept
   per walked loop. *)
let pf_loops : (string * string) list ref = ref []
let pf_bind symbol binder = pf_loops:=(symbol,binder):: !pf_loops
(* A symbol of a site as the listing names it: a parametric walk's formal, a live loop's binder. *)
let pf_symbol_text v =
  if is_param v then (match String.rindex_opt v '#' with Some i -> String.sub v (i+1) (String.length v-i-1) | None -> v)
  else match List.assoc_opt (match String.index_opt v '%' with Some i -> String.sub v 0 i | None -> v) !pf_loops with
    | Some b -> String.trim b
    | None -> v
let pf_affine_text (a:affine) =
  let term (v,k)=if Z.equal k Z.one then pf_symbol_text v else Z.to_string k^"*"^pf_symbol_text v in
  match List.map term a.terms with
  | [] -> Z.to_string a.c
  | ts -> String.concat " + " (if Z.sign a.c=0 then ts else ts @ [Z.to_string a.c])
(* A site in the listing's operand syntax: reg[lo], or reg[lo:hi] with hi the last cell. *)
let pf_site_text (s:site) =
  if Z.leq s.count Z.one then Printf.sprintf "%s[%s]" s.reg (pf_affine_text s.base)
  else Printf.sprintf "%s[%s:%s]" s.reg (pf_affine_text s.base) (pf_affine_text {s.base with c=Z.add s.base.c (Z.pred s.count)})
(* Cells as the report's `first` item gives them: registers, addresses, extent. Rendered where the
   cells are found, while the loops around them are being walked. *)
let pf_cells_text (l:site list) =
  if l=[] then None else
  Some (String.concat ", " (List.sort_uniq compare (List.map (fun (x:site)->x.reg) l)),
        String.concat ", " (List.map pf_site_text l),
        List.fold_left (fun n (x:site)->Z.add n x.count) Z.zero l)
(* The report's `first` item of a per-frame finding: the cells of the finding that gave [pf_first]
   its line (a gate's operands; the cells written again), as the frame that counted it holds them. *)
let pf_first_cells : (string * string * Z.t) option array=[|None;None;None|]
(* `record_rewritten_before_read`: the pairs of a read and producers of another address shape that
   were neither shown apart nor taken as apart under an obligation, in every frame walked (an
   attempt that is abandoned counts too, and nothing is multiplied by trips or calls). *)
let pf_uncompared=ref 0
(* The rule of record order (the default; `--no-record-order` leaves the count alone). A read must see the last
   value written before it in the order the program is written in. Where
   `record_rewritten_before_read` counts in a frame, the frame is refused (RECORD_REWRITTEN).
   Where it counts across a loop's trips, or a loop's ports of two address shapes cannot be
   compared, the loop is cut in two, down to single trips, which the frame then compares as it
   does written-out statements (more than 4096 trips: refused, LOOP_RECORD_REWRITTEN). Where a
   frame cannot compare cells of two address shapes that differ in a loop index, the loops that
   own the indices are asked to partition, as for allocation identities (Fix G); with none to
   ask the frame is refused. With `--no-record-order` the count is only reported. *)
let record_order=ref true
(* Two sites of one register are apart whatever their symbols' values when no address
   difference that lets them meet has the right residue: the producer starts Y = d.c + (terms)
   cells after the read, with d = w.base - r.base ([combine k a b] is a + k*b), and the two meet
   iff -wn < Y < rn; Y is d.c modulo g, the gcd of the terms' coefficients (cells of one parity
   against cells of the other, for one). Sites of one address shape have no terms in the
   difference: not decided here. *)
let apart_by_residue (r:site) (w:site) =
  r.reg<>w.reg ||
  (let d=combine 0 (-1) w.base r.base in
   let g=List.fold_left (fun g (_,k)->Z.gcd g (Z.abs k)) Z.zero d.terms in
   Z.sign g>0 && (
     let lo=Z.succ (Z.neg w.count) in
     (* the least value from 1 - wn on that is d.c modulo g *)
     Z.geq (Z.add lo (Z.erem (Z.sub d.c lo) g)) r.count))
let pf_first_at slot line sites =
  if line>0 && (pf_first.(slot)=0 || line<pf_first.(slot) || (line=pf_first.(slot) && pf_first_cells.(slot)=None)) then (
    pf_first.(slot)<-line; pf_first_cells.(slot)<-pf_cells_text sites)
(* FORMALRV_VM_FINDINGS_TRACE (diagnostics): per finding and line, in how many walked frames. *)
let pf_lines : (int * int * string, Z.t) Hashtbl.t = Hashtbl.create 16
let pf_tracing=Sys.getenv_opt "FORMALRV_VM_FINDINGS_TRACE"<>None
let pf_found ?(reg="") ?(sites=[]) slot line n =
  if Z.sign n>0 then (
    if pf_tracing then Hashtbl.replace pf_lines (slot,line,reg) (Z.succ (Option.value ~default:Z.zero (Hashtbl.find_opt pf_lines (slot,line,reg))));
    pf_frame.(slot)<-Z.add pf_frame.(slot) n;
    pf_first_at slot line sites)
let check_frame ?(defer_overlap=fun _ _ -> false) bounds actions =
 let live=index_create () and retired=rindex_create () and busy=index_create ~timed:true ()
 and inputs=ref [] and private_names=ref [] and consumed=ref [] and uses=ref [] in
 (* Protocol finding `gate_without_route` (report only). The rule is C4's of the staged compiler
    (Sysc_check.syscalls), read on the frame's own statements in this checker's event order: a
    route statement is live from its start; a later route statement that names one of its qubits,
    an allocation or release of one, or a child (call, loop, guard, case) that uses one ends it. A
    two-qubit gate statement is counted when no live route that has completed by the gate's start
    holds every operand (box containment; a comparison that fails counts the gate). Differences
    from C4: C4 reads source order and ends every route at a call, loop, guard or case; it exempts
    the gates of a `local-rounds` round helper, which the VM cannot tell. *)
 pf_frame.(0)<-Z.zero;
 let has_gate=List.exists (fun a->a.akind=2) actions in
 let routes=index_create () and route_live:(int,site list*Z.t*int ientry list) Hashtbl.t=Hashtbl.create 8
 and route_seq=ref 0 and route_blind=ref false in
 (* Whether a route's sites hold a gate operand. [sites] is a route's merged list: by register,
    then shape, then start, the ranges of one register and shape apart. Where all of a register's
    sites have one shape and the operand has it too, only the last range starting at or before the
    operand can hold it, and the comparison with any range of that register is of constants (it
    cannot refuse); the ranges of other registers answer no. So that one comparison is the answer
    of the scan of the whole list. In every other case the list is scanned as before. [route_one]:
    per live route and register, its one shape and its ranges in order, or nothing. *)
 let route_one:(int,(string*((string*Z.t) list*site array) option) list) Hashtbl.t=Hashtbl.create 8 in
 let route_shapes sites =
   let t=Hashtbl.create 4 and order=ref [] in
   List.iter (fun (s:site) -> match Hashtbl.find_opt t s.reg with
     | None -> order:=s.reg:: !order; Hashtbl.replace t s.reg (Some (s.base.terms,ref [s]))
     | Some (Some (terms,l)) when terms=s.base.terms -> l:=s:: !l
     | Some _ -> Hashtbl.replace t s.reg None) sites;
   List.map (fun reg -> reg,(match Hashtbl.find t reg with
     | Some (terms,l) -> Some (terms,Array.of_list (List.rev !l))
     | None -> None)) !order in
 let route_holds line id sites (q:site) =
   match (match Hashtbl.find_opt route_one id with Some l -> List.assoc_opt q.reg l | None -> None) with
   | Some (Some (terms,ranges)) when terms=q.base.terms ->
     let rec last l h = if l>=h then l else
       let m=(l+h)/2 in if Z.leq ranges.(m).base.c q.base.c then last (m+1) h else last l m in
     let i=last 0 (Array.length ranges)-1 in
     i>=0 && contains_site line bounds ranges.(i) q
   | _ -> List.exists (fun s->contains_site line bounds s q) sites in
 let route_end line s =
   if Hashtbl.length route_live>0 then List.iter (fun e->match Hashtbl.find_opt route_live e.ipay with
     | Some (_,_,es) -> List.iter (index_remove routes) es; Hashtbl.remove route_live e.ipay; Hashtbl.remove route_one e.ipay
     | None -> ()) (index_overlapping line bounds routes s) in
 let route_step line time a =
   if a.owner<>0 then List.iter (route_end line) (a.borrow @ a.take)
   else (
     List.iter (route_end line) (a.allocate @ a.release);
     if a.akind=1 then (
       List.iter (route_end line) a.borrow;
       incr route_seq;
       let sites=merge_sites line a.borrow in
       Hashtbl.replace route_live !route_seq (sites,a.until,List.filter_map (fun s->index_add_get routes s !route_seq) sites);
       Hashtbl.replace route_one !route_seq (route_shapes sites))
     else if a.akind=2 then (
       let held=(not !route_blind) && (match a.borrow with
         | [] -> true
         | q::_ -> List.exists (fun e->match Hashtbl.find_opt route_live e.ipay with
             | Some (sites,ready,_) -> Z.leq ready time
               && List.for_all (fun q->route_holds line e.ipay sites q) a.borrow
             | None -> false) (index_overlapping line bounds routes q)) in
       if not held then pf_found ~sites:a.borrow 0 line Z.one)) in
 let route_note line time a =
   try route_step line time a with
   | Time_limit _ as e -> raise e
   | _ -> route_blind:=true; if a.owner=0 && a.akind=2 then pf_found ~sites:a.borrow 0 line Z.one in
 (* Cost C2: busy reservations by their end; event times never decrease, so one that has ended by
    an event's time has ended for every later query. *)
 let busy_due=ref Starts.empty in
 (* Live entries carry readiness and whether ownership is borrowed. *)
 let live_overlapping line target = index_overlapping line bounds live target in
 let add_live site ready borrowed =
   if not borrowed then index_add ~measure:ready live site (ready,false) else (
     (* A large code first touches its data through thousands of singleton
        operands. Coalesce adjacent borrowed intervals with the SAME readiness;
        otherwise each later gate scans thousands of equivalent entries.
        This is exact interval union. Private ownership and busy reservations
        remain distinct, and no missing qubit or earlier readiness is invented. *)
     let rec absorb site =
       if Z.sign site.count=0 then site else
       match Hashtbl.find_opt live.groups (site.reg,site.base.terms) with
       | None->site
       | Some g->
         let near={site with base={site.base with c=Z.pred site.base.c};count=Z.add site.count (Z.of_int 2)} in
         let matching=List.filter(fun e->let r,b=e.ipay in b && Z.equal r ready) (same_group_overlapping g near) in
         if matching=[] then site else (
           List.iter(index_remove live) matching;
           match merge_sites 0 (site::List.map(fun e->e.isite) matching) with
           | [merged]->absorb merged
           | _->fail 0 "INTERNAL" "borrowed coalescing produced a disconnected union") in
     index_add ~measure:ready live (absorb site) (ready,true)) in
 (* [found]: the live entries that meet [target] (a search of [live] for it, made after the last
    change to [live]). *)
 let remove_exact line target found =
   List.iter(fun e->
     let s=e.isite and payload=e.ipay in
     if target.reg=s.reg && target.base.terms=s.base.terms then (
       index_remove live e;
       let a=s.base.c and b=Z.add s.base.c s.count and c=target.base.c and d=Z.add target.base.c target.count in
       if Z.lt a c then index_add_seq ~measure:(fst payload) live {s with count=Z.sub c a} payload e.iseq;
       if Z.lt d b then index_add_seq ~measure:(fst payload) live {s with base={s.base with c=d};count=Z.sub b d} payload e.iseq)
     else fail line "SYMBOLIC_OWNERSHIP" "release needs an exact affine interval partition")
     found in
 let cover ?(owner=0) line time target =
   let compatible=live_overlapping line target in
   let missing = if compatible<>[] && List.for_all(fun e->snd e.ipay)compatible &&
       not(List.exists(fun e->contains_site line bounds e.isite target)compatible) then
     (* Two translated borrowed views may overlap for some loop values. Requiring
        their union is safe; unlike returned allocations, this grants no storage. *)
     [target] else List.fold_left(fun missing e->let s=e.isite in List.concat_map(fun t->
     if disjoint_sites line bounds s t then [t]
     else if contains_site line bounds s t then []
     else if s.base.terms=t.base.terms then (
       let a=t.base.c and b=Z.add t.base.c t.count and c=s.base.c and d=Z.add s.base.c s.count in
       (if Z.lt a c then [{t with count=Z.sub c a}] else []) @
       (if Z.lt d b then [{t with base={t.base with c=d};count=Z.sub b d}] else []))
     else if snd e.ipay then [t]
     else if disjoint_sites_refined line bounds s t then [t]
     else if contains_site_refined line bounds s t then []
     else if defer_overlap s t then [t]
     else fail line "SYMBOLIC_OWNERSHIP" "partially overlapping affine allocation ranges")missing)
     [target] compatible in
   List.iter(fun t->
     if rindex_overlaps line bounds retired t && rindex_overlaps ~disjoint:disjoint_sites_refined line bounds retired t then
       fail line "USE_AFTER_RELEASE" "operand intersects a retired private allocation";
     inputs:=t::!inputs;add_live t Z.zero true)missing;
   List.iter(fun (site,u)->if Z.gt u time then (
     if Sys.getenv_opt "V44_TRACE"=Some "1" then Printf.eprintf "BUSY %s[%s+%s] until %s; wanted %s[%s+%s] at %s
%!" site.reg (String.concat "+" (List.map (fun (v,k)->Z.to_string k^"*"^v) site.base.terms)) (Z.to_string site.base.c)
       (Z.to_string u) target.reg (String.concat "+" (List.map (fun (v,k)->Z.to_string k^"*"^v) target.base.terms)) (Z.to_string target.base.c) (Z.to_string time);
     fail line "QUBIT_BUSY" (Printf.sprintf "operand is reserved until %s ns" (Z.to_string u))))
     (List.filter_map(fun e->let u,o=e.ipay in
        if (o<>0 && o=owner) || not (Z.gt u time) || disjoint_sites_refined line bounds e.isite target
           || defer_overlap e.isite target then None else Some (e.isite,u))
       (index_overlapping ~above:time ~window:(time,None,if owner<>0 then Some owner else None) line bounds busy target));
   (* The live entries not ready at [time], from [compatible]: since it was read, this cover has
      only added (and coalesced) borrowed entries ready at 0, which this test never reports, and a
      search sorts its hits by sequence number, so the entries reported, and their order, are those
      of a second search of [live] (the groups of other shapes, the only ones a search can refuse
      on, are unchanged and were searched for [compatible]). *)
   List.iter(fun e->let ready,_=e.ipay in if Z.gt ready time && not (disjoint_sites_refined line bounds e.isite target)
       && not (defer_overlap e.isite target) then
     fail line "QUBIT_BUSY" (Printf.sprintf "operand is reserved until %s ns" (Z.to_string ready)))
     compatible in
 let events=List.concat_map(fun a->
   [a.at_time,a.rank,false,a] @ (if a.private_frame=[] && a.give=[] && a.take=[] then [] else [a.until,a.rank,true,a]))actions
   |> List.sort(fun(t,r,finish,a)(u,s,finish',b)->let c=Z.compare t u in if c<>0 then c else
     let c=compare r s in if c<>0 then c else
     (* Same instant, same line: the earlier-absorbed action (an earlier trip) first. *)
     let c=if a.owner<>0 && b.owner<>0 then compare a.owner b.owner else 0 in if c<>0 then c else
     compare finish finish') in
 List.iter(fun(time,_,finish,a)->
   time_probe "check_frame";
   let rec expire () = match Starts.min_binding_opt !busy_due with
     | Some (u,es) when Z.leq u time -> busy_due:=Starts.update u (fun _->None) !busy_due; List.iter (index_expire busy) es; expire ()
     | _ -> () in
   expire ();
   let line=a.at_line in
   (* Expired busy reservations are ignored by the [until > time] test; event
      times never decrease, so an expired entry can never become active again. *)
   let free s =
     cover line time s;
     let touched=live_overlapping line s in
     if List.exists(fun e->snd e.ipay)touched then (
       if List.exists(fun e->not(snd e.ipay))touched then fail line "SYMBOLIC_OWNERSHIP" "release mixes owned and borrowed allocations";
       consumed:=s::!consumed);
     (* [live] has not changed since [touched] was found. *)
     remove_exact line s touched;rindex_add retired s in
   if finish then (
     (* Step W3: the action's own entries, by identity. *)
     List.iter(fun s->
       List.iter (fun e -> if e.isite == s then index_remove live e) (live_overlapping line s);
       rindex_add retired s)a.private_frame;
     List.iter(fun s->add_live s time false)a.give;
     List.iter free a.take)
   else (
     List.iter(fun s->cover ~owner:a.owner line time s;uses:=(s,Z.sub time a.aslack,Z.max time a.until)::!uses)a.borrow;
     List.iter(fun s->
       if s.reg<>"ancilla" then fail line "ALLOCATION_SHAPE" "private allocation must be ancilla";
       if List.exists (fun e->not (disjoint_sites_refined line bounds e.isite s)) (live_overlapping line s) then (
         if Sys.getenv_opt "V44_TRACE"=Some "3" then (
           let show (x:site)=Printf.sprintf "%s[%s+%s](%s)" x.reg (String.concat "+" (List.map (fun (v,k)->Z.to_string k^"*"^v) x.base.terms)) (Z.to_string x.base.c) (Z.to_string x.count) in
           Printf.eprintf "DOUBLE line %d owner %d at %s until %s: %s overlaps %s
%!" line a.owner (Z.to_string time) (Z.to_string a.until) (show s)
             (String.concat " ; " (List.map (fun e->show e.isite^(if snd e.ipay then " borrowed" else " owned")^" ready "^Z.to_string (fst e.ipay)^" seq "^string_of_int e.iseq) (live_overlapping line s))));
         fail line "DOUBLE_ALLOCATION" "private allocation overlaps a live input or frame");
       if rindex_overlaps line bounds retired s && rindex_overlaps ~disjoint:disjoint_sites_refined line bounds retired s then (
         if Sys.getenv_opt "V44_TRACE"=Some "3" then (
           let show (x:site)=Printf.sprintf "%s[%s+%s](%s)" x.reg (String.concat "+" (List.map (fun (v,k)->Z.to_string k^"*"^v) x.base.terms)) (Z.to_string x.base.c) (Z.to_string x.count) in
           Printf.eprintf "SSA line %d owner %d at %s: %s; bounds %s; retired groups:%s
%!" line a.owner (Z.to_string time) (show s)
             (String.concat "," (List.map (fun (v,(l,h))->Printf.sprintf "%s=%d..%d" v l h) bounds))
             (String.concat "" (List.concat_map (fun g->
               ZMap.fold (fun a b acc->Printf.sprintf " [%s %s+(%s..%s)]" g.rreg (String.concat "+" (List.map (fun (v,k)->Z.to_string k^"*"^v) g.rterms)) (Z.to_string a) (Z.to_string b)::acc) g.ivs [])
               (Option.value ~default:[] (Hashtbl.find_opt retired.rbyreg s.reg)))));
         fail line "SSA_REALLOCATION" "retired allocation identity reused");
       ())(a.allocate @ a.private_frame);
     (* Step W3: checked above against other actions only; now reserved together. *)
     List.iter(fun s->private_names:=s::!private_names;add_live s a.until false)(a.allocate @ a.private_frame);
     List.iter free a.release;
     List.iter(fun s->if Z.gt a.until time then (
       match index_add_get ~measure:a.until ~issue:time ~owner:a.owner busy s (a.until,a.owner) with
       | Some e -> busy_due:=Starts.push a.until e !busy_due
       | None -> ()))a.borrow;
     if has_gate then route_note line time a)
 )events;
 let borrowed=merge_sites 0 !inputs in
 let inix=index_create () in List.iter(fun s->index_add inix s ())borrowed;
 let inside s=List.exists(fun e->contains_site 0 bounds e.isite s)(index_overlapping 0 bounds inix s) in
 let windows=window_sites (List.filter(fun (s,_,_)->inside s)!uses) in
 let union=merge_sites 0 (List.map(fun (s,_,_)->s)windows) in
 let unwindowed=List.filter(fun b->not(List.exists(fun u->contains_site 0 bounds u b)union))borrowed in
 {borrowed;
  returned=merge_sites 0 (List.filter_map(fun e->if snd e.ipay then None else Some e.isite)(index_all live));
  consumed=merge_sites 0 !consumed;
  private_names=merge_sites 0 !private_names;windows;unwindowed;
  rreads=[];rraw=[];rwrites=[];rdecodes=[];fw=[];pf=pf_none}

(* v42: record timing.  Events of one frame: kind 0 a read, 1 a decode's read,
   2 a write (time = completion), 3 a decode (time = completion).  [rissue] is
   when a write or decode is issued (a callee's: its call's start); for a read it
   equals [rtime]. *)
(* [rtime], [rlast] and [rissue] are on the frame's laid clock, on which its statements keep their order.
   [rslack]: how much earlier than laid the statement may really run, seen from outside the frame (a moved
   base is laid at its upper bound); what leaves the frame is widened by it. *)
type rec_event={rtime:Z.t;rlast:Z.t;rissue:Z.t;rowner:int;rkind:int;rsite:site;rline:int;rslack:Z.t;
  (* rule U1's place of the event in the listing's order: [rowner], except for the regions of one
     loop whose period is charged, which share an owner and take one rank each, in trip order *)
  rrank:int}
(* Fix R: [rlast] is the last time of a read (a statement's own read: [rtime]; a loop's, call's or
   guard's read port: the last time one of its reads of these bits can happen). *)
(* Pieces with one time each: the earliest (reads) or latest (writes) of the
   events covering them; a group of more than 4096 pieces becomes its hull.
   A hull ends at the last cell of its pieces, also where every piece's constant part ends
   below 0 (an address with positive symbolic terms). *)
(* A summary's pieces of one (register, address shape), more than it keeps one by one, as at most
   [summary_intervals] intervals of cells: sorted by their first cell, overlapping or touching
   pieces united, then the smallest gaps between neighbours closed until that many remain (the
   largest gaps are kept as cuts).  Each interval holds every cell of its pieces and carries
   [join] of their times, so it only widens the pieces it replaces, as the single hull it
   replaces did; it is that hull with the empty stretches between far apart pieces left out.  A
   call whose records lie in two frames far apart (a gadget's .qec records and its invented ones)
   otherwise reads, in the summary, every cell between them, including cells a concurrent call
   writes (Jacinto2026's coset rounds: a false RECORD_NOT_READY). *)
let summary_intervals = 16
let cluster_pieces (join : 'a -> 'a -> 'a) (ps : (site * 'a) list) : (site * 'a) list =
 let sorted=List.stable_sort (fun ((a:site),_) ((b:site),_)->Z.compare a.base.c b.base.c) ps in
 let runs=List.rev (List.fold_left (fun acc ((s:site),p)->
   let lo=s.base.c and hi=Z.add s.base.c s.count in
   match acc with
   | (t,l,h,q)::rest when Z.leq lo h -> (t,l,Z.max h hi,join q p)::rest
   | _ -> (s,lo,hi,p)::acc) [] sorted) in
 let n=List.length runs in
 let runs=if n<=summary_intervals then runs else (
   let arr=Array.of_list runs in
   let gaps=Array.init (n-1) (fun i->let (_,_,h,_)=arr.(i) and (_,l,_,_)=arr.(i+1) in (Z.sub l h,i)) in
   Array.sort (fun (a,i) (b,j)->let c=Z.compare b a in if c<>0 then c else compare i j) gaps;
   let cut=Array.make (n-1) false in
   for j=0 to summary_intervals-2 do cut.(snd gaps.(j))<-true done;
   let out=ref [] and cur=ref arr.(0) in
   for i=1 to n-1 do
     if cut.(i-1) then (out:= !cur:: !out; cur:=arr.(i))
     else (let (t,l,h,q)= !cur and (_,_,h2,q2)=arr.(i) in cur:=(t,l,Z.max h h2,join q q2))
   done;
   List.rev (!cur:: !out)) in
 List.map (fun ((t:site),lo,hi,q)->({t with base={t.base with c=lo};count=Z.sub hi lo},q)) runs
let join_window (f,l) (f',l')=(Z.min f f',Z.max l l')
let rec_pieces late items =
 let w=window_sites (List.map(fun (s,t)->(s,t,t))items) in
 let groups=Hashtbl.create 8 in
 List.iter(fun ((s:site),f,l)->let key=s.reg,s.base.terms in
   Hashtbl.replace groups key ((s,if late then l else f)::Option.value ~default:[] (Hashtbl.find_opt groups key)))w;
 Hashtbl.fold(fun _ ps acc->
   if List.length ps<=4096 then List.rev_append ps acc
   else List.rev_append (cluster_pieces (if late then Z.max else Z.min) ps) acc)groups []
(* Fix R: read pieces with the window (earliest, latest) of the reads covering them. *)
let rec_windows items =
 let w=window_sites items in
 let groups=Hashtbl.create 8 in
 List.iter(fun ((s:site),f,l)->let key=s.reg,s.base.terms in
   Hashtbl.replace groups key ((s,(f,l))::Option.value ~default:[] (Hashtbl.find_opt groups key)))w;
 Hashtbl.fold(fun _ ps acc->
   if List.length ps<=4096 then List.rev_append ps acc
   else List.rev_append (cluster_pieces join_window ps) acc)groups []
(* Fix A3: few ports per (register, shape): at most [summary_intervals] intervals of the pieces,
   each with the widest window of its pieces (it was their single hull). *)
let rec_windows_coarse items =
 let w=window_sites items in
 let groups=Hashtbl.create 8 in
 List.iter(fun ((s:site),f,l)->let key=s.reg,s.base.terms in
   Hashtbl.replace groups key ((s,(f,l))::Option.value ~default:[] (Hashtbl.find_opt groups key)))w;
 Hashtbl.fold(fun _ ps acc->List.rev_append (cluster_pieces join_window ps) acc)groups []
(* Protocol findings on records (report only). Cells of [t] outside the union of [covers], which
   credits only cells of the same register and address shape: [pf_cover_table] sorts and merges the
   covering intervals once, [pf_minus_table] cuts them out of [t] by binary search. *)
let pf_cover_table (covers:site list) =
  let t=Hashtbl.create 8 in
  List.iter (fun (c:site)->if Z.sign c.count>0 then (
    let k=(c.reg,c.base.terms) in
    Hashtbl.replace t k ((c.base.c,Z.add c.base.c c.count)::Option.value ~default:[] (Hashtbl.find_opt t k)))) covers;
  let r=Hashtbl.create 8 in
  Hashtbl.iter (fun k l->
    let rec merge acc=function
      | [] -> List.rev acc
      | (a,b)::rest -> (match acc with
        | (c,d)::acc' when Z.leq a d -> merge ((c,Z.max b d)::acc') rest
        | _ -> merge ((a,b)::acc) rest) in
    Hashtbl.replace r k (Array.of_list (merge [] (List.sort (fun (a,_) (b,_)->Z.compare a b) l)))) t;
  r
let pf_minus_table table (t:site) =
  if Z.sign t.count<=0 then [] else
  match Hashtbl.find_opt table (t.reg,t.base.terms) with
  | None -> [t]
  | Some ivs ->
    let lo=t.base.c and hi=Z.add t.base.c t.count and n=Array.length ivs in
    (* the first covering interval that ends after [lo] *)
    let rec find l h=if l>=h then l else let m=(l+h)/2 in if Z.leq (snd ivs.(m)) lo then find (m+1) h else find l m in
    let rec go i cur acc =
      if Z.geq cur hi then acc
      else if i>=n || Z.geq (fst ivs.(i)) hi then (cur,hi)::acc
      else (let a,b=ivs.(i) in go (i+1) (Z.max cur b) (if Z.gt a cur then (cur,a)::acc else acc)) in
    List.rev_map (fun (a,b)->{t with base={t.base with c=a};count=Z.sub b a}) (go (find 0 n) lo [])
let pf_minus (t:site) covers = if covers=[] then (if Z.sign t.count>0 then [t] else []) else pf_minus_table (pf_cover_table covers) t
(* The cells of [a] that [b] also holds (by register and address shape, as [pf_minus]). *)
let pf_inter (a:site list) (b:site list) =
  if a=[] || b=[] then [] else (let t=pf_cover_table b in List.concat_map (fun (s:site)->pf_minus s (pf_minus_table t s)) a)
(* Two gap entries of one piece [s]: the cells both leave unwritten, the cells both write in no
   execution, exactly when both are; pieces of other trips make the entry [Mixed]: it covers
   nothing and its meets are not exact, unless one of them writes every cell on every trip. *)
let pf_gap_merge (s:site) ((c,m,r) as a) ((c',m',r') as b) =
  let whole (c,m,r)=c=[] && m=([],true) && r=None in
  let m=(pf_inter (fst m) (fst m'),snd m && snd m') in
  if r<>r' then (if whole a then a else if whole b then b else ([s],(fst m,false),Some Mixed)) else
  (pf_inter c c',m,r)
(* The cells two sites of one register and address shape both hold whatever their symbols are
   (rule U1's writes for certain); None when they hold none or differ in shape. *)
let site_meet (a:site) (b:site) =
  if a.reg<>b.reg || a.base.terms<>b.base.terms then None else
  let lo=Z.max a.base.c b.base.c and hi=Z.min (Z.add a.base.c a.count) (Z.add b.base.c b.count) in
  if Z.lt lo hi then Some {a with base={a.base with c=lo};count=Z.sub hi lo;top=None} else None
(* A piece's tag under an enclosing case arm or residue class [g]: a piece of another loop's trips
   becomes [Mixed]. *)
let pf_retag g ((s:site),t,c,m,r) = match r with
  | None -> (s,t,c,m,Some g)
  | Some r when r=g -> (s,t,c,m,Some g)
  | Some _ -> (s,t,[s],(fst m,false),Some Mixed)
(* Rule U1: source write pieces that may not run (a guard's body, one of several alternatives, a
   loop whose trips may not all run): for a cover none of their cells counts as written; for a
   write that may meet a read they keep the cells they write in no execution. *)
let pf_conditional (p:pf_ports) (w:(site*Z.t) list) =
  match List.filter (fun ((s:site),_)->starts "source" s.reg) w with
  | [] -> p
  | l ->
    let known=Hashtbl.create 16 in
    List.iter (fun (s,t,c,m,r)->Hashtbl.replace known (s,t) (match Hashtbl.find_opt known (s,t) with
        | None -> (c,m,r) | Some e -> pf_gap_merge s (c,m,r) e)) p.gw;
    let made=Hashtbl.create 16 in
    List.iter (fun (s,t)->Hashtbl.replace made (s,t) ()) l;
    {(if p==pf_none then pf_none else p) with
     gw=List.map (fun ((s:site),t)->let _,m,r=Option.value ~default:([],([],true),None) (Hashtbl.find_opt known (s,t)) in (s,t,[s],m,r)) l
        @ List.filter (fun (s,t,_,_,_)->not (Hashtbl.mem made (s,t))) p.gw}
(* The findings ports of alternatives (case arms, residue classes), each given with its write port
   on the same clock. The mark stays only when every alternative that writes syndrome cells has
   it; otherwise the marked alternatives give their pending writes as needs. *)
let pf_join ?(case=false) (ps:(pf_ports*(site*Z.t) list) list) =
  let writes_syndrome (_,w)=List.exists (fun ((s:site),_)->s.reg="syndrome" && Z.sign s.count>0) w in
  let all_marked=List.for_all (fun ((p,_) as x)->p.nall<>None || not (writes_syndrome x)) ps in
  (* an alternative may not run on a trip, and the others' writes are not ordered before it: U1
     takes a need of one as a hull (cells read when it runs), never as firm *)
  let alternatives=case || List.compare_length_with ps 1>0 in
  let loose (p:pf_ports)=if not alternatives || p.nw=[] then p
    else {p with nw=List.map (fun (n:pf_need)->{n with ndense=false;nfirm=false}) p.nw} in
  match List.filter_map (fun (p,w)->let p=if alternatives then pf_conditional p w else p in
      if p!=pf_none then Some (loose p,w) else None) ps with
  | [] -> pf_none
  | [(p,_)] when all_marked -> p
  | l ->
    let marks=List.filter_map (fun (p,_)->p.nall) l in
    {nw=List.concat_map (fun (p,_)->p.nw) l;nd=List.concat_map (fun (p,_)->p.nd) l;
     np=List.concat_map (fun (p,w)->match p.nall with
       | Some mark when not all_marked -> pf_all_pending mark w
       | _ -> p.np) l;
     nall=(if all_marked then (match List.sort compare marks with m::_ -> Some m | [] -> None) else None);
     dq=List.concat_map (fun (p,_)->p.dq) l;gw=List.concat_map (fun (p,_)->p.gw) l}
(* One hull per register and address shape (rule U1's earlier writes, when they are many). *)
let shape_hulls (l:site list) =
  let t=Hashtbl.create 8 in
  List.iter (fun (s:site)->let k=(s.reg,s.base.terms) and hi=Z.add s.base.c s.count in
    Hashtbl.replace t k (match Hashtbl.find_opt t k with
      | None -> {s with top=None}
      | Some (h:site) -> let lo=Z.min h.base.c s.base.c in
        {h with base={h.base with c=lo};count=Z.sub (Z.max (Z.add h.base.c h.count) hi) lo})) l;
  Hashtbl.fold (fun _ h acc->h::acc) t []
let pf_bits (sites:site list) = List.fold_left (fun n (s:site)->Z.add n s.count) Z.zero sites
(* More than 256 needs leave a frame as one per register and address shape: the hull of their
   cells, the window from the first read to the last, the least line. A hull only adds cells, and
   a need is credited only by a producer complete before its first read, so the count stays an
   upper bound. *)
let pf_compact (l:pf_need list) =
  if List.compare_length_with l 256<=0 then l else (
    pf_coarse:=true;
    let t=Hashtbl.create 16 in
    List.iter (fun (n:pf_need)->
      let k=(n.nsite.reg,n.nsite.base.terms) in
      Hashtbl.replace t k (match Hashtbl.find_opt t k with
        | None -> n
        | Some (m:pf_need) ->
          let lo=Z.min m.nsite.base.c n.nsite.base.c
          and hi=Z.max (Z.add m.nsite.base.c m.nsite.count) (Z.add n.nsite.base.c n.nsite.count) in
          let origin=if n.nline<m.nline then n else m in
          {nsite={m.nsite with base={m.nsite.base with c=lo};count=Z.sub hi lo};
           nfirst=Z.min m.nfirst n.nfirst;nlast=Z.max m.nlast n.nlast;
           nline=origin.nline;ntext=origin.ntext;nvia=origin.nvia;
           (* the hull holds every cell its needs read. Firm when one of them is read and firm
              with no pair left open: no write before that read in this frame may meet that
              need's cells; the enclosing frames compare the whole hull, and a cut makes it a
              hull that is not read *)
           nread=m.nread || n.nread;ndense=false;nunless=[];nmet=m.nmet || n.nmet;nlater=[];
           nfirm=(m.nread && m.nfirm && m.nunless=[]) || (n.nread && n.nfirm && n.nunless=[])})) l;
    Hashtbl.fold (fun _ n acc->n::acc) t [])
(* Pending syndrome writes leave a frame united: needs of one register and address shape whose
   cells meet or touch become one need. Its cells are exactly theirs; it runs from the earliest
   start to the latest completion, and keeps the origin of the least line. A summary then holds
   one need for a run of cells, not one per statement (a summary is kept for every cached
   instance of a gadget). *)
let pf_unite (l:pf_need list) = match l with
  | [] | [_] -> l
  | _ ->
    let sorted=List.sort (fun (a:pf_need) (b:pf_need)->
        let c=compare a.nsite.reg b.nsite.reg in if c<>0 then c else
        let c=compare a.nsite.base.terms b.nsite.base.terms in if c<>0 then c else Z.compare a.nsite.base.c b.nsite.base.c) l in
    let rec go acc=function
      | [] -> List.rev acc
      | (x:pf_need)::xs -> (match acc with
        | (y:pf_need)::ys when x.nsite.reg=y.nsite.reg && x.nsite.base.terms=y.nsite.base.terms
                               && Z.leq x.nsite.base.c (Z.add y.nsite.base.c y.nsite.count) ->
          let stop=Z.max (Z.add x.nsite.base.c x.nsite.count) (Z.add y.nsite.base.c y.nsite.count) in
          let origin=if x.nline<y.nline then x else y in
          go ({nsite={y.nsite with count=Z.sub stop y.nsite.base.c;top=None};
               nfirst=Z.min x.nfirst y.nfirst;nlast=Z.max x.nlast y.nlast;
               nline=origin.nline;ntext=origin.ntext;nvia=origin.nvia;nread=false;ndense=false;nfirm=false;nunless=[];nmet=true;nlater=[]}::ys) xs
        | _ -> go (x::acc) xs) in
    go [] sorted
(* What a frame gives [check_records] for the findings. [pf_stmt]: the owners that are record-reading
   statements of this frame (a statement or a guard; not a child's ports), true for a value read,
   with the read clause as written; [pf_wr]: the owners that are record-writing statements of this
   frame, with the write clause as written; [pf_needs]: the children's needs (0 a need for a
   write, 1 for a decode, 2 a pending syndrome write; the child's owner; the need on this frame's
   clock); [pf_dq]: parity outputs of this frame's statements and children (cells, completion,
   issue, owner); [pf_root]: the frame is the program's; [pf_loose]: the reading statements that may
   not read every cell they name (a parity whose family is not read member by member, or that has a
   member whose mask is not a constant): their needs are never firm; [pf_gw]: the children's [gw],
   by rank; [pf_ctx]: the ranks walked inside a case arm taken in place, with the arms that hold them
   (innermost first): such a write covers only a read inside the same arms. A child's need is kept
   with its owner and its rank (rule U1's place in the listing's order, [rrank]). *)
type pf_frame_in={pf_root:bool;pf_stmt:(int,bool*string) Hashtbl.t;pf_loose:(int,unit) Hashtbl.t;pf_wr:(int,string) Hashtbl.t;
  pf_whole:(int,int*string) Hashtbl.t (* the children that carry the mark [nall], by owner *);
  pf_needs:(int*int*int*pf_need) list;pf_dq:(site*Z.t*Z.t*int) list;pf_gw:(int*site*Z.t*site list*(site list*bool)*wtag option) list;
  pf_ctx:(int,int list) Hashtbl.t}
(* The program frame's findings: the needs no statement of the program answers. *)
let pf_root_needs : pf_ports option ref = ref None
(* Rule U1 at program scope (owner, 4 November 2026, "Admit, report"): the needs refused, read
   before a write of their cells listed later; the needs read at their initial value, which no
   write of the program meets; and the rest, not shown written *)
let pf_source_open : pf_need list ref = ref []
let pf_source_initial : pf_need list ref = ref []
let pf_source_rest : pf_need list ref = ref []
(* Protocol finding `record_overwrite` (report only): record bits (not of a `source` register)
   that two statements or children of one frame both write, each such bit once per further writer.
   Per register and address shape: the cells each owner writes (a child's own pieces may meet; its
   rewrites are in its own count), then the cells under k owners count k - 1. Writes of different
   address shapes are not compared. The line is the least line of a writer whose cells begin
   inside cells already met (at equal starts, the later line). *)
let pf_overwrites (events:rec_event list) =
  let groups=Hashtbl.create 8 in
  List.iter (fun e->if e.rkind=2 && Z.sign e.rsite.count>0 && not (starts "source" e.rsite.reg) && not (is_frame_reg e.rsite.reg) then (
    let k=(e.rsite.reg,e.rsite.base.terms) in
    Hashtbl.replace groups k (e::Option.value ~default:[] (Hashtbl.find_opt groups k)))) events;
  Hashtbl.iter (fun (reg,terms) es->
    let owners=Hashtbl.create 8 in
    List.iter (fun e->Hashtbl.replace owners e.rowner (e::Option.value ~default:[] (Hashtbl.find_opt owners e.rowner))) es;
    if Hashtbl.length owners>1 then (
      let ivs=Hashtbl.fold (fun _ es acc->
          let line=List.fold_left (fun l e->min l e.rline) max_int es in
          List.fold_left (fun acc (s:site)->(s.base.c,Z.add s.base.c s.count,line)::acc) acc
            (merge_sites 0 (List.map (fun e->e.rsite) es))) owners [] in
      let ivs=List.sort (fun (a,_,l) (b,_,m)->let c=Z.compare a b in if c<>0 then c else compare l m) ivs in
      (* [again]: the cells that the writer of [line] meets already written (the report's `first`) *)
      let total=ref Z.zero and union=ref Z.zero and top=ref None and line=ref 0 and again=ref [] in
      List.iter (fun (a,b,l)->
        total:=Z.add !total (Z.sub b a);
        (match !top with
         | Some t when Z.lt a t ->
           if !line=0 || l< !line then (line:=l; again:=[{reg;base={c=a;terms};count=Z.sub (Z.min b t) a;top=None}]);
           if Z.gt b t then (union:=Z.add !union (Z.sub b t); top:=Some b)
         | _ -> union:=Z.add !union (Z.sub b a); top:=Some b)) ivs;
      pf_found ~reg ~sites:!again 1 !line (Z.sub !total !union))) groups
let check_records ?(defer_overlap=fun _ _ -> false) ?pf bounds (events:rec_event list) ports =
 let writes=index_create ~timed:true () and decodes=index_create ~timed:true () in
 pf_frame.(1)<-Z.zero;pf_frame.(2)<-Z.zero;
 List.iter(fun e->match e.rkind with
   | 2->index_add ~measure:e.rtime ~issue:e.rissue ~owner:e.rowner writes e.rsite ((e.rtime,e.rissue),e.rowner)
   | 3->index_add ~measure:e.rtime ~issue:e.rissue ~owner:e.rowner decodes e.rsite ((e.rtime,e.rissue),e.rowner)
   | _->())events;
 (* The producers of [ix] another owner issued by [last] that meet [site] (every one of the same
    address shape; of another shape, those not complete by [first]). *)
 let producers ix (site:site) first last owner line =
   List.filter(fun x->let (_,issue),o=x.ipay in o<>owner && Z.leq issue last)
     (index_overlapping ~window:(first,Some last,Some owner) line bounds ix site) in
 (* Protocol findings `read_unwritten` and `read_before_decode` (report only). A need is a read's
    cells, less the cells that producers of other statements or children of this frame hold: the
    same address shape, issued by the read's last time and complete by its first. A read needs a
    write; a value read also needs a decode or a parity's output (a parity writes decoded values).
    What is left leaves the frame as a need and is compared again in the enclosing frame. *)
 let pf_w=ref [] and pf_d=ref [] in
 (* the program's source needs with their ranks (rule U1 at program scope) *)
 let pf_ranked=ref [] and root=match pf with Some f -> f.pf_root | None -> false in
 (* The frame's producers by register and address shape, writes and decodes apart: the hull of
    their cells, the last owner, the earliest completion and the producers themselves (for
    `record_rewritten_before_read` between cells of different address shapes). *)
 let pf_groups=lazy (
   let t=Hashtbl.create 8 in
   List.iter(fun x->if x.rkind>=2 && Z.sign x.rsite.count>0 then (
     let key=(x.rsite.reg,x.rsite.base.terms,x.rkind=2) and hi=Z.add x.rsite.base.c x.rsite.count in
     Hashtbl.replace t key (match Hashtbl.find_opt t key with
       | None -> (x.rsite.base.c,hi,x.rowner,x.rtime,x.rline,[x])
       | Some (a,b,o,c,l,m) -> (Z.min a x.rsite.base.c,Z.max b hi,max o x.rowner,Z.min c x.rtime,min l x.rline,x::m))))events;
   let by_reg=Hashtbl.create 8 in
   Hashtbl.iter(fun (reg,terms,write) g->
     Hashtbl.replace by_reg reg ((terms,write,g)::Option.value ~default:[] (Hashtbl.find_opt by_reg reg)))t;
   by_reg) in
 let ready=index_create ~timed:true () in
 (match pf with
  | Some f -> List.iter (fun (s,t,issue,owner)->index_add ~measure:t ~issue ~owner ready s ((t,issue),owner)) f.pf_dq
  | None -> ());
 let done_by first xs=List.filter_map (fun x->let (t,_),_=x.ipay in if Z.leq t first then Some x.isite else None) xs in
 (* What a need leaves: its cells less the covers. A piece cut from a hull may hold no cell that is
    read. *)
 let left (n:pf_need) covers=
   let pieces=pf_minus n.nsite covers in
   let cut=match pieces with [s] -> not (Z.equal s.count n.nsite.count) | _ -> true in
   List.rev_map (fun s->{n with nsite=s;nread=n.nread && (n.ndense || not cut)}) pieces in
 (* Rule U1 (docs/design/VM_SOURCE_RECORD_ORDER.md) keeps its own index of the frame's source
    writes, by their rank in the listing's order: a region of a loop whose period is charged has a
    rank of its own (fix R and U2 compare those regions as one owner). *)
 let u1w=index_create ~timed:true () in
 List.iter (fun e->if e.rkind=2 && starts "source" e.rsite.reg then
     index_add ~measure:e.rtime ~issue:e.rissue ~owner:e.rrank u1w e.rsite ((e.rtime,e.rissue),e.rrank)) events;
 (* The two gap sets of each child's write piece ([gw]), by rank, piece and time (the index entry's
    completion). Pieces of one child with one site and time share an entry: only the cells all of
    them leave unwritten are its gaps (a piece that writes them all wins). *)
 let gaps=Hashtbl.create 8 in
 (match pf with
  | Some f -> List.iter (fun (r,p,t,c,m,g)->Hashtbl.replace gaps (r,p,t) (match Hashtbl.find_opt gaps (r,p,t) with
      | None -> (c,m,g)
      | Some e -> pf_gap_merge p (c,m,g) e)) f.pf_gw
  | None -> ());
 (* the arms (taken in place) that hold a rank, innermost first; a write's arms must all hold the read *)
 let ctx r=match pf with Some f -> Option.value ~default:[] (Hashtbl.find_opt f.pf_ctx r) | None -> [] in
 let inside cw cn=let d=List.length cn-List.length cw in d>=0 && (let rec drop k l=if k=0 then l else drop (k-1) (List.tl l) in drop d cn=cw) in
 (* A piece's written cells, once per piece and kind, sorted: for a cover the piece less the cells it
    may leave unwritten (none, written in an arm that does not hold the read: [covers]); for a write
    that may meet a read the piece less the cells it writes in no execution. *)
 let written=Hashtbl.create 8 in
 let cells ~cover rank (s:site) t =
   let key=(rank,s,t,cover) in
   match Hashtbl.find_opt written key with
   | Some w -> w
   | None ->
     let w=match Hashtbl.find_opt gaps (rank,s,t) with
       | None -> [|s|]
       | Some (c,(m,_),_) -> Array.of_list (List.sort (fun (a:site) (b:site)->Z.compare a.base.c b.base.c)
           (pf_minus s (if cover then c else m))) in
     Hashtbl.replace written key w; w in
 (* the piece's cells for a write that may meet a read are known exactly (rule U1's refusal): Some
    the trips of an enclosing loop it runs on (None: every trip), which that loop takes. A write in
    an arm taken in place runs on trips not known: not exact. *)
 let exact rank (s:site) t=if ctx rank<>[] then None else match Hashtbl.find_opt gaps (rank,s,t) with
   | Some (_,(_,x),g) -> if x && g<>Some Mixed then Some g else None
   | None -> Some None in
 (* the cells of [w] (all of one address shape, sorted) that may meet [n]: by binary search when
    the shapes agree, else all of them *)
 let near (w:site array) (n:site)=
   let k=Array.length w in
   if k=0 then [] else if k=1 || w.(0).base.terms<>n.base.terms then Array.to_list w else (
     let lo=n.base.c and hi=Z.add n.base.c n.count in
     let rec first l h=if l>=h then l else let m=(l+h)/2 in if Z.leq (Z.add w.(m).base.c w.(m).count) lo then first (m+1) h else first l m in
     let rec take i acc=if i>=k || Z.geq w.(i).base.c hi then List.rev acc else take (i+1) (w.(i)::acc) in
     take (first 0 k) []) in
 let real ~cover x (n:pf_need)=let (t,_),r=x.ipay in near (cells ~cover r x.isite t) n.nsite in
 (* The covers of a need on a source register: writes listed before the read (a lower rank),
    whatever --no-record-order says, complete by its first time, in arms that hold the read, each
    less the cells its own piece may leave unwritten. *)
 let covers rank (n:pf_need) =
   let cn=ctx rank in
   List.concat_map (fun x->let (t,_),r=x.ipay in
       if r<rank && Z.leq t n.nfirst && inside (ctx r) cn then real ~cover:true x n else [])
     (index_overlapping n.nline bounds u1w n.nsite) in
 (* Rule U1: the writes of this frame of another rank than the need's (its own statement's write,
    after its read on its own trip, is none of them; a child compared its own writes): one that may
    meet it makes it met ([nmet]); one listed later (a higher rank) whose cells are known exactly,
    run or not, gives the cells it writes of the need's address shape, with its trips ([nlater]). *)
 let met rank (n:pf_need) =
   if not (starts "source" n.nsite.reg) then n else
   try
     let xs=index_overlapping n.nline bounds u1w n.nsite in
     let nmet=n.nmet || List.exists (fun x->let _,r=x.ipay in r<>rank &&
         List.exists (fun s->not (try disjoint_sites_refined n.nline bounds n.nsite s with Time_limit _ as e -> raise e | _ -> false))
           (real ~cover:false x n)) xs in
     let later=if not (n.nread && n.ndense && n.nfirm) then [] else List.concat_map (fun x->let (t,_),r=x.ipay in
         match exact r x.isite t with
         | Some g when r>rank -> List.filter_map (fun s->Option.map (fun c->(c,g)) (site_meet n.nsite s)) (real ~cover:false x n)
         | _ -> []) xs in
     {n with nmet;nlater=List.filteri (fun i _->i<later_cap) (later @ n.nlater)}
   with Time_limit _ as e -> raise e | _ -> {n with nmet=true} in
 (* Rule U1: a need on a source register stays firm while no write listed before it in this frame
    (a lower rank) may meet it. Such a write is complete by the read (rule U2) or the read is
    refused; its cells are not told apart by shape here, so one that may meet a need of another
    shape makes it not firm. Where only gadget formals tell the two apart, the pair is kept
    ([nunless]) and decided where the formals are numbers: the need is firm in the meantime on that
    condition. The earlier writes' cells are united where they touch; of the runs not shown apart,
    more than 16 are taken as one hull per address shape, and more than 16 pairs make the need not
    firm. A kept pair shown apart here is dropped; one that meets here, not by a formal, makes the
    need not firm. *)
 let firm rank (n:pf_need) =
   if not n.nfirm || not (starts "source" n.nsite.reg) then n else
   try
     let apart a b=try disjoint_sites_refined n.nline bounds a b with Time_limit _ as x -> raise x | _ -> false in
     let formal (a:site) (b:site)=(has_param a.base || has_param b.base) && a.base.terms<>b.base.terms in
     let rec keep acc=function
       | [] -> Some acc
       | (a,b)::rest -> if apart a b then keep acc rest else if formal a b then keep ((a,b)::acc) rest else None in
     let runs=merge_sites n.nline (List.concat_map (fun x->let _,r=x.ipay in if r<rank then real ~cover:false x n else [])
         (index_overlapping n.nline bounds u1w n.nsite)) in
     let rec scan acc=function
       | [] -> Some acc
       | s::rest -> if apart n.nsite s then scan acc rest else if formal n.nsite s then scan (s::acc) rest else None in
     match scan [] runs with
     | None -> {n with nfirm=false;nunless=[]}
     | Some open_runs ->
       let open_runs=if List.compare_length_with open_runs 16<=0 then open_runs else shape_hulls open_runs in
       (match keep [] (n.nunless @ List.map (fun s->(n.nsite,s)) open_runs) with
        | Some l when List.compare_length_with l 16<=0 -> {n with nunless=l}
        | _ -> {n with nfirm=false;nunless=[]})
   with Time_limit _ as x -> raise x | _ -> {n with nfirm=false;nunless=[]} in
 let need decode owner rank (n:pf_need) ws ds =
   try
     if decode then pf_d:=List.rev_append (left n (done_by n.nfirst (ds ()) @ done_by n.nfirst (producers ready n.nsite n.nfirst n.nlast owner n.nline))) !pf_d
     else (
       let cs=if starts "source" n.nsite.reg then covers rank n else done_by n.nfirst (ws ()) in
       let pieces=List.rev_map (fun p->met rank (firm rank p)) (left n cs) in
       if root then pf_ranked:=List.rev_append (List.rev_map (fun p->(rank,p)) pieces) !pf_ranked;
       pf_w:=List.rev_append pieces !pf_w)
   with Time_limit _ as x -> raise x | _ ->
     if decode then pf_d:=n:: !pf_d else (
       let n={n with nfirm=false;nunless=[];nmet=true} in
       if root then pf_ranked:=(rank,n):: !pf_ranked;
       pf_w:=n:: !pf_w) in
 let ext_reads=ref [] and ext_raw=ref [] and cov_reads=ref [] and cov_raw=ref [] in
 (* Rule U2, the order of writes (docs/design/VM_SOURCE_RECORD_ORDER.md, issue #37): two writes of a
    source record cell must land in the listing's order, or a read after both sees the earlier-
    listed one. A write of an earlier owner that may meet a later owner's write must be complete by
    the later write's issue (a port's issue is its statement's start). Shapes are told apart as in
    the read rule below. *)
 List.iter (fun x->if x.rkind=2 && starts "source" x.rsite.reg then
     List.iter (fun y->let (_,issue),o=y.ipay in
         if o>x.rowner && Z.gt x.rtime issue && not (disjoint_sites_refined x.rline bounds x.rsite y.isite)
            && not (defer_overlap x.rsite y.isite) then
           fail x.rline "RECORD_NOT_READY" (Printf.sprintf
             "a source record bit is written out of the listing's order: this write completes at %s ns, after a write listed later is issued at %s ns"
             (Z.to_string x.rtime) (Z.to_string issue)))
       (index_overlapping x.rline bounds writes x.rsite)) events;
 List.iter(fun e->time_probe "check_records"; if e.rkind<=1 then (
   let line=e.rline in
   (* A cell may be written again: a write or decode issued after the read
      (program order on the clock) cannot be its producer and is ignored; one
      issued at or before the read must complete by then. Fix R: a read port
      stands for reads from [rtime] to [rlast]; a producer issued by the last
      of them must be complete by the first. *)
   (* Cost C1: a producer of the read's own owner, or issued after [rlast], fails the filter here;
      one of another address shape that completes by [rtime] is passed over by both loops below
      before anything else is tested. The search skips all three. *)
   let others ix=producers ix e.rsite e.rtime e.rlast e.rowner line in
   let ws=others writes in
   List.iter(fun x->let (t,_),_=x.ipay in if Z.gt t e.rtime && not (disjoint_sites_refined line bounds e.rsite x.isite)
       && not (defer_overlap e.rsite x.isite) then
     fail line "RECORD_NOT_READY" (Printf.sprintf "a record bit is read at %s ns; its write completes at %s ns"
       (Z.to_string e.rtime) (Z.to_string t)))ws;
   (* Rule U2 (docs/design/VM_SOURCE_RECORD_ORDER.md, issue #37): a source record cell is mutable
      memory, so a read of it means the last write before it in the listing. Every write of an
      earlier owner of this frame (a statement, or a call's, loop's, guard's or arm's port) that may
      meet the read's cells must be complete by the read's first time, wherever the clock issues it:
      fix R's test, over the producers written before the read instead of those issued by its last
      time. Shapes are told apart as fix R tells them: by the bounds, or under an obligation on the
      parameters checked where they are numbers. *)
   if starts "source" e.rsite.reg then (
     pf_source_read:=true;
     List.iter (fun x->let (t,_),o=x.ipay in
         if o<e.rowner && Z.gt t e.rtime && not (disjoint_sites_refined line bounds e.rsite x.isite)
            && not (defer_overlap e.rsite x.isite) then
           fail line "RECORD_NOT_READY" (Printf.sprintf
             "a source record bit is read at %s ns; a write of it written before the read in the listing completes at %s ns"
             (Z.to_string e.rtime) (Z.to_string t)))
       (index_overlapping line bounds writes e.rsite));
   let ds=if e.rkind=0 then others decodes else [] in
   List.iter(fun x->let (t,_),_=x.ipay in if Z.gt t e.rtime && not (disjoint_sites_refined line bounds e.rsite x.isite)
       && not (defer_overlap e.rsite x.isite) then
     fail line "RECORD_UNDECODED" (Printf.sprintf "a record bit is read at %s ns; its decode completes at %s ns"
       (Z.to_string e.rtime) (Z.to_string t)))ds;
   (* Protocol finding `record_rewritten_before_read` in one frame (report only without
      `--record-order`). In the order the program is written in, a read means the last value
      written before it. The owners of a frame are numbered in that order. Counted are the
      read's cells whose last WRITE complete by the read is a LATER owner's, and for a value read
      also those whose last DECODE complete by it is a later owner's (the two are compared
      apart: a decode of an earlier owner that completes after a later owner's write does not
      make that write the earlier owner's). The producers are those of the same address shape
      issued by the read's last time; the two checks above leave among them only ones complete
      by its first time, or apart from it. A later owner's port counts with its hull and its
      latest completion; an owner before the reader only where it is a statement of this frame
      (exact cells and time, which a child's port has not): the count leans up. A child's read
      port is one read: its cells count once, whatever the number of reads behind it. *)
   let order_refusal=ref None in
   (match pf with
    | Some f when Z.sign e.rsite.count>0 && not (is_frame_reg e.rsite.reg) ->
      (try
        let lo=e.rsite.base.c in
        let hi=Z.add lo e.rsite.count in
        let pieces l=List.filter_map(fun x->
            let a=Z.max lo x.isite.base.c and b=Z.min hi (Z.add x.isite.base.c x.isite.count) in
            let (t,_),_=x.ipay in
            if Z.lt a b && Z.leq t e.rtime then Some (a,b,t) else None) l in
        let split l=List.partition(fun x->snd x.ipay>e.rowner)
            (List.filter(fun x->x.isite.reg=e.rsite.reg && x.isite.base.terms=e.rsite.base.terms) l) in
        let later_w,earlier_w=split ws and later_d,earlier_d=split ds in
        let cand_w=pieces later_w and cand_d=pieces later_d in
        if cand_w<>[] || cand_d<>[] then (
          let exact l=pieces (List.filter(fun x->let o=snd x.ipay in Hashtbl.mem f.pf_wr o || Hashtbl.mem f.pf_stmt o) l) in
          let exact_w=exact earlier_w and exact_d=exact earlier_d in
          let latest l a b=List.fold_left(fun m (x,y,t)->
              if Z.leq x a && Z.geq y b then (match m with Some u when Z.geq u t -> m | _ -> Some t) else m) None l in
          let later cand exact a b=match latest cand a b with
            | Some l -> (match latest exact a b with Some x -> Z.geq l x | None -> true)
            | None -> false in
          let rec go bits first = function
            | a::(b::_ as rest) ->
              if later cand_w exact_w a b || later cand_d exact_d a b
              then go (Z.add bits (Z.sub b a)) (match first with None -> Some (a,b) | _ -> first) rest
              else go bits first rest
            | _ -> bits,first in
          match go Z.zero None (List.sort_uniq Z.compare
              (List.concat_map(fun (a,b,_)->[a;b])(cand_w @ cand_d @ exact_w @ exact_d))) with
          | bits,Some (a0,b0) ->
            pf_found ~reg:e.rsite.reg ~sites:[{e.rsite with base={e.rsite.base with c=a0};count=Z.sub b0 a0;top=None}] 2 line bits;
            if !record_order then order_refusal:=Some (line,"RECORD_REWRITTEN",Printf.sprintf
              "%s record bit(s) read at %s ns were written again before that by a statement or child written later in the program: the read does not see the value written before it"
              (Z.to_string bits) (Z.to_string e.rtime))
          | _ -> ());
        (* Cells of ANOTHER address shape are not compared above. A group of them (one register
           and shape) that has a later owner and a producer complete by the read, and whose
           hull the bounds do not show apart from the read, is left out: counted in
           [pf_uncompared] and named by the trace. With the rule on, the pair is decided:
           where a parameter tells the two shapes apart, the read and each such producer of a
           later owner are taken as apart under an obligation, cell range by cell range, as the
           two checks above take a producer in progress (checked where the parameters are
           numbers; where it fails the summary is not used and the frame is walked with them,
           every address then of one shape); where loop indices tell them apart, the loops
           are asked to partition; with nothing to ask the frame is refused. *)
        List.iter(fun (terms,write,(a,b,o,c,l,members))->
            if terms<>e.rsite.base.terms && (write || e.rkind=0) && o>e.rowner && Z.leq c e.rtime then (
              let g={reg=e.rsite.reg;base={c=a;terms};count=Z.sub b a;top=None} in
              let apart (x:site)=apart_by_residue e.rsite x
                || (try disjoint_sites_refined line bounds e.rsite x with Time_limit _ as t -> raise t | _ -> false) in
              (* the hull first; then the producers of later owners that are complete by the read *)
              if not (apart g) && List.exists(fun x->x.rowner>e.rowner && Z.leq x.rtime e.rtime && not (apart x.rsite)) members then (
                let d=combine line (-1) {c=Z.zero;terms} {c=Z.zero;terms=e.rsite.base.terms} in
                if !record_order && List.exists (fun (v,_)->is_param v) d.terms then
                  List.iter(fun x->if x.rowner>e.rowner && Z.leq x.rtime e.rtime then ignore (defer_overlap e.rsite x.rsite)) members
                else (
                  incr pf_uncompared;
                  (if !record_order && !order_refusal=None then
                    order_refusal:=Some (match List.filter (fun v -> List.mem_assoc v bounds) (List.map fst d.terms) with
                      | [] -> line,"RECORD_REWRITTEN","a read's record cells and cells of another address shape that are written later in the program cannot be shown apart"
                      | outer -> line,"NONUNIFORM_LOOP",Printf.sprintf
                          "record cells of two address shapes cannot be shown apart: the record layout varies with a loop index [%s]"
                          (String.concat "," outer)));
                  if pf_tracing then (
                    let names (a:affine)=String.concat "," (List.map (fun (v,_)->pf_symbol_text v) a.terms) in
                    let key=(3,line,Printf.sprintf "%s[%s], producers of another address shape [%s] from line %d" e.rsite.reg
                      (names e.rsite.base) (names g.base) l) in
                    Hashtbl.replace pf_lines key (Z.succ (Option.value ~default:Z.zero (Hashtbl.find_opt pf_lines key))))))))
          (Option.value ~default:[] (Hashtbl.find_opt (Lazy.force pf_groups) e.rsite.reg))
      with Time_limit _ as x -> raise x | _ -> ())
    | _ -> ());
   (match !order_refusal with Some (l,code,reason) -> fail l code reason | None -> ());
   (* Fix A: every read leaves the frame as a port, also one that a write of this frame covers.
      Another trip of an enclosing loop, or another statement of an enclosing frame, may produce
      the same bits between this frame's own write and the read (review of fix R, defects A and
      R3); only the enclosing checks see those producers. A covered read is compared like any
      other: a producer of theirs issued by the read's last time must be complete by its first. *)
   (* Fix A3 (cost): a covered read leaves as one coarse port per address shape: the hull of
      its sites and the window from its first to its last read. A coarser port only widens the
      comparisons, so it stays sound; it keeps the number of ports small. *)
   let same=List.filter(fun x->x.isite.base.terms=e.rsite.base.terms && x.isite.reg=e.rsite.reg)ws in
   let covered=List.exists(fun c->contains_site line bounds c e.rsite)(merge_sites line (List.map(fun x->x.isite)same)) in
   let item=(e.rsite,Z.sub e.rtime e.rslack,e.rlast) in
   if covered then (if e.rkind=0 then cov_reads:=item:: !cov_reads else cov_raw:=item:: !cov_raw)
   else if e.rkind=0 then ext_reads:=item::!ext_reads else ext_raw:=item::!ext_raw;
   (* a statement's own read (a child's reads come back below, as the needs it left) *)
   (match pf with
    | Some f when is_frame_reg e.rsite.reg -> ()
    | Some f -> (match Hashtbl.find_opt f.pf_stmt e.rowner with
      | Some (value,text) ->
        let n={nsite=e.rsite;nfirst=e.rtime;nlast=e.rlast;nline=line;ntext=text;nvia=0;
               (* a read in an arm taken in place runs on trips not known, as an arm's read of a join *)
               nread=true;ndense=ctx e.rrank=[];nfirm=not (Hashtbl.mem f.pf_loose e.rowner) && ctx e.rrank=[];nunless=[];nmet=false;nlater=[]} in
        need false e.rowner e.rrank n (fun () -> ws) (fun () -> []);
        if value then need true e.rowner e.rrank n (fun () -> []) (fun () -> ds)
      | None -> ())
    | None -> ())))events;
 let of_kind k=List.filter_map(fun e->if e.rkind=k && e.rsite.reg<>frame_table_reg then Some (e.rsite,e.rtime) else None)events in
 let rw=rec_pieces true (of_kind 2) in
 (* Rule U1: every source piece of this frame's write port with its two gap sets: the cells it
    spans that no write of the frame writes for certain (a write in an arm taken in place writes
    none for certain), and those no write of the frame may write (between a child's strided trips,
    between the pieces of a run clustered above 4096) *)
 let out_gaps () =
   let src=List.filter (fun e->e.rkind=2 && starts "source" e.rsite.reg) events in
   if src=[] then [] else (
     let tag_of e=match Hashtbl.find_opt gaps (e.rrank,e.rsite,e.rtime) with
       | _ when ctx e.rrank<>[] -> None,false
       | Some (_,(_,x),g) -> g,x
       | None -> None,true in
     let all ~cover ~untagged=List.concat_map (fun e->if (cover && ctx e.rrank<>[]) || (untagged && fst (tag_of e)<>None) then []
         else Array.to_list (cells ~cover e.rrank e.rsite e.rtime)) src in
     let cover=pf_cover_table (all ~cover:true ~untagged:false) and meet=pf_cover_table (all ~cover:false ~untagged:false) in
     let cover_untagged=lazy (pf_cover_table (all ~cover:true ~untagged:true)) in
     (* A piece is written on some trips of a loop only when every write that meets it is, on the
        same trips; its meets are known exactly when every such write's are. A piece of writes of
        other trips (or of some trips and of every trip) is untagged: it covers what its writes of
        every trip cover, and its meets are not exact. A write meets the pieces of its register
        and address shape whose cells it shares: of the pieces sorted by their start, those that
        start before its end, back to where the greatest end so far is not past its start. *)
     let pieces=List.mapi (fun i x->(i,x)) rw in
     let by_shape=Hashtbl.create 8 in
     List.iter (fun (i,((p:site),_))->let k=(p.reg,p.base.terms) in
         Hashtbl.replace by_shape k ((p,i)::Option.value ~default:[] (Hashtbl.find_opt by_shape k))) pieces;
     let sorted=Hashtbl.create 8 in
     Hashtbl.iter (fun k l->
         let a=Array.of_list (List.sort (fun ((p:site),_) ((q:site),_)->Z.compare p.base.c q.base.c) l) in
         let reach=Array.make (Array.length a) Z.zero in
         Array.iteri (fun i ((p:site),_)->let e=Z.add p.base.c p.count in reach.(i)<-(if i=0 then e else Z.max e reach.(i-1))) a;
         Hashtbl.replace sorted k (a,reach)) by_shape;
     let info=Hashtbl.create 8 in
     List.iter (fun e->match Hashtbl.find_opt sorted (e.rsite.reg,e.rsite.base.terms) with
       | None -> ()
       | Some (a,reach) ->
         let lo=e.rsite.base.c and hi=Z.add e.rsite.base.c e.rsite.count in
         (* the last piece that starts before the write's end *)
         let rec find l h=if l>=h then l-1 else let m=(l+h)/2 in if Z.lt (fst a.(m)).base.c hi then find (m+1) h else find l m in
         let g,x=tag_of e in
         let rec mark i=if i>=0 && Z.gt reach.(i) lo then (
             let (p:site),k=a.(i) in
             if Z.gt (Z.add p.base.c p.count) lo then
               Hashtbl.replace info k (match Hashtbl.find_opt info k with
                 | None -> (Some g,x)
                 | Some (g',x') -> ((if g'=Some g then g' else None),x && x' && g'=Some g));
             mark (i-1)) in
         mark (find 0 (Array.length a))) src;
     List.filter_map (fun (i,((p:site),t))->
         if not (starts "source" p.reg) then None else (
           let m=pf_minus_table meet p in
           let m=if List.compare_length_with m gap_cap>0 then ([],false) else (m,true) in
           let c,m,g=match Hashtbl.find_opt info i with
             | Some (Some g,x) -> pf_minus_table cover p,(fst m,snd m && x),g
             | _ -> pf_minus_table (Lazy.force cover_untagged) p,(fst m,false),None in
           Some (p,t,(if List.compare_length_with c gap_cap>0 then [p] else c),m,g))) pieces) in
 let fw=fw_compact (List.filter_map(fun e->if e.rkind=2 && e.rsite.reg=frame_table_reg then Some (Z.sub e.rissue e.rslack,e.rtime) else None)events) in
 let pf_out=match pf with
   | None -> pf_none
   | Some f ->
     List.iter (fun (kind,owner,rank,(n:pf_need))->if kind<2 then (
       let from ix () = (try producers ix n.nsite n.nfirst n.nlast owner n.nline with Time_limit _ as x -> raise x | _ -> []) in
       (* a child in an arm taken in place reads on trips not known, as a statement there does *)
       let n=if ctx rank<>[] then {n with nfirm=false;ndense=false} else n in
       need (kind=1) owner rank n (from writes) (from decodes))) f.pf_needs;
     (try pf_overwrites events with Time_limit _ as x -> raise x | _ -> ());
     (* Protocol finding `syndrome_never_decoded` (report only). A pending write is a syndrome
        write's cells, less the cells that decode inputs of other statements or children of this
        frame hold (same address shape) whose read, or last read, is not before the write's
        completion. What is left leaves the frame as a need and is compared again in the
        enclosing frame.
        A frame in which no decode reads a syndrome cell answers nothing: every syndrome write
        of it is pending, its own statements' and its children's (a child that left a need had a
        decode input, which is a decode input here too). Such a frame leaves the mark [nall]
        instead of needs, and the frame that does hold a decode reads the marked child's pending
        writes from the child's write port, which it has anyway. (The program's frame always
        leaves needs: they are the count.)
        A frame whose pending writes times decode inputs exceed 4,000,000 credits none (counted
        as a coarse frame). *)
     let pf_p=ref [] and pf_all=ref None in
     (try
       let inputs=List.filter (fun e->e.rkind=1 && e.rsite.reg="syndrome") events
       and left_by_children=List.filter_map (fun (kind,owner,_,n)->if kind=2 then Some (owner,n) else None) f.pf_needs in
       (* a syndrome write of a statement, or of a marked child: its line, clause, and the child's statement *)
       let origin e=match Hashtbl.find_opt f.pf_wr e.rowner with
         | Some text -> Some (e.rline,text,0)
         | None -> (match Hashtbl.find_opt f.pf_whole e.rowner with
           | Some (l,text) -> Some (l,text,e.rline)
           | None -> None) in
       if inputs=[] && left_by_children=[] && not f.pf_root then
         List.iter (fun e->if e.rkind=2 && e.rsite.reg="syndrome" && Z.sign e.rsite.count>0 then (match origin e with
           | Some (l,text,_) -> (match !pf_all with
             | Some (m,_) when m<=l -> ()
             | _ -> pf_all:=Some (l,text))
           | None -> ())) events
       else (
         (* a marked child's write port may hold many pieces: its pending writes are united first *)
         let by_owner=Hashtbl.create 8 in
         List.iter (fun e->if e.rkind=2 && e.rsite.reg="syndrome" && Z.sign e.rsite.count>0 then (match origin e with
           | Some (l,text,via) ->
             let n={nsite=e.rsite;nfirst=e.rissue;nlast=e.rtime;nline=l;ntext=text;nvia=via;nread=false;ndense=false;nfirm=false;nunless=[];nmet=true;nlater=[]} in
             Hashtbl.replace by_owner e.rowner (n::Option.value ~default:[] (Hashtbl.find_opt by_owner e.rowner))
           | None -> ())) events;
         let own=Hashtbl.fold (fun owner l acc->List.fold_left (fun acc n->(owner,n)::acc) acc (pf_unite l)) by_owner [] in
         let all=List.rev_append own left_by_children in
         if inputs=[] then pf_p:=List.rev_map snd all
         else if List.length all>4000000/List.length inputs then (pf_coarse:=true; pf_p:=List.rev_map snd all)
         else List.iter (fun (owner,(n:pf_need))->
           let covers=List.filter_map (fun e->
             if e.rowner<>owner && Z.geq e.rlast n.nlast && e.rsite.base.terms=n.nsite.base.terms then Some e.rsite else None) inputs in
           pf_p:=List.rev_append (left n covers) !pf_p) all)
     with Time_limit _ as x -> raise x | _ -> incr pf_lost);
     let out=(try {nw=pf_compact !pf_w;nd=pf_compact !pf_d;np=pf_compact (pf_unite !pf_p);nall= !pf_all;
         dq=rec_pieces true (List.map (fun (s,t,_,_)->(s,t)) f.pf_dq);
         gw=out_gaps ()}
       with Time_limit _ as x -> raise x | _ -> incr pf_lost; pf_none) in
     if f.pf_root then (
       pf_root_needs:=Some out;
       (* Rule U1 (docs/design/VM_SOURCE_RECORD_ORDER.md; owner, 4 November 2026, "Admit, report"),
          on the program's needs before they are united. A source cell that no write of the program
          meets holds its initial value 0: a read of it has no write to wait for, and is admitted
          and reported: a need no write of a frame it left may meet ([nmet]; the reading
          statement's own write on its own trip, after its read, is none). A need every cell of
          which is read (dense), firm with no pair left open, that holds a cell a write listed later
          writes for certain ([nlater]) is read before every write of that cell: refused. The rest,
          where the VM cannot show either, is reported. *)
       let initial,met=List.partition (fun ((_,n:int*pf_need))->not n.nmet)
           (List.filter (fun (_,(n:pf_need))->starts "source" n.nsite.reg) !pf_ranked) in
       let initial=List.map snd initial and met=List.map snd met in
       let refused,rest=List.partition (fun (n:pf_need)->n.nread && n.ndense && n.nfirm && n.nunless=[]
           && List.exists (fun (s,g)->g=None && site_meet s n.nsite<>None) n.nlater) met in
       pf_source_open:=refused;pf_source_initial:=initial;pf_source_rest:=rest;
       (* diagnostics: the program's writes that meet a need left at program scope *)
       if pf_tracing then List.iter (fun (n:pf_need)->
           List.iter (fun e->if e.rkind=2 && e.rsite.reg=n.nsite.reg && Z.lt e.rsite.base.c (Z.add n.nsite.base.c n.nsite.count)
               && Z.lt n.nsite.base.c (Z.add e.rsite.base.c e.rsite.count) then
             Printf.eprintf "FINDING read_unwritten line %d: %s[%s] bits %s read from %s ns; a write of %s[%s] bits %s by line %d is issued at %s ns and complete at %s ns\n"
               n.nline n.nsite.reg (Z.to_string n.nsite.base.c) (Z.to_string n.nsite.count) (Z.to_string n.nfirst)
               e.rsite.reg (Z.to_string e.rsite.base.c) (Z.to_string e.rsite.count) e.rline (Z.to_string e.rissue) (Z.to_string e.rtime)) events)
         (match out.nw with a::b::_ -> [a;b] | l -> l));
     out in
 {ports with rreads=rec_windows !ext_reads @ rec_windows_coarse !cov_reads;rraw=rec_windows !ext_raw @ rec_windows_coarse !cov_raw;
   rwrites=rw;rdecodes=rec_pieces true (of_kind 3);fw;pf=pf_out}
(* Trips k and k+j (1 <= j < overlap): trip k+j reads only after trip k's
   writes (and, for a value read, decodes) of the same bits complete. *)
let repeat_record_check line bounds symbol first count period width origin ports =
 let coefficient s=Option.value ~default:Z.zero (List.assoc_opt symbol s.base.terms) in
 let shape s=List.remove_assoc symbol s.base.terms in
 let hull s =
   let k=coefficient s in
   let offset=Z.mul k (Z.of_int (if Z.sign k>=0 then first else first+count-1)) in
   {s with base={c=Z.add s.base.c offset;terms=shape s};count=Z.add s.count (Z.mul (Z.abs k) (Z.of_int (count-1)))} in
 let overlap=if Z.sign period=0 then count else
   (let o=Z.cdiv width period in if Z.lt o (Z.of_int count) then Z.to_int o else count) in
 (* Rule 1: a guard's read in one trip against an update in another.  Trip k + j's update occupies
    [i + j*period, c + j*period); a read port [tr, trl] of trip k meets it when i + j*period <= trl and
    c + j*period > tr, for a j of either sign.  Not provable means partition, as below. *)
 if count>1 then List.iter (fun ((r:site),(tr,trl))->if r.reg=frame_table_reg then List.iter (fun (i,c)->
     let n=Z.of_int (count-1) in
     let meets=
       if Z.sign period=0 then Z.leq i trl && Z.gt c tr
       else (
         let lo=Z.max Z.one (Z.succ (Z.fdiv (Z.sub tr c) period)) and hi=Z.min n (Z.fdiv (Z.sub trl i) period) in
         let lo'=Z.max Z.one (Z.cdiv (Z.sub i trl) period) and hi'=Z.min n (Z.pred (Z.cdiv (Z.sub c tr) period)) in
         Z.leq lo hi || Z.leq lo' hi') in
     if meets then (
       if count>4096 then fail line "LOOP_RECORD_NOT_READY" (Printf.sprintf
         "a guard in one loop trip reads the frame table at %s ns (first-trip clock) during another trip's update (period %s ns); the loop has more than 4096 trips and is not partitioned"
         (Z.to_string tr) (Z.to_string period));
       diag_bump diag_partitions (Printf.sprintf "frame-table line %d" line);
       raise (split_request "frame-table" symbol (first+count/2)))) ports.fw) ports.rreads;
 if count>1 && overlap>1 then (
   let check reads producers =
     List.iter(fun ((r:site),(tr,_))->List.iter(fun ((w:site),tw)->
       if r.reg=w.reg && Z.gt tw (Z.add tr period) then (
         let a=coefficient r in
         if shape r=shape w && Z.equal a (coefficient w) then (
           (* w(k) meets r(k+j) iff x < a*j < y *)
           let x=Z.sub (Z.sub w.base.c r.base.c) r.count and y=Z.sub (Z.add w.base.c w.count) r.base.c in
           let jmin=if Z.sign a=0 then (if Z.sign x<0 && Z.sign y>0 then Some Z.one else None)
             else if Z.sign a>0 then (let j=Z.max Z.one (Z.succ (Z.fdiv x a)) in if Z.lt (Z.mul a j) y then Some j else None)
             else (let u=Z.neg a in let j=Z.max Z.one (Z.succ (Z.fdiv (Z.neg y) u)) in if Z.lt (Z.mul u j) (Z.neg x) then Some j else None) in
           match jmin with
           | Some j when Z.lt j (Z.of_int overlap) && Z.lt (Z.add (Z.mul j period) tr) tw ->
             fail line "LOOP_RECORD_NOT_READY" (Printf.sprintf
               "loop trip +%s reads a record bit at %s ns (first-trip clock); trip +0 completes it at %s ns (period %s ns)"
               (Z.to_string j) (Z.to_string tr) (Z.to_string tw) (Z.to_string period))
           | _->())
         else if not (try disjoint_sites_refined line bounds (hull r) (hull w) with _->false) then (
           let hr=hull r and hw=hull w in
           if (has_param hr.base || has_param hw.base) && hr.base.terms<>hw.base.terms then (
             (* Parametric shapes: the trips' hulls are assumed disjoint, checked at instantiation. *)
             incr disjoint_serial;
             defer (Printf.sprintf "D:%s:%s:%d" (Z.to_string hr.count) (Z.to_string hw.count) !disjoint_serial,
                    combine line (-1) hw.base hr.base, Z.one))
           else fail line "LOOP_RECORD_NOT_READY" "overlapping loop trips read and write record bits whose shapes intersect")))producers)reads in
   (* Fix R. The other direction: trip k reads a bit that a LATER trip k+j (j >= 1) writes or
      decodes. Trip k+j starts at origin + j*period, so its producer is issued no earlier, and
      completes at tw + j*period. A later trip that has started by the read's last time and has
      not completed the bit by the read's first time is one the written-out program can refuse.
      Same shape and stride: decided by arithmetic on j. Shapes that differ through a parameter:
      assumed apart, checked where the parameters are numbers (as above). Otherwise, when the
      whole-loop hulls are not apart: not proved. In both unproved cases the loop is partitioned,
      down to single trips, which the enclosing frame then compares statement by statement with
      their own times; a loop of more than 4096 trips is refused instead. *)
   let later reads producers =
     List.iter(fun ((r:site),(tr,trl))->List.iter(fun ((w:site),tw)->
       if r.reg=w.reg then (
         let last=Z.of_int (count-1) in
         let jhi=if Z.sign period=0 then (if Z.geq trl origin then last else Z.zero)
           else Z.min last (Z.fdiv (Z.sub trl origin) period)
         and jlo=if Z.sign period=0 then (if Z.gt tw tr then Z.one else Z.of_int count)
           else Z.max Z.one (Z.succ (Z.fdiv (Z.sub tr tw) period)) in
         if Z.leq jlo jhi then (
           let a=coefficient r in
           let unproved=
             if shape r=shape w && Z.equal a (coefficient w) then (
               (* w(k+j) meets r(k) iff x < a*j < y *)
               let x=Z.sub (Z.sub r.base.c w.base.c) w.count and y=Z.sub (Z.add r.base.c r.count) w.base.c in
               if Z.sign a=0 then Z.sign x<0 && Z.sign y>0
               else (
                 let lo,hi=if Z.sign a>0 then Z.succ (Z.fdiv x a),Z.pred (Z.cdiv y a)
                   else (let u=Z.neg a in Z.succ (Z.fdiv (Z.neg y) u),Z.pred (Z.cdiv (Z.neg x) u)) in
                 Z.leq (Z.max lo jlo) (Z.min hi jhi)))
             else if not (try disjoint_sites_refined line bounds (hull r) (hull w) with _->false) then (
               let hr=hull r and hw=hull w in
               if (has_param hr.base || has_param hw.base) && hr.base.terms<>hw.base.terms then (
                 incr disjoint_serial;
                 defer (Printf.sprintf "D:%s:%s:%d" (Z.to_string hr.count) (Z.to_string hw.count) !disjoint_serial,
                        combine line (-1) hw.base hr.base, Z.one);
                 false)
               else true)
             else false in
           if unproved then (
             if count>4096 then fail line "LOOP_RECORD_NOT_READY" (Printf.sprintf
               "a loop trip reads a record bit at %s ns (first-trip clock) that a later trip may still be producing (period %s ns); the loop has more than 4096 trips and is not partitioned"
               (Z.to_string tr) (Z.to_string period));
             diag_bump diag_partitions (Printf.sprintf "record-later-trip line %d" line);
             raise (split_request "record-later-trip" symbol (first+count/2))))))producers)reads in
   check ports.rreads (ports.rwrites @ ports.rdecodes);
   check ports.rraw ports.rwrites;
   later ports.rreads (ports.rwrites @ ports.rdecodes);
   later ports.rraw ports.rwrites;
   (* Rule U2 across trips (docs/design/VM_SOURCE_RECORD_ORDER.md, issue #37): a write of a source
      record cell on trip k is listed before every write of trip k+j (j >= 1), so where the two may
      meet it must be complete by trip k+j's start, origin + j*period, before which nothing of that
      trip is issued (a port's issue, as in the frame rule). A write complete by the next trip's
      start is in order for every j. Same shape and stride: the least j at which they meet decides
      (w1(k) = w1.c + a*k + [0, n1) meets w2(k+j) iff x < a*j < y, x = w1.c - w2.c - n2,
      y = w1.c + n1 - w2.c). Otherwise, when the whole-loop hulls are not apart: shapes that differ
      through a parameter are assumed apart and checked where the parameters are numbers; else the
      loop is partitioned, down to single trips, which the frame compares as statements (a loop of
      more than 4096 trips is refused). *)
   let src=List.filter (fun ((w:site),_)->starts "source" w.reg) ports.rwrites in
   List.iter (fun ((w1:site),t1)->List.iter (fun ((w2:site),_)->
     let by j=Z.leq t1 (Z.add origin (Z.mul j period)) in
     if w1.reg=w2.reg && not (by Z.one) then (
       let a=coefficient w1 in
       if shape w1=shape w2 && Z.equal a (coefficient w2) then (
         let x=Z.sub (Z.sub w1.base.c w2.base.c) w2.count and y=Z.sub (Z.add w1.base.c w1.count) w2.base.c in
         let last=Z.of_int (count-1) in
         let jmin=if Z.sign a=0 then (if Z.sign x<0 && Z.sign y>0 then Some Z.one else None)
           else (
             let lo,hi=if Z.sign a>0 then Z.succ (Z.fdiv x a),Z.pred (Z.cdiv y a)
               else (let u=Z.neg a in Z.succ (Z.fdiv (Z.neg y) u),Z.pred (Z.cdiv (Z.neg x) u)) in
             let lo=Z.max lo Z.one in if Z.leq lo (Z.min hi last) then Some lo else None) in
         match jmin with
         | Some j when not (by j) -> fail line "RECORD_NOT_READY" (Printf.sprintf
             "a source record bit is written out of the listing's order across loop trips: trip +0 completes its write at %s ns (first-trip clock), after trip +%s, which writes it again, starts at %s ns (period %s ns)"
             (Z.to_string t1) (Z.to_string j) (Z.to_string (Z.add origin (Z.mul j period))) (Z.to_string period))
         | _ -> ())
       else if not (try disjoint_sites_refined line bounds (hull w1) (hull w2) with _->false) then (
         let h1=hull w1 and h2=hull w2 in
         if (has_param h1.base || has_param h2.base) && h1.base.terms<>h2.base.terms then (
           incr disjoint_serial;
           defer (Printf.sprintf "D:%s:%s:%d" (Z.to_string h1.count) (Z.to_string h2.count) !disjoint_serial,
                  combine line (-1) h2.base h1.base, Z.one))
         else (
           if count>4096 then fail line "LOOP_RECORD_NOT_READY" (Printf.sprintf
             "a loop trip writes a source record bit, complete at %s ns (first-trip clock), that a later trip, started by then, may write again (period %s ns); the loop has more than 4096 trips and is not partitioned"
             (Z.to_string t1) (Z.to_string period));
           diag_bump diag_partitions (Printf.sprintf "source-write-order line %d" line);
           raise (split_request "source-write-order" symbol (first+count/2)))))) src) src)
(* A loop's external reads: every read of the body, over every trip.
   Review of fix A: a read covered by an earlier trip's write leaves the loop for every trip, as
   fix A makes a read covered inside one frame leave it: an enclosing producer may rewrite the bits
   between that trip's write and this trip's read. (The search for the first covering trip that
   this replaced had no effect on the result: it was computed and then ignored.) *)
let repeat_reads symbol first count origin last_trip reads =
 let coefficient s=Option.value ~default:Z.zero (List.assoc_opt symbol s.base.terms) in
 let range s a b =
   let k=coefficient s in
   let at=if Z.sign k>=0 then a else b-1 in
   {s with base={c=Z.add s.base.c (Z.mul k (Z.of_int at));terms=List.remove_assoc symbol s.base.terms};count=Z.add s.count (Z.mul (Z.abs k) (Z.of_int (b-a-1)))} in
 (* Fix R: the reads run from the first trip's first to the last trip's last. *)
 List.map(fun ((r:site),(tr,trl))->
   (range r first (first+count),(Z.sub tr origin,last_trip trl)))reads
(* A loop's findings ports (report only). A need of the body leaves for every trip: the hull of its
   cells, from the first trip's first read to the last trip's last. Except where an earlier trip
   produces the cells: a producer port of the body with the need's register, address shape and
   stride whose cells, j trips earlier, hold the need's cells, and which is complete before the
   need's first read j trips later (least j >= 1), leaves the need on the first j trips only.
   [period]: the time between two trips' starts, or a lower bound of it. A parity's outputs leave
   as the body's writes do.
   A pending syndrome write of the body leaves for every trip too, as the hull of its cells, from
   the first trip's write to the last trip's completion. Except where a later trip decodes the
   cells: a decode-input port of the body with the need's register, address shape and stride whose
   cells, j trips later, hold the need's cells, and whose last read j trips later is not before the
   write's completion (least j >= 1), leaves the need on the last j trips only. *)
let pf_repeat ?(every_trip=true) line bounds symbol first count period origin span last_trip (p:ports) =
  let coefficient (s:site)=Option.value ~default:Z.zero (List.assoc_opt symbol s.base.terms) in
  let shape (s:site)=List.remove_assoc symbol s.base.terms in
  let range (s:site) a b =
    let k=coefficient s in
    let at=if Z.sign k>=0 then a else b-1 in
    {s with base={c=Z.add s.base.c (Z.mul k (Z.of_int at));terms=shape s};count=Z.add s.count (Z.mul (Z.abs k) (Z.of_int (b-a-1)))} in
  (* Rule U1: a body piece's two gap sets ([gw], by site and time; pieces of one site and time keep
     the cells all of them leave); and every source write piece of the loop (each body piece over
     the trips, at its last trip's time, as [repeat_ports] lays it) with its own: of at most 64
     trips, trip by trip, the hull less the body piece's written cells on each trip; of more, the
     whole hull may be left unwritten when the piece leaves cells between its trips, has gaps or
     runs on some trips only, and its meets are known exactly only when it writes every cell of
     the hull. Past [gap_cap] runs the same. A loop whose trips may not all run writes no cell for
     certain. *)
  let own=Hashtbl.create 8 in
  List.iter (fun ((s:site),t,c,m,r)->Hashtbl.replace own (s,t) (match Hashtbl.find_opt own (s,t) with
      | None -> (c,m,r) | Some e -> pf_gap_merge s (c,m,r) e)) p.pf.gw;
  let entry (w:site) t=Option.value ~default:([],([],true),None) (Hashtbl.find_opt own (w,t)) in
  (* a piece of one residue class or case arm of this loop runs on those trips only *)
  let runs tag i=match tag with
    | Some (Classes (v,md,rho)) when v=symbol && md>0 -> ((first+i) mod md+md) mod md=rho
    | Some (Trips (v,l,o)) when v=symbol -> List.mem (first+i-o) l
    | _ -> true in
  (* an arm whose trips are not listed and whose selector may read this loop's symbol *)
  let varies tag=match tag with Some (Unknown None) -> true | Some (Unknown (Some l)) -> List.mem symbol l | _ -> false in
  let every tag=match tag with Some (Classes (v,_,_) | Trips (v,_,_)) -> v<>symbol | Some Mixed -> false | Some (Unknown _) -> not (varies tag) | None -> true in
  (* the first trip at or after trip i that a piece of this loop's trips runs on; None: it may run
     on every trip (untagged, [Mixed], or of another loop's trips) *)
  let sorted_trips=Hashtbl.create 4 in
  let next_run tag=match tag with
    | Some (Classes (v,md,rho)) when v=symbol && md>0 -> Some (fun i->i+((rho-(first+i)) mod md+md) mod md)
    | Some (Trips (v,l,o)) when v=symbol ->
      let a=match Hashtbl.find_opt sorted_trips l with
        | Some a -> a
        | None -> let a=Array.of_list (List.sort_uniq compare l) in Hashtbl.replace sorted_trips l a; a in
      let n=Array.length a and d=o-first in
      Some (fun i->let rec find lo hi=if lo>=hi then lo else let m=(lo+hi)/2 in if a.(m)+d>=i then find lo m else find (m+1) hi in
        let p=find 0 n in if p<n then a.(p)+d else max_int)
    | _ -> None in
  let gapped=List.filter_map (fun ((w:site),t)->
      if not (starts "source" w.reg) then None else
      let c,m,tag=entry w t in
      let hull=range w first (first+count) in
      let trips g=if count<=1 then Some (if runs tag 0 then List.map (fun s->range s first (first+count)) g else [hull])
        else if count<=64 && count*(List.length g+1)<=gap_cap then (
          let gs=pf_minus hull (List.concat (List.init count (fun i->
              if not (runs tag i) then [] else (let at s=range s (first+i) (first+i+1) in pf_minus (at w) (List.map at g))))) in
          if List.compare_length_with gs gap_cap<=0 then Some gs else None)
        else if g=[] && every tag && Z.leq (Z.abs (coefficient w)) w.count then Some [] else None in
      let cover=if every_trip && tag<>Some Mixed then Option.value ~default:[hull] (trips c) else [hull]
      and meet=match trips (fst m) with Some gs -> (gs,snd m && tag<>Some Mixed && every_trip && not (varies tag)) | None -> ([],false) in
      (* a tag of another loop's trips holds over this loop's trips too *)
      let tag=match tag with Some (Classes (v,_,_) | Trips (v,_,_)) when v=symbol -> None | _ -> tag in
      Some (hull,last_trip t,cover,meet,tag)) p.rwrites in
  if (p.pf==pf_none || (p.pf.nw=[] && p.pf.nd=[] && p.pf.np=[] && p.pf.nall=None && p.pf.dq=[])) then
    (if gapped=[] then pf_none else {pf_none with gw=gapped}) else
  try
    let table producers =
      let t=Hashtbl.create 16 in
      List.iter (fun (((w:site),_) as x)->let k=(w.reg,shape w,coefficient w) in
        Hashtbl.replace t k (x::Option.value ~default:[] (Hashtbl.find_opt t k))) producers;
      t in
    let need ~split ~writes producers (n:pf_need) =
      let a=coefficient n.nsite in
      (* trip k's cells n.c + a*k + [0, n.count) inside trip k-j's w.c + a*(k-j) + [0, w.count):
         -d <= a*j <= room - d, with d = n.c - w.c and room = w.count - n.count; and the producer of
         trip k-j complete by trip k's first read: tw <= nfirst + j*period *)
      let j=List.fold_left (fun best ((w:site),tw)->
          let d=Z.sub n.nsite.base.c w.base.c and room=Z.sub w.count n.nsite.count in
          if Z.sign room<0 then best else
          let cells=
            if Z.sign a=0 then (if Z.sign d>=0 && Z.leq d room then Some (Z.one,Z.of_int (count-1)) else None)
            else if Z.sign a>0 then Some (Z.cdiv (Z.neg d) a,Z.fdiv (Z.sub room d) a)
            else (let u=Z.neg a in Some (Z.cdiv (Z.sub d room) u,Z.fdiv d u)) in
          match cells with
          | None -> best
          | Some (jlo,jhi) ->
            let jt=if Z.leq tw n.nfirst then Z.one else if Z.sign period<=0 then Z.of_int count
              else Z.cdiv (Z.sub tw n.nfirst) period in
            let j=Z.max Z.one (Z.max jlo jt) in
            if Z.leq j jhi && Z.lt j (Z.of_int count) then (match best with Some b when Z.leq b j -> best | _ -> Some j)
            else best)
        None (Option.value ~default:[] (Hashtbl.find_opt producers (n.nsite.reg,shape n.nsite,a))) in
      let trips=match j with Some j -> Z.to_int j | None -> count in
      let nfirst=Z.sub n.nfirst origin and nlast=Z.add (Z.sub n.nlast origin) (if trips=count then span else Z.mul (Z.of_int (trips-1)) period) in
      (* Rule U1: the trips the need leaves on read their cells one after another; the hull over
         them is dense when the stride is not above the need's width. It stays firm while no write
         of the body may meet trip k's cells on an earlier of those trips, k - j (1 <= j < trips):
         of the need's address shape and stride, w(k-j) = w.c + a*(k-j) + [0, w.count) meets
         n.c + a*k + [0, n.count) iff x < a*j < y, x = w.c - n.c - n.count, y = w.c + w.count - n.c;
         of another, when the whole-loop hulls are not apart. *)
      let dense=n.ndense && (trips<=1 || Z.leq (Z.abs a) n.nsite.count) in
      (* a kept pair is of one trip: over the trips the need leaves on, both sides as hulls (apart
         as hulls, apart on every trip) *)
      let unless=List.map (fun (x,y)->(range x first (first+trips),range y first (first+trips))) n.nunless in
      let firm,unless=if not n.nfirm || trips<=1 || not (starts "source" n.nsite.reg) then n.nfirm,unless else (
        let hull=range n.nsite first (first+trips) in
        let formal (x:site) (y:site)=(has_param x.base || has_param y.base) && x.base.terms<>y.base.terms in
        let meets_same (w:site)=
          let x=Z.sub (Z.sub w.base.c n.nsite.base.c) n.nsite.count and y=Z.sub (Z.add w.base.c w.count) n.nsite.base.c in
          let last=Z.of_int (trips-1) in
          if Z.sign a=0 then Z.sign x<0 && Z.sign y>0
          else (
            let lo,hi=if Z.sign a>0 then Z.succ (Z.fdiv x a),Z.pred (Z.cdiv y a)
              else (let u=Z.neg a in Z.succ (Z.fdiv (Z.neg y) u),Z.pred (Z.cdiv (Z.neg x) u)) in
            Z.leq (Z.max lo Z.one) (Z.min hi last)) in
        let rec scan acc=function
          | [] -> Some acc
          | ((w:site),_,_)::rest when w.reg<>n.nsite.reg -> scan acc rest
          | ((w:site),_,_)::rest ->
            if shape w=shape n.nsite && Z.equal (coefficient w) a then (if meets_same w then None else scan acc rest)
            else (
              let hw=range w first (first+count) in
              if (try disjoint_sites_refined line bounds hw hull with Time_limit _ as e -> raise e | _ -> false) then scan acc rest
              else if formal hull hw then scan ((hull,hw)::acc) rest else None) in
        match scan unless writes with
        | Some l when List.compare_length_with l 16<=0 -> true,l
        | _ -> false,[]) in
      (* Against the body's writes on another trip k + j of the trips there are (k < trips,
         0 <= k + j < count, j <> 0; the reading statement's own write on its own trip, j = 0, is
         none of them): of the need's address shape and stride, w(k+j) meets n(k) iff X < a*j < Y,
         X = n.c - w.c - w.count, Y = n.c + n.count - w.c; of another, when the whole-loop hulls are
         not apart. One that may meet makes the need met ([nmet]). For a firm dense need, one on a
         later trip whose cells are known exactly, run or not, gives the cells of n(k) it writes
         ([nlater]): over the trips when they are dense, else on the first trip that holds them. A
         piece of some trips of this loop counts on those trips; one of another loop's trips may
         meet on every trip and gives none (that loop has not taken its trips yet). The body's
         [nlater] cells hold on every trip the need leaves on. *)
      let nmet,later=if not (starts "source" n.nsite.reg) then n.nmet,[] else (
        let want=firm && n.nread && n.ndense in
        let lo_all= -(trips-1) and hi_all=count-1 in
        let clamp z=Z.to_int (Z.max (Z.of_int (lo_all-1)) (Z.min z (Z.of_int (hi_all+1)))) in
        let ks j=(max 0 (-j),min (trips-1) (count-1-j)) in
        let one (met,later) ((w:site),x,tag)=
          if w.reg<>n.nsite.reg || (met && (not want || List.compare_length_with later later_cap>=0)) then (met,later)
          else if shape w=shape n.nsite && Z.equal (coefficient w) a then (
            let xx=Z.sub (Z.sub n.nsite.base.c w.base.c) w.count and yy=Z.sub (Z.add n.nsite.base.c n.nsite.count) w.base.c in
            let lo,hi=if Z.sign a=0 then (if Z.sign xx<0 && Z.sign yy>0 then lo_all,hi_all else 1,0)
              else (let lo,hi=if Z.sign a>0 then Z.succ (Z.fdiv xx a),Z.pred (Z.cdiv yy a)
                      else (let u=Z.neg a in Z.succ (Z.fdiv (Z.neg yy) u),Z.pred (Z.cdiv (Z.neg xx) u)) in
                    max lo_all (clamp lo),min hi_all (clamp hi)) in
            (* the first trip k that reads n(k) while the piece runs on trip k + j *)
            let next=next_run tag in
            let holds j=let k0,k1=ks j in
              if k0>k1 then None else (match next with
                | None -> Some k0
                | Some nx -> let i=nx (k0+j) in if i<=k1+j then Some (i-j) else None) in
            (* a trip the piece runs on among the trips k + j: for j < 0, [0, trips - 1 + j]; for
               j > 0, [j, min (trips - 1 + j, count - 1)]; united over the offsets *)
            let runs_in a b=a<=b && (match next with None -> true | Some nx -> nx a<=b) in
            let met=met || (lo<=min hi (-1) && runs_in 0 (trips-1+min hi (-1)))
                        || (max lo 1<=hi && runs_in (max lo 1) (min (trips-1+hi) (count-1))) in
            (* at most 64 offsets are looked at, from one with no trip to the next that may have one
               (the next trip the piece runs on, less the need's trips); fewer cells is the
               reporting side *)
            let rec gather steps j acc=if j>hi || steps>=64 || List.compare_length_with acc later_cap>=0 then acc else (
              match holds j with
              | None -> gather (steps+1) (match next with Some nx -> let i=nx j in if i=max_int then hi+1 else max (j+1) (i-(trips-1)) | None -> hi+1) acc
              | Some k0 ->
                let c=Z.max n.nsite.base.c (Z.add w.base.c (Z.mul a (Z.of_int j))) in
                let s={n.nsite with base={n.nsite.base with c};top=None;
                       count=Z.sub (Z.min (Z.add n.nsite.base.c n.nsite.count) (Z.add (Z.add w.base.c w.count) (Z.mul a (Z.of_int j)))) c} in
                let s=if next=None && Z.leq (Z.abs a) s.count then range s first (first+snd (ks j)+1) else range s (first+k0) (first+k0+1) in
                gather (steps+1) (if Z.sign a=0 then hi+1 else j+1) ((s,if next=None then tag else None)::acc)) in
            (met,if want && x then gather 0 (max lo 1) later else later))
          else (met || not (try disjoint_sites_refined line bounds (range w first (first+count)) (range n.nsite first (first+trips))
                            with Time_limit _ as e -> raise e | _ -> false),later) in
        let met,later=List.fold_left one (n.nmet,[]) writes in
        let inner=List.filter_map (fun ((s:site),g)->match next_run g with
            | None when varies g -> None
            | None -> Some ((if Z.leq (Z.abs (coefficient s)) s.count then range s first (first+trips) else range s first (first+1)),g)
            | Some nx -> let k=nx 0 in if k<trips then Some (range s (first+k) (first+k+1),None) else None) n.nlater in
        met,List.filteri (fun i _->i<later_cap) (later @ inner)) in
      if split && not dense && n.ndense && trips<=64 && starts "source" n.nsite.reg then
        (* a strided need of few trips leaves trip by trip, each dense, each with the hull's window
           (a step loop's [period] is its body's width, which a step may be shorter than) *)
        List.init trips (fun i->{n with nsite=range n.nsite (first+i) (first+i+1);nfirst;nlast;ndense=true;nfirm=firm;nunless=unless;nmet;nlater=later})
      else [{n with nsite=range n.nsite first (first+trips);nfirst;nlast;ndense=dense;nfirm=firm;nunless=unless;nmet;nlater=later}] in
    let pending inputs (n:pf_need) =
      let a=coefficient n.nsite in
      (* trip k's cells n.c + a*k + [0, n.count) inside trip k+j's w.c + a*(k+j) + [0, w.count):
         d - room <= a*j <= d, with d = n.c - w.c and room = w.count - n.count; and trip k+j's last
         read not before trip k's completion: tl + j*period >= nlast *)
      let j=List.fold_left (fun best ((w:site),(_,tl))->
          let d=Z.sub n.nsite.base.c w.base.c and room=Z.sub w.count n.nsite.count in
          if Z.sign room<0 then best else
          let cells=
            if Z.sign a=0 then (if Z.sign d>=0 && Z.leq d room then Some (Z.one,Z.of_int (count-1)) else None)
            else if Z.sign a>0 then Some (Z.cdiv (Z.sub d room) a,Z.fdiv d a)
            else (let u=Z.neg a in Some (Z.cdiv (Z.neg d) u,Z.fdiv (Z.sub room d) u)) in
          match cells with
          | None -> best
          | Some (jlo,jhi) ->
            let jt=if Z.geq tl n.nlast then Z.one else if Z.sign period<=0 then Z.of_int count
              else Z.cdiv (Z.sub n.nlast tl) period in
            let j=Z.max Z.one (Z.max jlo jt) in
            if Z.leq j jhi && Z.lt j (Z.of_int count) then (match best with Some b when Z.leq b j -> best | _ -> Some j)
            else best)
        None (Option.value ~default:[] (Hashtbl.find_opt inputs (n.nsite.reg,shape n.nsite,a))) in
      let trips=match j with Some j -> Z.to_int j | None -> count in
      {n with nsite=range n.nsite (first+count-trips) (first+count);
       nfirst=Z.add (Z.sub n.nfirst origin) (Z.mul (Z.of_int (count-trips)) period);
       nlast=Z.add (Z.sub n.nlast origin) span} in
    (* rule U1: a body piece that runs on every trip covers an earlier trip's need less the cells
       it may leave unwritten; a piece meets another trip's need less the cells it writes in no
       execution (all of them, not known exactly, when the VM cannot tell), with its trips *)
    let producers=List.concat_map (fun (((w:site),t) as x)->match entry w t with
        | [],_,None -> [x]
        | c,_,tag -> if every tag then List.map (fun s->(s,t)) (pf_minus w c) else []) p.rwrites
    and meeting=List.concat_map (fun ((w:site),t)->let _,(m,x),tag=entry w t in
        List.map (fun s->(s,x && tag<>Some Mixed && not (varies tag),tag)) (pf_minus w m)) p.rwrites in
    let nw=if p.pf.nw=[] then [] else (let t=table producers in
      List.concat_map (need ~split:true ~writes:meeting t) p.pf.nw)
    and nd=if p.pf.nd=[] then [] else (let t=table (p.rdecodes @ p.pf.dq) in List.concat_map (need ~split:false ~writes:[] t) p.pf.nd)
    and np=if p.pf.np=[] then [] else (let t=table p.rraw in List.map (pending t) p.pf.np) in
    (* a body that carries the mark: so does the loop, whose write port is the body's over the trips *)
    {nw=pf_compact nw;nd=pf_compact nd;np=pf_compact (pf_unite np);nall=p.pf.nall;
     dq=List.map (fun (s,t)->(range s first (first+count),Z.add (Z.sub t origin) span)) p.pf.dq;gw=gapped}
  with Time_limit _ as e -> raise e | _ -> incr pf_lost; pf_none
(* Protocol finding `record_overwrite` across a loop's trips (report only): a write port of the
   body (not of a `source` register) whose stride is below its width is written again on every
   later trip, on width - stride cells. The body's ports of one register and address shape are
   united first; ports of different shapes are not compared. *)
let pf_repeat_overwrites line symbol count (p:ports) =
  if count<=1 || p.rwrites=[] then Z.zero else
  try
    (* [again]: the cells of the first such port that the next trip writes again (the report's `first`) *)
    let again=ref [] in
    let n=List.fold_left (fun n (s:site)->
        if starts "source" s.reg || is_frame_reg s.reg then n else
        let c=Option.value ~default:Z.zero (List.assoc_opt symbol s.base.terms) in
        let k=Z.abs c in
        if Z.lt k s.count then (
          if pf_tracing then (let key=(1,line,s.reg^" across trips") in
            Hashtbl.replace pf_lines key (Z.succ (Option.value ~default:Z.zero (Hashtbl.find_opt pf_lines key))));
          if !again=[] then again:=[{s with base={s.base with c=if Z.sign c>0 then Z.add s.base.c k else s.base.c};count=Z.sub s.count k;top=None}];
          Z.add n (Z.mul (Z.of_int (count-1)) (Z.sub s.count k)))
        else n)
      Z.zero (merge_sites 0 (List.map fst p.rwrites)) in
    if Z.sign n>0 then pf_first_at 1 line !again;
    n
  with Time_limit _ as e -> raise e | _ -> Z.zero
(* Protocol finding `record_rewritten_before_read` across a loop's trips (report only).
   In the order the program is written in, every statement of trip i comes before every statement
   of trip i+j. Where trips overlap in time, a later trip's producer of record cells can be
   complete before an earlier trip reads those cells: that read then sees the later trip's value.
   A producer still in progress at the read is the refusing check's matter ([repeat_record_check],
   Fix R: refused, or the loop cut to single trips); this counts the later trips that check
   leaves alone, those complete by the read's first time (trip i+j's producer is complete j
   periods after trip i's).
   Per read port of the body (a value read or a decode's raw read; not of a `source` register)
   and per trip i: the cells of the read on trip i that a write port (for a value read also a
   decode port) of the same register and address shape holds on a trip i+j that is complete by
   then, each cell once. The ports' strides may differ. Where the strides are the read's, what
   a trip meets depends only on how many trips follow it: the trips with enough followers are
   counted once and multiplied. More than 4096 trips with another stride, or more pieces than
   the budget: the read's own bits on every trip that has a later one. Ports of different
   address shapes are not compared. The body's own producers before the read are not looked
   at (ports have no order): the count leans up. A loop cut into regions is counted region by
   region here, and region against region by the frame ([check_records]). *)
let pf_repeat_rewrites ?(modulus=1) line symbol first count period (p:ports) =
  let p=if not !frame_table_on then p else
    (let keep l=List.filter (fun ((s:site),_)->not (is_frame_reg s.reg)) l in
     {p with rreads=keep p.rreads;rraw=keep p.rraw;rwrites=keep p.rwrites}) in
  if count<=1 || (p.rwrites=[] && p.rdecodes=[]) then Z.zero,false else
  try
    let coefficient (s:site)=Option.value ~default:Z.zero (List.assoc_opt symbol s.base.terms) in
    let shape (s:site)=List.remove_assoc symbol s.base.terms in
    let last=first+count-1 in
    let again=ref [] and budget=ref 200_000 and uncompared=ref false in
    let per_read value total ((r:site),(tr,_)) =
      if Z.sign r.count<=0 then total else
      let ar=coefficient r in
      (* the read on trip i against [w] on trip i+j: [w] starts Y = (w.c - r.c) + (aw - ar)*i + aw*j
         cells after the read, so Y is w.c - r.c modulo gcd(aw - ar, aw); the two meet iff
         -wn < Y < rn (the same difference and window as [apart_by_residue]) *)
      let never_meet (w:site) aw =
        let g=Z.gcd (Z.abs (Z.sub aw ar)) (Z.abs aw) in
        Z.sign g>0 && (
          let lo=Z.succ (Z.neg w.count) in
          Z.geq (Z.add lo (Z.erem (Z.sub (Z.sub w.base.c r.base.c) lo) g)) r.count) in
      let producers=List.filter_map (fun ((w:site),tw) ->
          (* a port of ANOTHER address shape that a later trip completes by the read is left out
             ([pf_uncompared]); with the rule on, where a parameter tells the shapes apart, the
             two whole-loop hulls are taken as apart under an obligation ([repeat_record_check]
             does so for a producer in progress), and otherwise the loop is cut ([uncompared]) *)
          if w.reg=r.reg && shape w<>shape r && Z.sign w.count>0
             && (if Z.sign period=0 then Z.leq tw tr else Z.sign (Z.fdiv (Z.sub tr tw) period)>0) then (
            let hull (x:site) =
              let k=coefficient x in
              {x with base={c=Z.add x.base.c (Z.mul k (Z.of_int (if Z.sign k>=0 then first else last)));terms=shape x};
                count=Z.add x.count (Z.mul (Z.abs k) (Z.of_int (count-1)));top=None} in
            let hr=hull r and hw=hull w in
            (* any trip of the read against any trip of [w]: the two indices are free, so the
               difference of the addresses is fixed modulo the gcd of both strides and of the
               other symbols' coefficients (a hull has lost that) *)
            let never =
              let d=combine line (-1) w.base r.base in
              let g=List.fold_left (fun g (v,k)->if v=symbol then g else Z.gcd g (Z.abs k))
                  (Z.gcd (Z.abs ar) (Z.abs (coefficient w))) d.terms in
              Z.sign g>0 && (
                let lo=Z.succ (Z.neg w.count) in
                Z.geq (Z.add lo (Z.erem (Z.sub d.c lo) g)) r.count) in
            if never then ()
            else if !record_order && List.exists (fun (v,_)->is_param v) (combine line (-1) hw.base hr.base).terms then (
              let apart_under_obligation (x:site) (y:site) =
                incr disjoint_serial;
                defer (Printf.sprintf "D:%s:%s:%d" (Z.to_string x.count) (Z.to_string y.count) !disjoint_serial,
                       combine line (-1) y.base x.base, Z.one) in
              (* a small loop: trip by trip, the read of trip i and [w] of each later trip; else the hulls *)
              if count<=16 then (
                let at (x:site) i={x with base={c=Z.add x.base.c (Z.mul (coefficient x) (Z.of_int i));terms=shape x};top=None} in
                for i=first to last-1 do for i'=i+1 to last do
                  if (if Z.sign period=0 then true else Z.leq (Z.add tw (Z.mul period (Z.of_int (i'-i)))) tr)
                  then apart_under_obligation (at r i) (at w i') done done)
              else apart_under_obligation hr hw)
            else (
              incr pf_uncompared; uncompared:=true;
              if pf_tracing then (
                let key=(3,line,r.reg^" across trips, a port of another address shape") in
                Hashtbl.replace pf_lines key (Z.succ (Option.value ~default:Z.zero (Hashtbl.find_opt pf_lines key))))));
          if w.reg<>r.reg || shape w<>shape r || Z.sign w.count<=0 then None else
          (* the later trips whose producer is complete by the read: j <= jmax *)
          let jmax=if Z.sign period=0 then (if Z.leq tw tr then Z.of_int (count-1) else Z.zero)
            else Z.min (Z.of_int (count-1)) (Z.fdiv (Z.sub tr tw) period) in
          if Z.sign jmax<=0 || never_meet w (coefficient w) then None else Some (w,coefficient w,jmax))
          (if value then p.rwrites @ p.rdecodes else p.rwrites) in
      if producers=[] then total else
      (* the later trips j of [w] that meet the read of trip [i]: aw*j in (d - wn, d + rn), d how
         far the read of trip i starts after [w] of trip i; all j where aw = 0 *)
      let reach i ((w:site),aw,jmax) =
        let zi=Z.of_int i in
        let rlo=Z.add r.base.c (Z.mul ar zi) and wlo=Z.add w.base.c (Z.mul aw zi) in
        let d=Z.sub rlo wlo in
        let x=Z.sub d w.count and y=Z.add d r.count in
        if Z.sign aw=0 then (if Z.sign x<0 && Z.sign y>0 then Some (Z.one,Z.one) else None)
        else (
          let jlo,jhi=if Z.sign aw>0 then Z.succ (Z.fdiv x aw),Z.pred (Z.cdiv y aw)
            else (let u=Z.neg aw in Z.succ (Z.fdiv (Z.neg y) u),Z.pred (Z.cdiv (Z.neg x) u)) in
          let jlo=Z.max Z.one jlo and jhi=Z.min jmax jhi in
          if Z.gt jlo jhi then None else Some (jlo,jhi)) in
      (* the cells of the read on trip [i] that later trips hold by then *)
      let trip i =
        let zi=Z.of_int i and room=Z.of_int (last-i) in
        let rlo=Z.add r.base.c (Z.mul ar zi) in
        let rhi=Z.add rlo r.count in
        let ivs=List.fold_left (fun acc (((w:site),aw,_) as port) ->
            match reach i port with
            | None -> acc
            | Some (jlo,jhi) ->
              let jhi=Z.min jhi room in
              if Z.gt jlo jhi then acc else (
                if Z.gt (Z.sub jhi jlo) (Z.of_int !budget) then raise Exit;
                let wlo=Z.add w.base.c (Z.mul aw zi) in
                let acc=ref acc and j=ref jlo in
                while Z.leq !j jhi do
                  let a=Z.max rlo (Z.add wlo (Z.mul aw !j)) and b=Z.min rhi (Z.add (Z.add wlo (Z.mul aw !j)) w.count) in
                  if Z.lt a b then (decr budget; acc:=(a,b):: !acc);
                  j:=Z.succ !j
                done;
                if !budget<0 then raise Exit;
                !acc))
          [] producers in
        match List.sort (fun (a,_) (b,_)->Z.compare a b) ivs with
        | [] -> Z.zero
        | (a0,b0)::rest ->
          if !again=[] then again:=[{r with base={c=a0;terms=shape r};count=Z.sub b0 a0;top=None}];
          fst (List.fold_left (fun (n,top) (a,b)->
              if Z.leq b top then n,top else Z.add n (Z.sub b (Z.max a top)),b) (Z.sub b0 a0,b0) rest) in
      let sum a b=let n=ref Z.zero in for i=a to b do n:=Z.add !n (trip i) done; !n in
      let bits=
        try
          if List.for_all (fun (_,aw,_)->Z.equal aw ar) producers then (
            (* one stride: with [need] or more trips after it, a trip meets what the first does *)
            let need=List.fold_left (fun m port->match reach first port with
                | Some (_,jhi) -> max m (Z.to_int jhi) | None -> m) 0 producers in
            if need=0 then Z.zero
            else if need>=count then sum first (last-1)
            else Z.add (Z.mul (Z.of_int (count-need)) (trip first)) (sum (last-need+1) (last-1)))
          else if count>4096 then raise Exit
          else sum first (last-1)
        with Exit -> Z.mul (Z.of_int (count-1)) r.count in
      Z.add total (Z.min bits (Z.mul (Z.of_int (count-1)) r.count)) in
    let n=List.fold_left (per_read false) (List.fold_left (per_read true) Z.zero p.rreads) p.rraw in
    (* A region walked by residue classes of the index: its body's ports are every class's, with
       no word of which trip is of which class, so the trips above were compared as if each ran
       every class's statements. That can only add: 0 is 0. Above 0 nothing is counted; the pair
       is left out ([pf_uncompared]) and, with the rule, the loop is cut. *)
    if modulus>1 && Z.sign n>0 then (
      incr pf_uncompared;
      if pf_tracing then (let key=(3,line,"across trips of a loop walked by residue classes") in
        Hashtbl.replace pf_lines key (Z.succ (Option.value ~default:Z.zero (Hashtbl.find_opt pf_lines key))));
      Z.zero,true)
    else
    if Z.sign n>0 then (
      if pf_tracing then (let key=(2,line,"across trips") in
        Hashtbl.replace pf_lines key (Z.succ (Option.value ~default:Z.zero (Hashtbl.find_opt pf_lines key))));
      pf_first_at 2 line !again;
      n,true)
    else n,!uncompared
  with Time_limit _ as e -> raise e | _ -> Z.zero,false
let repeat_ports ?span ?horizon ?(exact_trips=false) ?(every_trip=true) line bounds symbol first count period width origin stop ports =
 let coefficient s=Option.value ~default:Z.zero (List.assoc_opt symbol s.base.terms) in
 let hull s=loop_hull_site symbol first count s in
 (* Step W: a triangular loop (relational upper bound hi, affine) ends trip hi - 1's band at
    base(hi - 1) + count; for a positive stride the whole hull lies below it. *)
 let triangular_top s =
   let k=coefficient s in
   if Z.sign k<=0 then None else
   match Hashtbl.find_opt relational symbol with
   | None -> None
   | Some (_,hi_p) -> (match affine_of_poly hi_p with
     | None -> None
     | Some hi ->
       let rest={s.base with terms=List.remove_assoc symbol s.base.terms} in
       Some (combine line 1 (combine line 1 rest (scale line k (combine line (-1) hi (scalar 1)))) (scalar_z s.count))) in
 let private_hull s=let h=hull s in match triangular_top s with Some tp -> {h with top=Some tp} | None -> h in
 if count>1 then (
   (* Independence is checked by a single enclosing private interval per common
      translation. This is sufficient, conservative, and constant in trip count. *)
   let groups=Hashtbl.create 8 in
   List.iter(fun s->let k=coefficient s in
     let key=s.reg,List.remove_assoc symbol s.base.terms,k in
     let stop=Z.add s.base.c s.count in
     let a,b=Option.value ~default:(s.base.c,stop) (Hashtbl.find_opt groups key) in
     Hashtbl.replace groups key (Z.min a s.base.c,Z.max b stop))ports.private_names;
   Hashtbl.iter(fun(_,_,k)(a,b)->if Z.lt (Z.abs k) (Z.sub b a) then
     fail line "LOOP_PRIVATE_ALIAS" "loop iterations reuse private allocation identities")groups;
   (* Fix G. The test above compares a stride group with itself only. An identity allocated on one
      trip must also differ from every identity another group allocates, and from every input or
      consumed allocation another group touches, on every OTHER trip, whatever the times: a retired
      identity is never reused and a live one never allocated again (the frame checker makes the
      same-trip comparison). A band is a group's sites on trip i: k*i + (other symbols) + [a, b).
      For two bands of one register, d(i, j) = k2*j - k1*i + (a2 - a1) is where band 2 on trip j
      starts after band 1 on trip i; they are apart iff d >= w1 or d <= -w2 (w = b - a).
        same other symbols:
          1. the interval of d over the box of trips decides, or
          2. equal strides: d = k*t + (a2 - a1) with t = j - i, 0 < |t| < trips; the integers t that
             would bring the bands together are found exactly, or
          3. unequal strides: for each trip i the trips j that would meet it form an interval,
             found exactly (at most 65,536 trips); above that only the divisibility test
             (d is a2 - a1 modulo gcd(k1, k2)).
        other symbols differ: the bands' hulls over the whole loop must be apart over the region
          (box, then the triangular refinement); if a parameter decides, that is assumed and
          checked where the parameters are concrete, as the borrowed groups are; if enclosing
          loop indices decide, those loops are asked to partition.
      A pair not shown apart is not refused here: bands are hulls and may meet where no two sites
      do. The loop is partitioned in its own index (the request every dependent quantity makes),
      down to single trips, whose identities the frame checker compares as it does written-out
      statements. *)
   let n=Z.of_int count and f=Z.of_int first in
   let last=Z.add f (Z.pred n) in
   let bands sites =
     let t=Hashtbl.create 8 in
     List.iter(fun s->if Z.sign s.count>0 then (
       let key=s.reg,List.remove_assoc symbol s.base.terms,coefficient s in
       let stop=Z.add s.base.c s.count in
       let a,b=Option.value ~default:(s.base.c,stop) (Hashtbl.find_opt t key) in
       Hashtbl.replace t key (Z.min a s.base.c,Z.max b stop)))sites;
     Hashtbl.fold(fun key (a,b) acc->(key,a,b)::acc) t [] in
   let undecided () = fail line "NONUNIFORM_LOOP" (Printf.sprintf
     "allocation identities of two address shapes cannot be shown distinct across trips: the allocation layout varies with a loop index [%s]" symbol) in
   let apart ((reg1,t1,k1),a1,b1) ((reg2,t2,k2),a2,b2) =
     if reg1=reg2 then (
       let w1=Z.sub b1 a1 and w2=Z.sub b2 a2 in
       let range k=if Z.sign k>=0 then Z.mul k f,Z.mul k last else Z.mul k last,Z.mul k f in
       if t1=t2 then (
         let delta=Z.sub a2 a1 in
         let lo1,hi1=range k1 and lo2,hi2=range k2 in
         if Z.geq (Z.add (Z.sub lo2 hi1) delta) w1 || Z.leq (Z.add (Z.sub hi2 lo1) delta) (Z.neg w2) then ()
         else if Z.equal k1 k2 then (
           if Z.sign k1=0 then undecided ();
           (* -w2 < kk*t + delta < w1 for some integer t, 0 < |t| <= n - 1 (t and -t both range) *)
           let kk=Z.abs k1 and m=Z.pred n in
           let meets delta =
             let tlo=Z.max (Z.succ (Z.fdiv (Z.sub (Z.neg w2) delta) kk)) Z.one
             and thi=Z.min (Z.pred (Z.cdiv (Z.sub w1 delta) kk)) m in
             Z.leq tlo thi in
           (* t > 0 as written; t < 0 is t' = -t > 0 with kk*t' - delta in (-w1, w2) *)
           let meets_neg =
             let tlo=Z.max (Z.succ (Z.fdiv (Z.add (Z.neg w1) delta) kk)) Z.one
             and thi=Z.min (Z.pred (Z.cdiv (Z.add w2 delta) kk)) m in
             Z.leq tlo thi in
           if meets delta || meets_neg then undecided ())
         else if count<=65536 then (
           let i=ref f in
           while Z.leq !i last do
             let c=Z.sub delta (Z.mul k1 !i) in   (* -w2 < k2*j + c < w1 *)
             (if Z.sign k2=0 then (if Z.gt c (Z.neg w2) && Z.lt c w1 then undecided ())
              else (
                let kk=Z.abs k2 in
                let jlo,jhi=if Z.sign k2>0
                  then Z.succ (Z.fdiv (Z.sub (Z.neg w2) c) kk),Z.pred (Z.cdiv (Z.sub w1 c) kk)
                  else Z.succ (Z.fdiv (Z.sub c w1) kk),Z.pred (Z.cdiv (Z.add c w2) kk) in
                let jlo=Z.max jlo f and jhi=Z.min jhi last in
                if Z.leq jlo jhi && not (Z.equal jlo !i && Z.equal jhi !i) then undecided ()));
             i:=Z.succ !i
           done)
         else (
           let g=Z.gcd (Z.abs k1) (Z.abs k2) in
           (* d is delta modulo g: the least such value above -w2 *)
           let v=Z.add (Z.succ (Z.neg w2)) (Z.erem (Z.sub delta (Z.succ (Z.neg w2))) g) in
           if Z.lt v w1 then undecided ()))
       else (
         let over k a w={reg=reg1;base={c=Z.add a (fst (range k));terms=[]};count=Z.add w (Z.mul (Z.abs k) (Z.pred n));top=None} in
         let h1={(over k1 a1 w1) with base={c=Z.add a1 (fst (range k1));terms=t1}}
         and h2={(over k2 a2 w2) with base={c=Z.add a2 (fst (range k2));terms=t2}} in
         if not (try disjoint_sites_refined line bounds h1 h2 with Error _ -> false) then (
           if has_param h1.base || has_param h2.base then (
             incr disjoint_serial;
             defer (Printf.sprintf "E:%s:%s:%d" (Z.to_string h1.count) (Z.to_string h2.count) !disjoint_serial,
                    combine line (-1) h2.base h1.base, Z.one))
           else (
             (* The shapes differ in enclosing loop indices: with those indices numbers the two
                bands have the same other symbols and the exact tests above apply. Ask the
                enclosing loops to partition; with none to ask, this loop. *)
             let d=combine line (-1) {c=Z.zero;terms=t2} {c=Z.zero;terms=t1} in
             match List.filter (fun v -> List.mem_assoc v bounds) (List.map fst d.terms) with
             | [] -> undecided ()
             | outer -> fail line "NONUNIFORM_LOOP" (Printf.sprintf
                 "allocation identities of two address shapes cannot be shown distinct across trips: the allocation layout varies with a loop index [%s]"
                 (String.concat "," outer)))))) in
   let allocated=bands ports.private_names in
   List.iteri(fun i x->List.iteri(fun j y->if i<j then apart x y)allocated)allocated;
   let touched=bands ports.consumed @ bands ports.borrowed in
   List.iter(fun x->List.iter(fun y->apart x y)touched)allocated;
   repeat_record_check line bounds symbol first count period width origin ports;
   let wins=ports.windows @ List.map(fun s->(s,origin,stop))ports.unwindowed in
   if Z.lt period width && wins<>[] then (
     (* Time-resolved (v41): a piece that two overlapping trips both use must
        be used at disjoint times; pieces of different shapes need disjoint
        whole-loop hulls. *)
     let overlap=if Z.sign period=0 then count else
       (let o=Z.cdiv width period in if Z.lt o (Z.of_int count) then Z.to_int o else count) in
     (* Each window's shape without the loop index, stride and whole-loop hull, computed once
        rather than once per pair (all three are pure functions of the window's site). *)
     let wins=List.map(fun (s,f,l)->(s,f,l,List.remove_assoc symbol s.base.terms,coefficient s,hull s))wins in
     List.iter(fun (s1,f1,l1,t1,a1,x)->List.iter(fun (s2,f2,l2,t2,a2,y)->
       if s1.reg=s2.reg then (
         if t1=t2 && Z.equal a1 a2 then (
           let clash j=
             let c1=s1.base.c and c2=Z.add s2.base.c (Z.mul a1 (Z.of_int j)) in
             Z.lt c1 (Z.add c2 s2.count) && Z.lt c2 (Z.add c1 s1.count) &&
             (let jp=Z.mul period (Z.of_int j) in
              not (Z.geq (Z.add jp f2) l1)) in
           let jlo,jhi=if Z.sign a1=0 then 1,overlap-1 else (
             (* c1 - c2 - n2 < a*j < c1 + n1 - c2 *)
             let x=Z.sub (Z.sub s1.base.c s2.base.c) s2.count and y=Z.sub (Z.add s1.base.c s1.count) s2.base.c in
             let a=a1 in
             let lo,hi=if Z.sign a>0 then Z.fdiv x a,Z.cdiv y a else Z.fdiv y a,Z.cdiv x a in
             let clamp z=Z.to_int (Z.min (Z.max z Z.zero) (Z.of_int overlap)) in
             let lo=clamp lo and hi=clamp hi in
             max 1 lo,min (overlap-1) hi) in
           for j=jlo to jhi do
             if clash j then fail line "LOOP_BORROW_OVERLAP" "overlapping loop trips use a shared input at the same time"
           done)
         else (
           (* Disjoint for every value the enclosing bounds allow. *)
           if not (try disjoint_sites_refined line bounds x y with _ -> false) then (
             if (has_param x.base || has_param y.base) && x.base.terms<>y.base.terms then (
               (* Shapes that differ through a parameter: overlapping for every parameter value
                  refuses now; otherwise assumed disjoint and checked where the parameters are
                  concrete (as record bands are). One obligation per unordered pair. *)
               let d=combine line (-1) y.base x.base in
               let lo,hi=interval line bounds d in
               if Z.gt lo (Z.neg y.count) && Z.lt hi x.count then
                 fail line "LOOP_BORROW_OVERLAP" "overlapping loop frames borrow inputs that overlap for every parameter value";
               if compare (x.base,x.count) (y.base,y.count) < 0 then (
                 let shown (z:site)=Printf.sprintf "%s[%s%s] (%s qubits)" z.reg
                   (String.concat "" (List.map (fun (v,k)->Z.to_string k^"*"^v^" + ") z.base.terms)) (Z.to_string z.base.c) (Z.to_string z.count) in
                 let before=Hashtbl.length borrow_ids in
                 let id=borrow_id line (Printf.sprintf "%s and %s (loop at line %d)" (shown x) (shown y) line) in
                 diag_bump diag_partitions (Printf.sprintf "borrow-defer line %d (%s)" line (if Hashtbl.length borrow_ids>before then "new" else "repeat"));
                 incr disjoint_serial;
                 defer (Printf.sprintf "B#%d:%s:%s:%d" id (Z.to_string x.count) (Z.to_string y.count) !disjoint_serial, d, Z.one)))
             else fail line "LOOP_BORROW_OVERLAP" "overlapping loop frames borrow inputs whose shapes intersect"))))wins)wins);
   if false then (
     let groups=Hashtbl.create 8 in
     List.iter(fun s->let k=coefficient s in
       if Z.equal k Z.zero then
         fail line "LOOP_BORROW_OVERLAP" "overlapping loop frames borrow the same input on every trip";
       let key=s.reg,List.remove_assoc symbol s.base.terms,k in
       let stop=Z.add s.base.c s.count in
       let a,b=Option.value ~default:(s.base.c,stop) (Hashtbl.find_opt groups key) in
       Hashtbl.replace groups key (Z.min a s.base.c,Z.max b stop))ports.borrowed;
     Hashtbl.iter(fun(_,_,k)(a,b)->if Z.lt (Z.abs k) (Z.sub b a) then
       fail line "LOOP_BORROW_OVERLAP" "overlapping loop frames borrow inputs that alias across trips")groups;
     let hulls=Hashtbl.fold(fun(reg,terms,k)(a,b) acc->
       let offset=Z.mul k (Z.of_int (if Z.sign k>=0 then first else first+count-1)) in
       {reg;base={c=Z.add a offset;terms};count=Z.add (Z.sub b a) (Z.mul (Z.abs k) (Z.of_int (count-1)));top=None}::acc)groups [] in
     List.iteri(fun i x->List.iteri(fun j y->
       if i<j && x.reg=y.reg && not(x.base.terms=y.base.terms &&
            (Z.leq (Z.add x.base.c x.count) y.base.c || Z.leq (Z.add y.base.c y.count) x.base.c)) then
         fail line "LOOP_BORROW_OVERLAP" "overlapping loop frames borrow inputs whose stride groups intersect")hulls)hulls));
 let exact=List.rev_map(fun s->
   if count>1 && not(Z.equal (Z.abs(coefficient s)) s.count) then
     fail line "NONCONTIGUOUS_RETURN" "transferred loop allocations must form an exact contiguous interval";
   hull s) in
 let span=match span with Some s->s | None->Z.mul (Z.of_int (max 0 (count-1))) period in
 (* [horizon]: every trip of a step loop has ended by it, whatever its steps *)
 let last_trip t=let x=Z.add (Z.sub t origin) span in match horizon with Some h -> Z.min x h | None -> x in
 {borrowed=merge_sites line (List.rev_map hull ports.borrowed);returned=merge_sites line (exact ports.returned);
  consumed=merge_sites line (exact ports.consumed);
  private_names=merge_sites line (List.rev_map private_hull ports.private_names);
  windows=List.map(fun (s,f,l)->(hull s,Z.sub f origin,last_trip l))
    (ports.windows @ List.map(fun s->(s,origin,stop))ports.unwindowed);
  unwindowed=[];
  rreads=repeat_reads symbol first count origin last_trip ports.rreads;
  rraw=repeat_reads symbol first count origin last_trip ports.rraw;
  rwrites=List.map(fun (s,t)->(hull s,last_trip t))ports.rwrites;
  fw=(if ports.fw=[] then [] else
     (* every trip's window, where trips start at multiples of a declared period, while they are few; else
        their hull *)
     if exact_trips && count<=64 then
       fw_compact (List.concat_map (fun (i,c)->List.init count (fun j->
         let at=Z.mul (Z.of_int j) period in Z.add (Z.sub i origin) at,Z.add (Z.sub c origin) at)) ports.fw)
     else fw_compact (List.map (fun (i,c)->Z.sub i origin,last_trip c) ports.fw));
  rdecodes=List.map(fun (s,t)->(hull s,last_trip t))ports.rdecodes;
  pf=(let p=pf_repeat ~every_trip line bounds symbol first count period origin span last_trip ports in
      (* rule U1: a trip that may not run reads nothing for certain (a count charged at its upper
         end, a trip count that varies over the region) *)
      if every_trip || p.nw=[] then p else {p with nw=List.map (fun (n:pf_need)->{n with nread=false}) p.nw})}
(* Additional exact interval check for a straight-line root scope. No qubit
   enumeration; structured programs use the compositional checker above. *)
let check_flat_lifetimes initial actions =
  let live=ref (if initial=0 then [] else ["data",Z.zero,Z.of_int initial,Z.zero]) and history=ref [] in
  let range line s = let base=constant_z line "physical address" s.base in s.reg,base,Z.add base s.count in
  let overlaps (r,a,b) (r2,c,d,_) = r=r2 && Z.lt a d && Z.lt c b in
  let cover line time (r,a,b) =
    let pieces=List.filter(overlaps(r,a,b))!live |> List.sort(fun(_,x,_,_)(_,y,_,_)->Z.compare x y) in
    let cursor=List.fold_left(fun cursor (_,lo,hi,ready)->
      if Z.gt lo cursor then fail line "USE_BEFORE_ALLOCATION" "physical range has an unallocated gap";
      if Z.gt ready time then fail line "QUBIT_BUSY" (Printf.sprintf "physical range remains busy until %s ns" (Z.to_string ready));
      Z.max cursor hi)a pieces in
    if Z.lt cursor b then fail line "USE_BEFORE_ALLOCATION" "physical range was not allocated or has been released" in
  let alter (r,a,b) ready remove =
    live:=List.concat_map(fun((r2,lo,hi,old)as piece)->
      if not(overlaps(r,a,b)piece) then [piece] else
      (if Z.lt lo a then [r2,lo,a,old] else []) @
      (if remove then [] else [r2,Z.max lo a,Z.min hi b,ready]) @
      (if Z.lt b hi then [r2,b,hi,old] else []))!live in
  List.iter(fun a->
    let opens=if a.kind="request_ancilla" then a.qubits else a.work in
    let uses=if a.kind="request_ancilla" then [] else a.qubits in
    List.iter(fun s->let r,lo,hi=range a.line s in
      if r<>"ancilla" then fail a.line "ALLOCATION_SHAPE" "only ancilla can be allocated";
      if List.exists(overlaps(r,lo,hi))!live then fail a.line "DOUBLE_ALLOCATION" "physical allocation is already live";
      if List.exists(overlaps(r,lo,hi))!history then fail a.line "SSA_REALLOCATION" "retired allocation identity reused";
      if List.exists(fun u->let r2,l,h=range a.line u in r=r2 && Z.lt lo h && Z.lt l hi)uses then fail a.line "WORKSPACE_ALIAS" "factory workspace aliases output";
      live:=(r,lo,hi,a.stop)::!live;history:=(r,lo,hi,Z.zero)::!history)opens;
    List.iter(fun s->let p=range a.line s in
      cover a.line a.time p;
      if a.kind="release_ancilla" && s.reg<>"ancilla" then fail a.line "ALLOCATION_SHAPE" "cannot release data";
      alter p a.stop (a.kind="release_ancilla"))uses
  )(List.sort(fun a b->let c=Z.compare a.time b.time in if c<>0 then c else compare a.order b.order)actions)

(* Events use half-open service intervals. Explicit memory actions at equal
   timestamps preserve source order, including allocation-before-release peaks.
   Calls reserve private peak for the whole call and transfer
   quantitatively retained storage on return. Loop envelopes delay releases, so
   their memory bound can be conservative. No record/wire arrays are built. *)
type event={at:Z.t;memory:int;services:int array;line:int;blocks:int;q:int;qb:int}
(* What a summary reached: the gadgets called in the walks the summary is made of (the contract
   step of each called instance, [apply_contract]; for a gadget that has a contract this is where
   it is measured), and whether the explicit round gadget was called on the data register.
   It is part of the summary: a frame's is the union of what it absorbed, alternatives are
   joined, a kept summary keeps its own, and a frame that is restored after an attempt is
   restored in this too ([snapshot]). The end-of-run checks that ask whether the program reached
   something (UNCHECKED_SPEC, MAINTENANCE_MODE, the report's unreached gadgets and the gadgets it
   called that have no contract) read the program's summary. A walk whose summary the program
   does not use leaves nothing for them to read: a parametric walk whose obligations fail where
   it would be used, a whole-range walk that is refused, an attempt on a loop region that is
   made again in parts. Until 2026-10-13 these were marks set by whatever walk was made, and a
   listing whose round gadget (or a gadget with a contract) is called only in such an abandoned
   attempt was validated. A set is a number: the sorted list of its marks is kept once. *)
let reach_ids : (int list, int) Hashtbl.t = Hashtbl.create 64
let reach_lists : (int, int list) Hashtbl.t = Hashtbl.create 64
let reach_unions : (int * int, int) Hashtbl.t = Hashtbl.create 256
let reach_marks : (string, int) Hashtbl.t = Hashtbl.create 64
let reach_list set = if set=0 then [] else Hashtbl.find reach_lists set
let reach_intern l = if l=[] then 0 else match Hashtbl.find_opt reach_ids l with
  | Some i -> i
  | None -> let i=Hashtbl.length reach_ids+1 in Hashtbl.replace reach_ids l i; Hashtbl.replace reach_lists i l; i
let reach_union a b = if a=b || b=0 then a else if a=0 then b else
  let key=(min a b,max a b) in
  match Hashtbl.find_opt reach_unions key with
  | Some u -> u
  | None -> let u=reach_intern (List.sort_uniq compare (List.rev_append (reach_list a) (reach_list b))) in
    Hashtbl.replace reach_unions key u; u
let reach_mark name = match Hashtbl.find_opt reach_marks name with
  | Some m -> m
  | None -> let m=Hashtbl.length reach_marks in Hashtbl.replace reach_marks name m; m
let reach_add set name = reach_union set (reach_intern [reach_mark name])
let reach_has set name = match Hashtbl.find_opt reach_marks name with
  | Some m -> List.mem m (reach_list set)
  | None -> false
(* not a gadget's name: the explicit round gadget called on qubits of the data register *)
let reach_round = "!round"
(* the program summary's set, for the end-of-run checks and the report *)
let program_reach = ref 0
(* The round body of a maintenance contract is measured in a walk of its own before the program's
   (a call of it at literal arguments): the gadgets that walk reached have had their contracts
   measured, whether or not the program calls them. Not a call by the program: the explicit round
   and the gadgets the program called without a contract are read from the program's set alone. *)
let round_body_reach = ref 0
(* whether the program's walk came to its end (a refusal inside it leaves no program summary) *)
let program_walked = ref false
type summary={start:Z.t;finish:Z.t;peak:int;minimum:int;retained:int;services:int array;ops:Z.t;bvol:Z.t;qvol:Z.t;qbvol:Z.t;opc:Z.t array;cpk:Z.t array;cpt:Z.t array;ctail:Z.t;cexp:(site*int) list;cimp:site list;calls:Z.t;loops:Z.t;compressed:bool;ports:ports;obligations:obligation list;reach:int;
  first_off:Z.t option (* an upper bound of the first operation a run of this frame executes, from [start]; None: none known, a choice may run nothing first *);
  exact:Symsum.poly option (* the span finish - start, exactly, when it varies with a loop symbol; finish is then its upper bound *);
  select:(Symsum.poly * (Z.t * Symsum.poly) list) option (* a frame that is one symbolic case: selector and each arm's span *);
  envelope:((string * int * string) * Z.t) list (* bounded-table reads charged at their interval's upper end: (table, line, use), how often *);
  tail:(Z.t * int) list option (* design T (docs/design/VM_PEAK_STAIRCASE.md, section 9): Some [(t_1,u_1); ...; (t_k,u_k)],
    t_1 = 0, times increasing, levels strictly decreasing, k <= [tail_steps]: at every instant at or after local
    time t_i the frame holds at most u_i qubits, for every valuation; u_1 is its peak. In the coordinates of
    [busy]: the frame's own clock for a walked frame, relative to the absorb start for a summary handed to
    [absorb]. None: nothing is known beyond the peak, and every use takes the peak (always, without
    `--memory-tails`). *);
  busy:(Z.t * Z.t) option (* the service-busy window [lo, hi): every nonzero service reservation of the
    summary lies inside it, lo a lower bound on its exact start and hi an upper bound on its exact end;
    in the coordinates of [ports.windows] and [ctail] (absolute for a walked frame, relative to the
    absorb start for a summary handed to [absorb]). None: no service is ever reserved. Where no window
    can be derived soundly it is the whole span, the reservation held before windows were kept. *);
  credit:(site * Z.t * Z.t * Z.t) list (* rule 4: the guards of this frame that are cuts, each its record bits,
    the span a reactive run saves when the guard is not taken, how many times it runs (one, or a
    loop's trips, whose bits the site then covers), and where the region its skip frees starts, from
    this frame's start (the earliest trip's for a loop); empty unless `--reactive-uniform`; set only by
    [walk_frame] for a frame at fixed times, kept through [instantiate], and read only where a call,
    a guard or a loop is absorbed; a guard counts at the top once its bits are numbers in a uniform band *)}
type summary_t=summary
(* ---- Design T: the tail of a frame's qubit level (docs/design/VM_PEAK_STAIRCASE.md, section 9) ----
   A frame in flight is charged what it can still hold at its age, not its peak. A tail is a list
   of steps (time, level), the first at local time 0, times increasing and levels strictly
   decreasing: from each step's time on, the frame holds at most that level.
   Off unless asked for (`--memory-tails`, or FORMALRV_VM_MEMORY_TAILS=1). By default a call's
   memory is counted in full until the call returns, and a trip's until the trip ends: the rule
   the verdicts of record were taken under, and the one the cases `call_memory` state
   (`test_machine_counts_full_call_memory`, `test_boundary_uses_return_not_internal_release`).
   No frame then computes a tail and every charge is the one before the rule. With the mode, the
   peak is that of the storage the bodies hold at each instant, as a program with every call and
   trip written out is charged; the verdict then says `memory_tails: true`. *)
let memory_tails = ref (Sys.getenv_opt "FORMALRV_VM_MEMORY_TAILS" = Some "1")
let tail_steps = 8
(* The level at local time t >= 0: that of the last step at or before t. *)
let tail_at (steps:(Z.t * int) list) (t:Z.t) : int =
  List.fold_left (fun u (ti,ui) -> if Z.leq ti t then ui else u) (match steps with (_,u)::_ -> u | [] -> 0) steps
(* Steps in time order, the first at 0, made strictly decreasing at strictly increasing times: a
   step that does not go down, or is not later than the step before it, is dropped (the higher
   level before it stands for longer: a bound stays a bound). *)
let tail_norm (steps:(Z.t * int) list) : (Z.t * int) list =
  List.rev (List.fold_left (fun acc (t,u) -> match acc with
    | (_,v)::_ when u>=v -> acc
    | (tv,_)::_ when Z.leq t tv -> acc
    | _ -> (t,u)::acc) [] steps)
(* At most [tail_steps] steps. A step is merged into the one before it: the higher level then
   holds until the next step, so a bound stays a bound. A long list is first thinned to the first
   step at or below each of 63 evenly spaced levels; then the step merged is the one that costs
   least, (the drop into it) x (the time to the next step), the last step never while another is left. *)
let tail_cut (steps:(Z.t * int) list) : (Z.t * int) list =
  let n=List.length steps in
  if n<=tail_steps then steps else begin
    let steps=if n<=64 then steps else begin
      let a=Array.of_list steps in
      let top=snd a.(0) and bottom=snd a.(n-1) in
      let keep=Array.make n false in
      keep.(0)<-true; keep.(n-1)<-true;
      let i=ref 0 in
      for j=1 to 62 do
        let level=top-(top-bottom)/63*j in
        while !i<n-1 && snd a.(!i)>level do incr i done;
        keep.(!i)<-true
      done;
      List.filteri (fun k _ -> keep.(k)) steps end in
    let a=ref (Array.of_list steps) in
    while Array.length !a>tail_steps do
      let x= !a in
      let m=Array.length x in
      let best=ref 1 and best_cost=ref None in
      for i=1 to m-2 do
        let cost=Z.mul (Z.of_int (snd x.(i-1) - snd x.(i))) (Z.sub (fst x.(i+1)) (fst x.(i))) in
        (match !best_cost with Some c when Z.leq c cost -> () | _ -> best:=i; best_cost:=Some cost)
      done;
      a:=Array.append (Array.sub x 0 !best) (Array.sub x (!best+1) (m - !best - 1))
    done;
    Array.to_list !a end
(* The tail of a frame, from entries (time, level) in time order, each a bound on what the frame
   holds from that time until the next entry ([sweep] makes them, one or two for each instant of
   its events): at local time t the frame holds at most the largest level of the last entry at or
   before t and of every later one. No step goes below [floor] = max(0, its retained storage),
   which it holds from its end on. The first step is the peak, from the frame's clock 0.
   What a level at an instant bounds, exactly: the frame's level after that instant's events, every
   later level, and every value above the level before the instant that is passed while the
   instant's events are taken. A value passed at the instant that is not above the level before it
   is bounded by that earlier level, which the step before bounds. *)
let tail_of_levels (floor:int) (peak:int) (levels:(Z.t * int) list) : (Z.t * int) list =
  (* the largest level at or after each instant: built from the last instant backwards, so the
     result is in increasing time *)
  let suffix=List.fold_left (fun acc (t,m) -> match acc with
    | (_,s)::_ -> (t,max s m)::acc
    | [] -> [t,max floor m]) [] (List.rev levels) in
  tail_cut (tail_norm ((Z.zero,peak) :: List.filter (fun (t,_) -> Z.sign t>0) suffix))
(* The same curve read from local time d on: tail'(t) = tail(d + t) for t >= 0. *)
let tail_shift (d:Z.t) (steps:(Z.t * int) list) : (Z.t * int) list =
  if Z.sign d<=0 then steps else
  (Z.zero,tail_at steps d) :: List.filter_map (fun (t,u) -> if Z.gt t d then Some (Z.sub t d,u) else None) steps
(* Alternatives, one of which runs (a `case`'s arms, a loop body's residue classes): the pointwise
   maximum of their tails, each read from [shift] on (the join's start, in the arms' coordinates).
   A maximum of functions that never increase never increases. None when one of them has none:
   nothing is known of that alternative beyond its peak. *)
let tail_join (shift:Z.t) (tails:(Z.t * int) list option list) : (Z.t * int) list option =
  if tails=[] || List.exists (fun x -> x=None) tails then None else
  let tails=List.map (fun x -> tail_shift shift (Option.get x)) tails in
  let times=List.sort_uniq Z.compare (List.concat_map (List.map fst) tails) in
  Some (tail_cut (tail_norm (List.map (fun t -> t,List.fold_left (fun m s -> max m (tail_at s t)) min_int tails) times)))

(* The smallest window holding every given window (exclusive alternatives, residue classes). *)
let busy_hull l = List.fold_left (fun acc b -> match acc,b with
    | None,x | x,None -> x
    | Some (a0,a1),Some (b0,b1) -> Some (Z.min a0 b0,Z.max a1 b1)) None l
(* A window moved to coordinates whose origin is [o]. *)
let busy_rel o b = Option.map (fun (b0,b1) -> Z.sub b0 o,Z.sub b1 o) b
(* Envelope counts compose like calls: sums, maxima over exclusive alternatives, trip count times the body. *)
let envelope_add a b = List.fold_left (fun acc (k,n) -> match List.assoc_opt k acc with
    | Some m -> (k,Z.add m n) :: List.remove_assoc k acc | None -> (k,n) :: acc) a b
let envelope_scale k a = List.map (fun (key,n) -> key,Z.mul k n) a
let envelope_max ls = List.fold_left (fun acc l -> List.fold_left (fun acc (k,n) -> match List.assoc_opt k acc with
    | Some m -> (k,Z.max m n) :: List.remove_assoc k acc | None -> (k,n) :: acc) acc l) [] ls
(* The hull of each charged read's interval (trip count, or step in ns) over every walk. *)
let envelope_ranges : (string * int * string, Z.t * Z.t) Hashtbl.t = Hashtbl.create 16
(* Rule E: the index interval of each abstracted table argument, by the same key. *)
let table_argument_index : (string * int * string, Z.t * Z.t) Hashtbl.t = Hashtbl.create 16
(* Rule E: the calls where it declined: (call line, callee, argument, table, reason class), how often. *)
let table_argument_declined : (int * string * int * string * string, int) Hashtbl.t = Hashtbl.create 16
(* Lines of step loops whose trip count is charged at a bounded table's upper end. *)
let envelope_trip_lines : (int, unit) Hashtbl.t = Hashtbl.create 16
(* Loops whose declared period is an upper bound of the real one (a step read from a bounded table), with
   the shortest step the table allows. *)
let charged_period_lines : (int, Z.t) Hashtbl.t = Hashtbl.create 16
(* Location counters (LOGICAL_NOISE_LOCATIONS.md): bvol is the time integral of live maintained
   blocks (block-ns) of the frame and everything it calls; opc counts instructions by opcode and
   magic states by kind. They compose like ops: sums, maxima over exclusive alternatives, and
   trip count times the body for loops. *)
let loc_ops=[|"H";"S";"X";"Z";"Sdg";"CNOT";"CZ";"CY";"measure";"request_ancilla";"release_ancilla";"route";
  "decode_syndrome";"request_magic";"pauli_frame_update";"parity";"magic |T>";"magic |CCZ>";"magic |AutoCCZ>";"decoded rounds";
  "magic |Y+>";
  (* the sum of the serving contracts' error_rate over the requests, in parts per 10^15 *)
  "magic error ppq"|]
(* More cells follow the reported ones, which compose as the opcode counts do and are reported
   apart, in `protocol_findings`: three for the findings counted per walked frame ([pf_frame]),
   then the syndrome-register bits that statements write and that decodes read (counted per
   execution, as the opcode counts: guards as taken, the larger of alternatives). *)
let pf_opc=Array.length loc_ops
let pf_rewritten=pf_opc+2
let pf_syndrome_written=pf_opc+3 and pf_syndrome_decoded=pf_opc+4
(* the premise rule: the executions of each premise the listing declares, in its declaration order (at most 8),
   counted as the opcodes are and reported in `premises_used` *)
let premise_slots=8
let premise_slot name=
  let rec find i=function
    | [] -> -1
    | (n,_)::rest -> if n=name then pf_opc+5+i else find (i+1) rest in
  find 0 !premise_sources
let nopc=pf_opc+5+premise_slots
let opc_index name=let r=ref (-1) in Array.iteri (fun i n->if n=name then r:=i) loc_ops; !r
let opc_add a b=Array.init nopc (fun i->Z.add a.(i) b.(i))
let opc_scale k a=Array.map (Z.mul k) a
(* A loop's opcode counts: its body's times its trips, and, for the protocol findings, the
   record bits its trips write again (`record_overwrite`) and, for an `every` loop ([every], the
   region's first trip, the period and the modulus of its residue classes: its trips can overlap
   in time), the record bits an earlier trip reads after a later trip has
   written them again (`record_rewritten_before_read`). A step loop's trips follow one another. *)
let pf_repeat_opc ?every line symbol count (child:summary) =
  let a=opc_scale (Z.of_int count) child.opc in
  let n=pf_repeat_overwrites line symbol count child.ports in
  if Z.sign n>0 then a.(pf_opc+1)<-Z.add a.(pf_opc+1) n;
  (match every with
   | Some (first,period,modulus) ->
     let m,undecided=pf_repeat_rewrites ~modulus line symbol first count period child.ports in
     (* the rule of record order: the trips are compared one by one by the frame *)
     if !record_order && undecided then (
       if count>4096 then fail line "LOOP_RECORD_REWRITTEN" (Printf.sprintf
         "a loop trip reads record bits that a later trip has written again by then, or may have (period %s ns); the loop has more than 4096 trips and is not partitioned"
         (Z.to_string period));
       diag_bump diag_partitions (Printf.sprintf "record-order line %d" line);
       raise (split_request "record-order" symbol (first+count/2)));
     if Z.sign m>0 then a.(pf_rewritten)<-Z.add a.(pf_rewritten) m
   | None -> ());
  a
let location_out:(string*string) list ref=ref []
let loc_block=match Sys.getenv_opt "FORMALRV_VM_LOC_BLOCK" with
  | Some n -> (try max 1 (int_of_string n) with Failure _ -> 2) | None -> 2
(* Cuts (step W) leave a frame only through a call boundary, where they are stripped. *)
let strip_cuts (p:ports) =
  let s (x:site)=if x.top=None then x else {x with top=None} in
  {borrowed=List.map s p.borrowed;returned=List.map s p.returned;consumed=List.map s p.consumed;
   private_names=List.map s p.private_names;windows=List.map (fun (x,f,l)->(s x,f,l)) p.windows;
   unwindowed=List.map s p.unwindowed;rreads=List.map (fun (x,u)->(s x,u)) p.rreads;
   rraw=List.map (fun (x,u)->(s x,u)) p.rraw;rwrites=List.map (fun (x,u)->(s x,u)) p.rwrites;
   rdecodes=List.map (fun (x,u)->(s x,u)) p.rdecodes;fw=p.fw;pf=pf_map s Fun.id p.pf}
(* The residue-class symbol s read as the loop symbol t again (step U). *)
let rename_symbol s t (a:affine) = match List.assoc_opt s a.terms with
  | None -> a
  | Some k -> combine 0 1 {a with terms=List.remove_assoc s a.terms} {c=Z.zero;terms=[t,k]}
let rename_summary s t (x:summary) =
  let site (y:site)={y with base=rename_symbol s t y.base;top=Option.map (rename_symbol s t) y.top}
  and poly q=Symsum.subst s (Symsum.sym t) q in
  let p=x.ports in
  {x with ports={borrowed=List.map site p.borrowed;returned=List.map site p.returned;consumed=List.map site p.consumed;
     private_names=List.map site p.private_names;windows=List.map (fun (y,f,l)->(site y,f,l)) p.windows;
     unwindowed=List.map site p.unwindowed;rreads=List.map (fun (y,u)->(site y,u)) p.rreads;
     rraw=List.map (fun (y,u)->(site y,u)) p.rraw;rwrites=List.map (fun (y,u)->(site y,u)) p.rwrites;
     rdecodes=List.map (fun (y,u)->(site y,u)) p.rdecodes;fw=p.fw;
     (* rule U1: the class's write pieces are written on the class's trips only *)
     pf=(let q=pf_map site Fun.id p.pf in match Hashtbl.find_opt residue_info s with
       | Some (m,rho,_) when q.gw<>[] && Z.fits_int m && Z.fits_int rho ->
         {q with gw=List.map (pf_retag (Classes (t,Z.to_int m,Z.to_int rho))) q.gw}
       | _ -> q)};
   cexp=List.map (fun (y,k)->(site y,k)) x.cexp;cimp=List.map site x.cimp;
   obligations=List.map (fun (r,b,c)->(r,rename_symbol s t b,c)) x.obligations;
   exact=Option.map poly x.exact;
   select=Option.map (fun (sel,arms)->(poly sel,List.map (fun (l,q)->(l,poly q)) arms)) x.select}
(* Classical memory (docs/design/CLIFFORD_FRAME_PBC.md s7-8 and s12): an admission quantity, the
   peak of live classical bits against the optional machine capacity `classical_memory`. A frame's
   summary carries cpk, its peaks [|all classical bits; record bits; syndrome bits; measure bits
   per round of its live maintained blocks|], cpt (the same peaks from ctail on), cexp (record
   cells whose last value may still be live when the frame ends, with a class: bit 1 written
   definitely whenever the frame runs, bit 2 read in the frame) and cimp (cells read before any
   definite write in the frame: the caller's values). All classical bits are the Pauli frame (2
   per live qubit), live record and syndrome bits, and the decoder's buffer of each live
   maintained block (cm_window rounds of its measure bits). A value is live over [write, last
   read); a caller keeps a callee's exported values from the callee's end and its imported values
   to the callee's end. Nothing here runs unless cm_on. *)
type cev={cat:Z.t;ckey:int;cmem:int;cd:Z.t array}
let cm_on=ref false
let cm_window=ref 0 and cm_block_bits=ref 0
let cm_zero=Array.make 4 Z.zero
let cm_map2 f a b=Array.init 4 (fun i->f a.(i) b.(i))
(* A summary's peaks as an event's deltas: the event itself charges the Pauli frame of [peak]. *)
let cm_part (pk:Z.t array) peak=Array.mapi (fun i x->if i=0 then Z.sub x (Z.of_int (2*peak)) else x) pk
let cm_root_next=ref false
let cm_outputs=ref "" and cm_stored:string list ref=ref []
let cm_output_sites:site list ref=ref []
let cm_source=ref false
let cm_fallbacks=ref 0
(* Program-level bits whose value nothing reads: they die at their write and are only counted. *)
let cm_never_read=ref Z.zero and cm_never_decoded=ref Z.zero
let cm_unwritten=ref Z.zero
let cm_total=ref Z.zero and cm_backlog=ref Z.zero
let cm_breakdown:(string*string) list ref=ref []
let cm_merge_exp l = List.concat_map (fun k->
  List.map (fun s->(s,k)) (merge_sites 0 (List.filter_map (fun (s,k')->if k'=k then Some s else None) l))) [0;2;4;6]
(* FORMALRV_VM_CM_EXPORT_HULL=N (opt-in, owner decision of 2026-10-21): a frame whose classical
   exports number more than N keeps them as one hull per register, shape and read class: from the
   lowest to the highest cell of the group, as a possible write (a definite write could end an older
   value early; a possible one never does) and without a top cut (it only removes cells). Every
   exported cell lies in its hull, so the classical-memory figures are upper bounds of the exact
   ones. They are checked only against a declared `classical_memory` capacity; without one the
   verdict cannot change, and the report says the figures are hulled. *)
let cm_export_hull = Option.bind (Sys.getenv_opt "FORMALRV_VM_CM_EXPORT_HULL") int_of_string_opt
let cm_hulled = ref 0
let cm_hull_exports (l:(site*int) list) = match cm_export_hull with
  | Some n when List.compare_length_with l n > 0 ->
    incr cm_hulled;
    let groups=Hashtbl.create 16 and order=ref [] in
    List.iter (fun ((x:site),k) ->
      let key=(x.reg,x.base.terms,k land 4) and hi=Z.add x.base.c x.count in
      match Hashtbl.find_opt groups key with
      | None -> order:=key :: !order; Hashtbl.add groups key (x,x.base.c,hi)
      | Some (y,l,h) -> Hashtbl.replace groups key (y,Z.min l x.base.c,Z.max h hi)) l;
    List.rev_map (fun ((_,_,k) as key) -> let y,l,h=Hashtbl.find groups key in
      ({y with base={y.base with c=l};count=Z.sub h l;top=None},k)) !order
  | _ -> l
let cm_disjoint bounds a b=try disjoint_sites 0 bounds a b with Time_limit _ as e->raise e | _->false
(* Peaks of one frame's classical deltas, in the qubit sweep's own event order; value ends sort
   before and value starts after every other event at the same instant.
   [from]: also the peaks over [from, end), for a caller that splits the reservation there. *)
let classical_sweep ?from evs =
  let evs=List.stable_sort (fun a b->let c=Z.compare a.cat b.cat in if c<>0 then c else
    let c=compare a.ckey b.ckey in if c<>0 then c else compare a.cmem b.cmem) evs in
  let level=Array.make 4 Z.zero and peak=Array.make 4 Z.zero and late=Array.make 4 Z.zero and entered=ref false in
  let tail ()=Array.iteri (fun i x->late.(i)<-Z.max late.(i) x) level in
  List.iter (fun e->
    let in_tail=match from with Some f->Z.geq e.cat f | None->false in
    (* the level carried into [from, first tail event) when that event comes later *)
    if in_tail && not !entered then (entered:=true;
      match from with Some f when Z.gt e.cat f->tail () | _->());
    Array.iteri (fun i d->level.(i)<-Z.add level.(i) d; peak.(i)<-Z.max peak.(i) level.(i)) e.cd;
    if in_tail then tail ()) evs;
  if not !entered then tail ();
  if Z.sign level.(3)<>0 then fail 0 "MAINTENANCE_RETAINED" "a maintained patch outlives the frame that allocated it";
  peak,late
let cm_value evs s e n syndrome =
  let e=Z.max e (Z.succ s) in
  let d=if syndrome then [|n;Z.zero;n;Z.zero|] else [|n;n;Z.zero;Z.zero|] in
  evs:={cat=s;ckey=max_int;cmem=0;cd=d}::{cat=e;ckey=min_int;cmem=0;cd=Array.map Z.neg d}:: !evs
(* Accesses (time, kind, cells, origin): kind 0 the end of a reading instruction, 2 definite
   write, 3 possible write (a callee's export: it may leave an older value in place), 4 an instant
   read (a guard; a program output, at the program's end); 5 and 6 are 2 and 3 of a value its
   writer's frame already read. At one instant: read ends, writes, then instant reads, which see
   a write completing at that instant as the readiness rule does.
   Every frame charges a value only up to its last read in that frame (at least 1 ns; an unread one
   not at all). A callee's export is re-opened at the callee's end with an origin at or before the first
   instant the callee stopped charging it; if the caller reads it, the caller charges it from that
   origin, so a value is charged to its last read wherever that read is, and never-read values die
   at their write (owner, 2026-09-29). *)
(* [record_liveness]: the same result as the reference matcher it replaced (03d0b452; removed
   2026-10-10, owner decision, after a last whole-corpus cross-check) (the same events in the same order,
   the same exports, imports, tail and program counts, and the same calls of [disjoint] in the same
   order), in time linear in the accesses of each piece instead of a sort per piece and a pass over
   every open value per read.
   * Sorting.  A piece's own accesses are a subsequence of the group's items in reverse array order
     (the order the reference's cover lists hold), and a stable sort of a subsequence is the
     subsequence of the stable sort: the items are sorted once and distributed to the pieces in
     that order.  Likewise the expanded foreign reads are sorted once, and a piece keeps those whose
     read [disjoint] does not separate from it (asked in the reference's order).  The reference
     sorts [own @ other] stably, so equal keys keep own entries first: the two sorted lists are
     merged with own entries winning ties.
   * Open values.  A read updates every open value the same way, so each value records, when it
     opens, the count of own reads and of foreign reads so far and the running sums of foreign read
     widths: its last own read is the latest own read when any came after it, likewise its last
     foreign read, and its foreign width is the sum of the kind-0 foreign widths after it plus the
     kind-4 foreign widths at its own start instant after it ([lv_cell] holds the running kind-4
     sum at the end of the instant it opened in, when it opened at its start). *)
type lv={lv_s:Z.t;lv_o:Z.t;lv_own:int;lv_f:int;lv_p0:Z.t;lv_p4:Z.t;lv_cell:Z.t option ref option}
let record_liveness ~root bounds (accs:(Z.t*int*site*Z.t) list) finish =
  let evs=ref [] and exp=ref [] and imp=ref [] and never=ref Z.zero and undecoded=ref Z.zero
  and unwritten=ref Z.zero and tail=ref finish in
  let accs=List.filter (fun (_,_,(s:site),_)->Z.sign s.count>0) accs in
  List.iter (fun (_,_,(s:site),_)->if starts "source" s.reg then cm_source:=true) accs;
  let groups=Hashtbl.create 16 and byreg=Hashtbl.create 4 in
  List.iter (fun ((_,_,(s:site),_) as a)->let key=(s.reg,s.base.terms) in
    match Hashtbl.find_opt groups key with
    | None->Hashtbl.add groups key [a];
      Hashtbl.replace byreg s.reg (key::Option.value ~default:[] (Hashtbl.find_opt byreg s.reg))
    | Some l->Hashtbl.replace groups key (a::l)) accs;
  let disjoint=cm_disjoint bounds in
  let order k=if k=0 then 0 else if k=4 then 2 else 1 in
  let cmp (t1,k1,_,_) (t2,k2,_,_)=let c=Z.compare t1 t2 in if c<>0 then c else compare (order k1) (order k2) in
  Hashtbl.iter (fun ((reg,terms) as key) items->
    let syndrome=reg="syndrome" in
    let items=Array.of_list items in
    let lo=Array.fold_left (fun m (_,_,(s:site),_)->Z.min m s.base.c) (let (_,_,(s:site),_)=items.(0) in s.base.c) items
    and hi=Array.fold_left (fun m (_,_,(s:site),_)->Z.max m (Z.add s.base.c s.count)) (let (_,_,(s:site),_)=items.(0) in Z.add s.base.c s.count) items in
    let hull={reg;base={c=lo;terms};count=Z.sub hi lo;top=None} in
    let foreign=List.concat_map (fun k->if k=key then [] else
        List.filter (fun (_,kind,s,_)->(kind=0 || kind=4) && not (disjoint hull s)) (Hashtbl.find groups k))
      (Hashtbl.find byreg reg) in
    let points=Array.of_list (List.sort_uniq Z.compare
      (Array.fold_left (fun acc (_,_,(s:site),_)->s.base.c::Z.add s.base.c s.count::acc) [] items)) in
    let n=Array.length points in
    let find x=let rec go l h=if l>=h then l else let m=(l+h)/2 in if Z.lt points.(m) x then go (m+1) h else go l m in go 0 n in
    (* the items in reverse array order, sorted once; each piece's list in that order *)
    let ni=Array.length items in
    let sorted_items=List.stable_sort (fun (_,a) (_,b)->cmp a b)
      (List.init ni (fun j->let i=ni-1-j in let (t,k,s,o)=items.(i) in (s,(t,k,false,o)))) in
    let cover=Array.make (max 0 (n-1)) [] in
    List.iter (fun ((s:site),e)->
      for i=find s.base.c to find (Z.add s.base.c s.count)-1 do cover.(i)<-e::cover.(i) done) (List.rev sorted_items);
    let farr=Array.of_list foreign in
    let nf=Array.length farr in
    let wide=nf*(max 1 (n-1))>2_000_000 in
    (* the foreign reads expanded as the reference expands them (a kind-0 and a kind-4 entry each),
       with their index, sorted once *)
    let fsorted=List.stable_sort (fun (_,a) (_,b)->cmp a b)
      (List.concat (List.mapi (fun j (t,_,(s:site),_)->[(j,(t,0,true,s.count));(j,(t,4,true,s.count))]) foreign)) in
    let fall=List.map snd fsorted in
    (* `wide`: every piece meets the same sorted foreign list [fall].  A foreign entry only closes
       the open instant, counts, and adds its width to p0 or p4, so the entries before a piece's own
       access are taken in bulk from prefix sums ([fast_merge]), with the same result as stepping
       them one by one ([merge]): linear in a piece's own accesses (times log nf) instead of in nf. *)
    let fa=if wide && nf>0 then Array.of_list fall else [||] in
    let fa_len=Array.length fa in
    let fa_t=Array.map (fun (t,_,_,_)->t) fa in
    let fa_p0=Array.make (fa_len+1) Z.zero and fa_p4=Array.make (fa_len+1) Z.zero in
    Array.iteri (fun j (_,k,_,o)->
      fa_p0.(j+1)<-(if k=0 then Z.add fa_p0.(j) o else fa_p0.(j));
      fa_p4.(j+1)<-(if k=4 then Z.add fa_p4.(j) o else fa_p4.(j))) fa;
    (* the number of foreign entries [merge] steps before own entry [x]: those strictly below it.
       [fast_merge] relies on each piece's list [cover.(i)] being sorted by [cmp], as [merge] does
       (it is: the stably sorted items, prepended in reverse). *)
    let foreign_before x=
      let rec go l h=if l>=h then l else let m=(l+h)/2 in if cmp x fa.(m)>0 then go (m+1) h else go l m in
      go 0 fa_len in
    for i=0 to n-2 do if cover.(i)<>[] then (
      let piece={reg;base={c=points.(i);terms};count=Z.sub points.(i+1) points.(i);top=None} in
      let other=if wide || nf=0 then fall else (
        let keep=Array.map (fun (_,_,s,_)->not (disjoint piece s)) farr in
        List.filter_map (fun (j,e)->if keep.(j) then Some e else None) fsorted) in
      let must=ref false and imported=ref false and init=ref false and seen=ref false in
      let own_seq=ref 0 and own_last=ref Z.zero and f_seq=ref 0 and f_last=ref Z.zero
      and p0=ref Z.zero and p4=ref Z.zero in
      let inst=ref None and inst_cell=ref (ref None) in
      let opened=ref [] in
      let open_value s o t=
        {lv_s=s;lv_o=o;lv_own= !own_seq;lv_f= !f_seq;lv_p0= !p0;lv_p4= !p4;
         lv_cell=if Z.equal s t then Some !inst_cell else None} in
      let value v=
        let last=if !own_seq>v.lv_own then Some !own_last else None in
        let fl=if !f_seq>v.lv_f then Some !f_last else None in
        let at_start=match v.lv_cell with
          | None->Z.zero
          | Some c->Z.sub (match !c with Some e->e | None-> !p4) v.lv_p4 in
        (v.lv_s,last,v.lv_o,fl,Z.add (Z.sub !p0 v.lv_p0) at_start) in
      let charge (_,last,o,fl,fw)=
        (match last with Some l->cm_value evs o l piece.count syndrome | None->());
        (match fl with Some l->cm_value evs o l (Z.min piece.count fw) syndrome | None->());
        if Option.is_none last && Option.is_none fl && root && not !seen then (
          if syndrome then undecoded:=Z.add !undecoded piece.count else never:=Z.add !never piece.count) in
      let step (t,k,foreign,o)=
        (match !inst with
         | Some u when Z.equal u t->()
         | _->(!inst_cell):=Some !p4; inst_cell:=ref None; inst:=Some t);
        if k=0 || k=4 then (
          if not foreign then seen:=true;
          if not foreign && not !must then (
            imported:=true;
            if root && not !init then (init:=true;
              if starts "source" reg then opened:=open_value Z.zero Z.zero t :: !opened
              else unwritten:=Z.add !unwritten piece.count));
          if foreign then (incr f_seq; f_last:=t; if k=0 then p0:=Z.add !p0 o else p4:=Z.add !p4 o)
          else (incr own_seq; own_last:=t))
        else if k=2 || k=5 then (if k=5 then seen:=true; List.iter (fun v->charge (value v)) !opened; must:=true;
          opened:=[open_value t o t])
        else (if k=6 then seen:=true; opened:=open_value t o t :: !opened) in
      (* the stable merge of the two sorted lists, own entries first on equal keys *)
      let rec merge a b=match a,b with
        | [],l | l,[]->List.iter step l
        | x::a',y::b'->if cmp x y<=0 then (step x; merge a' b) else (step y; merge a b') in
      (* [merge cover.(i) fall], the foreign entries [cur, pos) consumed at once: the first of them
         whose time is not the open instant closes it with p4 as it stood there; the later instants
         they open hold no value (only an own entry opens one), so one fresh cell stands for the
         instant left open; the counts and sums are the prefix sums at [pos]. *)
      let fast_merge own=
        let cur=ref 0 in
        let advance pos=
          if pos> !cur then (
            let j=ref !cur in
            (match !inst with Some u->while !j<pos && Z.equal fa_t.(!j) u do incr j done | None->());
            if !j<pos then ((!inst_cell):=Some fa_p4.(!j); inst_cell:=ref None; inst:=Some fa_t.(pos-1));
            f_seq:= !f_seq+(pos- !cur); f_last:=fa_t.(pos-1); p0:=fa_p0.(pos); p4:=fa_p4.(pos);
            cur:=pos) in
        List.iter (fun x->advance (foreign_before x); step x) own;
        advance fa_len in
      if fa_len>0 then fast_merge cover.(i) else merge cover.(i) other;
      let opened=List.map value !opened in
      if !imported && not root then imp:=piece:: !imp;
      if not root && opened<>[] then (
        exp:=(piece,(if !must then 2 else 0) lor (if !seen then 4 else 0)):: !exp;
        List.iter (fun (_,last,o,_,_)->tail:=Z.min !tail (match last with Some l->l | None->o)) opened);
      List.iter (fun ((_,last,_,fl,_) as v)->if root || Option.is_some last || Option.is_some fl then charge v) opened)
    done) groups;
  if root then (cm_never_read:= !never; cm_never_decoded:= !undecoded; cm_unwritten:= !unwritten);
  !evs, cm_merge_exp !exp, merge_sites 0 !imp, !tail
(* The same charges without matching reads to writes: every written value is live to the frame's
   end, every read is an import (at the root, live from time 0). Used only if the matcher fails. *)
let cm_fallback ~root (accs:(Z.t*int*site*Z.t) list) finish =
  incr cm_fallbacks;
  let evs=ref [] and exp=ref [] and imp=ref [] in
  List.iter (fun (t,k,(s:site),_)->if Z.sign s.count>0 then (
    if starts "source" s.reg then cm_source:=true;
    if k=2 || k=3 || k>=5 then (cm_value evs t (Z.max finish t) s.count (s.reg="syndrome"); if not root then exp:=(s,0):: !exp)
    else if root then cm_value evs Z.zero (Z.max finish t) s.count (s.reg="syndrome")
    else imp:=s:: !imp)) accs;
  !evs, cm_merge_exp !exp, merge_sites 0 !imp, finish
(* A loop's exported and imported cells: the hull over its trips, with the number of cells. *)
let cm_hull symbol first trips (s:site) =
  let k=Option.value ~default:Z.zero (List.assoc_opt symbol s.base.terms) in
  if Z.sign k=0 then s,s.count,true else
  let offset=Z.mul k (Z.of_int (if Z.sign k>=0 then first else first+trips-1)) in
  let h={s with base={c=Z.add s.base.c offset;terms=List.remove_assoc symbol s.base.terms};
    count=Z.add s.count (Z.mul (Z.abs k) (Z.of_int (max 0 (trips-1))));top=None} in
  h, Z.min h.count (Z.mul (Z.of_int (max 1 trips)) s.count), Z.equal (Z.abs k) s.count
(* The record and syndrome bits a loop holds for its later trips, and its exports and imports.
   An export stays definite only if every trip runs ([may] false) and the trips' cells tile the hull. *)
let cm_loop ?(may=false) ?(seq=false) bounds symbol first trips (child:summary) =
  let ex=List.map (fun (s,k)->let h,n,tiles=cm_hull symbol first trips s in
    (h,(k land 4) lor (if k land 2<>0 && tiles && not may && trips>=1 then 2 else 0),n)) child.cexp in
  let cells syndrome=let own=List.filter (fun ((h:site),_,_)->(h.reg="syndrome")=syndrome) ex in
    let merged=merge_sites 0 (List.map (fun (h,_,_)->h) own) in
    Z.min (List.fold_left (fun a (_,_,n)->Z.add a n) Z.zero own)
      (List.fold_left (fun a (s:site)->Z.add a s.count) Z.zero merged) in
  let imps=merge_sites 0 (List.map (fun s->let h,_,_=cm_hull symbol first trips s in h) child.cimp) in
  (* Earlier trips' values are held to the loop's end only in cells a later trip may read: a trip
     reads an earlier trip's value only through an import (a read before its own definite write), so
     only cells in both the export hull and the import hull. The same shape intersects exactly;
     other shapes count min(width) unless provably disjoint. A loop of at most one trip holds nothing. *)
  let meet (h:site) (i:site)=
    if h.reg<>i.reg then Z.zero
    else if h.base.terms=i.base.terms then
      Z.max Z.zero (Z.sub (Z.min (Z.add h.base.c h.count) (Z.add i.base.c i.count)) (Z.max h.base.c i.base.c))
    else if cm_disjoint bounds h i then Z.zero
    else Z.min h.count i.count in
  let coef (s:site)=Option.value ~default:Z.zero (List.assoc_opt symbol s.base.terms)
  and rest (s:site)=List.remove_assoc symbol s.base.terms in
  (* can trip j's export h meet trip k's import i for some k - j = d <> 0 (d >= 1 when sequential)? *)
  let cross_trip (h:site) (i:site)=h.reg=i.reg &&
    (if rest h<>rest i || not (Z.equal (coef h) (coef i)) then true else
     let x=Z.sub i.base.c h.base.c and a=coef h and lo=Z.neg i.count and hi=h.count in
     let dlo,dhi=if Z.sign a=0 then (if Z.lt lo x && Z.lt x hi then Z.of_int (-trips),Z.of_int trips else Z.one,Z.zero)
       else if Z.sign a>0 then Z.succ (Z.fdiv (Z.sub lo x) a),Z.pred (Z.cdiv (Z.sub hi x) a)
       else Z.succ (Z.fdiv (Z.sub hi x) a),Z.pred (Z.cdiv (Z.sub lo x) a) in
     let l=Z.max dlo (Z.of_int (if seq then 1 else 1-trips)) and u=Z.min dhi (Z.of_int (trips-1)) in
     Z.leq l u && not (Z.equal l Z.zero && Z.equal u Z.zero)) in
  (* The import hulls, once (cm_hull is a function of the site).  Every term below is at least
     zero, so a sum already at its cap is final: an export stops adding meets at its own count n,
     and the loop stops adding exports at [cells] (the same minimum, fewer disjointness tests). *)
  let imports=List.map (fun i->(i,lazy (let h,_,_=cm_hull symbol first trips i in h))) child.cimp in
  let held syndrome=if trips<=1 then Z.zero else begin
    let cap=cells syndrome in
    let rec exports a=function
      | [] -> a
      | _ when Z.geq a cap -> a
      | ((s:site),_)::rest->if (s.reg="syndrome")<>syndrome then exports a rest else
        let h,n,_=cm_hull symbol first trips s in
        let rec meets m=function
          | [] -> m
          | _ when Z.geq m n -> m
          | (i,hi)::rest->meets (if cross_trip s i then Z.add m (meet h (Lazy.force hi)) else m) rest in
        exports (Z.add a (Z.min n (meets Z.zero imports))) rest in
    Z.min cap (exports Z.zero child.cexp) end in
  held false,held true,cm_merge_exp (List.map (fun (h,k,_)->(h,k)) ex),imps
(* The cells a parity's family `⊕ v < n . (band ∧ ... ∧ mask)` reads: every band at every term,
   whatever its mask. Up to 4096 terms one by one; beyond that, or when n is not a number here, the
   hull of each band over v in [0, upper bound of n), which needs the band affine in v. With the
   opt-in FORMALRV_VM_CM_EXPORT_HULL a band that is not affine in v (Pinnacle's tail parity reads
   c[base + pnPrime*(v/D) + v%D] over 958,720 terms) is bounded by interval arithmetic over v and
   the enclosing ranges instead: one site from its least to its greatest cell, a superset of the
   family, so the classical-memory figures stay upper bounds ([cm_family_interval] counts them).
   None when the family cannot be bounded. [cm_family_outside] counts parities whose family is not
   provably inside their read list. *)
let cm_family_serial=ref 0 and cm_family_outside=ref 0 and cm_family_interval=ref 0
let cm_parity_family line env bounds rest =
  match find rest "\xe2\x8a\x95" with
  | None -> Some []
  | Some i -> (try
      let body=trim (sub rest (i+3) (String.length rest)) in
      let binder,after=split_at line body "<" in
      let binder=trim binder in
      let count_text,inner=split_at line after " . (" in
      if not (ends ")" inner) then raise Exit;
      let parts=List.map trim (Str.split (literal_re "\xe2\x88\xa7") (sub inner 0 (String.length inner-1))) in
      let bands=List.filteri (fun j _->j<List.length parts-1) parts in
      if bands=[] then raise Exit;
      let fixed=try Some (natural line env bounds "parity terms" count_text)
        with Time_limit _ as e -> raise e | _ -> None in
      match fixed with
      | Some n when n<=4096 ->
        Some (merge_sites line (List.concat_map Fun.id (List.init (max 0 n) (fun k->with_binding binder (scalar k) (fun ()->
          List.concat_map (fun b->parse_sites line env bounds ~records:true b) bands)))))
      | _ ->
        let _,n=range_eval line env bounds (expression line count_text) in
        if n<=0 then Some [] else (
          incr cm_family_serial;
          let symbol="parity#"^string_of_int !cm_family_serial in
          let bounds'=(symbol,(0,n-1))::bounds in
          with_binding binder {c=Z.zero;terms=[symbol,Z.one]} (fun ()->
            match (try Some (List.concat_map (fun b->parse_sites line env bounds' ~records:true b) bands)
                   with Time_limit _ as e -> raise e
                      | (Error _ | Split_loop _ | Residue_split _) when cm_export_hull<>None -> None) with
            | Some sites -> Some (merge_sites line (List.map (fun s->let h,_,_=cm_hull symbol 0 n s in h) sites))
            | None ->
              let interval_site part =
                let reg,endpoints=operand_syntax line ~records:true part in
                let lo_text,hi_text=match endpoints with [x]->x,x | [x;y]->x,y | _->raise Exit in
                let lo,_=range_eval_z line env bounds' (expression line lo_text)
                and _,hi=range_eval_z line env bounds' (expression line hi_text) in
                if Z.sign lo<0 || Z.lt hi lo then raise Exit;
                {reg;base={c=lo;terms=[]};count=Z.succ (Z.sub hi lo);top=None} in
              let sites=List.concat_map (fun b->List.map interval_site (operand_list b)) bands in
              incr cm_family_interval;
              Some (merge_sites line sites)))
    with Time_limit _ as e -> raise e | _ -> None)
let cm_inside (reads:site list) (f:site) =
  List.exists (fun (r:site)->r.reg=f.reg && r.base.terms=f.base.terms && Z.leq r.base.c f.base.c
    && Z.leq (Z.add f.base.c f.count) (Z.add r.base.c r.count)) reads
(* A loop's peaks from its body's: at most [ov] trips run at once, each within the body's peaks;
   the earlier trips' retained qubits keep their Pauli frame; [er] and [es] are the bits held
   for later trips. Maintained blocks never outlive their frame. *)
let cm_repeat count ov retained (child:summary) er es =
  let k=Z.of_int ov in
  let all=Z.add (Z.mul (Z.of_int (count-1)) (Z.of_int (2*max 0 child.retained)))
    (Z.add (Z.mul k child.cpk.(0)) (Z.add er es)) in
  [|Z.max all (Z.of_int (2*max 0 retained));Z.add (Z.mul k child.cpk.(1)) er;
    Z.add (Z.mul k child.cpk.(2)) es;Z.mul k child.cpk.(3)|]
(* Exclusive alternatives: the larger peaks; no export is definite. *)
let cm_alternatives line (ss:summary list) (s:summary) =
  {s with cpk=List.fold_left (fun a (x:summary)->cm_map2 Z.max a x.cpk) cm_zero ss;cpt=cm_zero;ctail=Z.zero;
    cexp=cm_merge_exp (List.concat_map (fun (x:summary)->List.map (fun (y,k)->(y,k land 4)) x.cexp) ss);
    cimp=merge_sites line (List.concat_map (fun (x:summary)->x.cimp) ss)}
(* Exclusive alternatives, exactly one of which runs (the residue classes of a loop body, like a
   case's arms): envelope of spans, maxima of peaks and services, union of ports and obligations. *)
(* X15's switch (FORMALRV_VM_NO_MERGE_EXACT=1: merged alternatives have no exact span) *)
let merge_exact = ref (Sys.getenv_opt "FORMALRV_VM_NO_MERGE_EXACT" <> Some "1")
let merge_exclusive line (ss:summary list) =
  List.iter (fun s -> if s.retained<>0 || s.ports.returned<>[] || s.ports.consumed<>[] then
    fail line "CASE_RETURNS_STORAGE" "a residue class transfers storage; alternatives must close their own allocations") ss;
  let start=List.fold_left (fun a s -> Z.min a s.start) (List.hd ss).start ss
  and finish=List.fold_left (fun a s -> Z.max a s.finish) (List.hd ss).finish ss in
  let zmax f=List.fold_left (fun a s -> Z.max a (f s)) Z.zero ss in
  let merge f=List.concat_map f ss in
  let ports={borrowed=merge_sites line (merge (fun s->s.ports.borrowed));returned=[];consumed=[];
    private_names=merge_sites line (merge (fun s->s.ports.private_names));
    windows=merge (fun s->s.ports.windows);unwindowed=merge_sites line (merge (fun s->s.ports.unwindowed));
    rreads=merge (fun s->s.ports.rreads);rraw=merge (fun s->s.ports.rraw);
    rwrites=merge (fun s->s.ports.rwrites);rdecodes=merge (fun s->s.ports.rdecodes);fw=fw_compact (merge (fun s->s.ports.fw));
    pf=pf_join (List.map (fun s->(s.ports.pf,s.ports.rwrites)) ss)} in
  (* X15: one alternative runs on a trip; where every alternative starts at one time and has one
     exact span (residue classes whose walks differ only in which register they select), that
     span is each trip's, exactly.  Otherwise the merged span is its largest, a number. *)
  let exact=match ss with
    | (s0:summary) :: rest when !merge_exact && s0.exact<>None
        && List.for_all (fun (s:summary) -> Z.equal s.start s0.start && s.exact=s0.exact) rest -> s0.exact
    | _ -> None in
  cm_alternatives line ss {(List.hd ss) with start;finish;
    (* the classes start at different trips: no first operation is known for all of them *)
    first_off=None;credit=[];
    (* design T: one class runs on a trip; the largest of the classes' tails at each time of the
       body's clock (the classes are frames of one body, in one clock) *)
    tail=tail_join Z.zero (List.map (fun (s:summary)->s.tail) ss);
    peak=List.fold_left (fun a s -> max a s.peak) 0 ss;
    minimum=List.fold_left (fun a s -> min a s.minimum) 0 ss;retained=0;
    services=Array.init (Array.length (List.hd ss).services) (fun i -> List.fold_left (fun a s -> max a s.services.(i)) 0 ss);
    ops=zmax (fun s->s.ops);bvol=zmax (fun s->s.bvol);qvol=zmax (fun s->s.qvol);qbvol=zmax (fun s->s.qbvol);opc=Array.init nopc (fun i->zmax (fun s->s.opc.(i)));calls=zmax (fun s->s.calls);loops=zmax (fun s->s.loops);compressed=true;
    ports;obligations=compact_obligations (merge (fun s->s.obligations));
    reach=List.fold_left (fun a (s:summary) -> reach_union a s.reach) 0 ss;exact;select=None;
    envelope=envelope_max (List.map (fun s->s.envelope) ss);busy=busy_hull (List.map (fun s->s.busy) ss)}
let zero ()=Array.make 6 0
let empty={credit=[];first_off=None;start=Z.zero;finish=Z.zero;peak=0;minimum=0;retained=0;services=Array.make 6 0;ops=Z.zero;bvol=Z.zero;qvol=Z.zero;qbvol=Z.zero;opc=Array.make nopc Z.zero;cpk=cm_zero;cpt=cm_zero;ctail=Z.zero;cexp=[];cimp=[];calls=Z.zero;loops=Z.zero;compressed=false;ports=no_ports;obligations=[];reach=0;exact=None;select=None;envelope=[];busy=None;tail=None}
let validate_resources=ref true
(* The most trips of a step loop walked one by one (per_trip) when only its step sum has no
   closed form (a table read at a table-valued index).  A loop of more trips has its body walked
   once and its steps summed trip by trip: its horizon is the same exact number, and the walk of
   each trip, which keeps every trip's records in the enclosing frame until that frame ends, is
   not made (Jacinto2026's exponent-window loop: 605 trips of a multiplication each, 93 GB and no
   verdict after 18 hours; Zhou2025's: 1009). *)
let step_walk_trips = 64
let structure_limit = match Sys.getenv_opt "FORMALRV_VM_STRUCTURE_LIMIT" with
  | Some n -> (try int_of_string n with Failure _ -> 2000000) | None -> 2000000
(* FORMALRV_VM_PARTITION_FACTOR=K (a work limit, default 2): a loop of n trips is cut into at
   most max 256 (K*n + 1) regions, every region an exact part of its trips (2n - 1 cut it to single
   trips; a residue-class walk that is given up counts too). Above it the loop refuses
   (PARTITION_LIMIT). A larger K only lets a cut go on further; what a region charges is the same. *)
let partition_factor = match Option.bind (Sys.getenv_opt "FORMALRV_VM_PARTITION_FACTOR") int_of_string_opt with
  | Some k when k >= 2 -> k | _ -> 2
let seen_nodes=ref 0 and cache_hits=ref 0 and serial=ref 0
let summaries=Hashtbl.create 64
(* Proto F6: the summary caches are memo tables of walks. Above FORMALRV_VM_CACHE_LIMIT entries
   (default 4000) the current table becomes the old generation (found entries are moved back) and the
   previous old one leaves RAM, which bounds memory on walks with millions of distinct calls. An entry
   that leaves RAM is spilled, never dropped (see [spill_put]): no entry is walked again, so the walk
   under every memory bound is the walk of the unbounded memo (docs/design/VM_NEUTRAL_CACHE.md).
   [cache_adds] counts insertions, the reported cached_gadget_instances. *)
let cache_limit = match Sys.getenv_opt "FORMALRV_VM_CACHE_LIMIT" with
  | Some n -> (try max 1 (int_of_string n) with Failure _ -> 4000) | None -> 4000
let cache_adds = ref 0 and cache_drops = ref 0
(* The spill file. An entry a memo table takes out of RAM (a generation that leaves, an entry the
   region scope removes) is appended once; a lookup that misses in RAM reads it back, and the caller
   counts a hit as for any other. Per table, a RAM index maps the digest of the key, marshalled
   without sharing (equal keys give equal bytes), to where the key and the entry lie. Key and entry
   are checked against their digests before an entry is unmarshalled; a damaged or unreadable one
   ends the run where it is met (VM_FAILURE SPILL_IO), so no handler of the walk can take it for a
   miss or a refusal. A summary whose [ports.pf] was [pf_none] itself has it again after a read:
   [pf_none] is told by identity. The file lies in FORMALRV_VM_SPILL_DIR, else in a fresh directory
   under the temporary directory; it is opened when the run starts, in every setting, and goes at
   exit, with the directory. FORMALRV_VM_SPILL_CHECK=1: an entry read back is compared, beyond its
   digest, with its own bytes marshalled again and with the entry spilled while that is alive, and at
   the end every spilled entry still alive or collected is compared too; exit 87 on a difference.
   FORMALRV_VM_CACHE_STATS=1: the counts, on stderr. FORMALRV_VM_TEST_SPILL_CORRUPT=key|value (a
   test): one bit of what is written is flipped. *)
type spilled={sp_off:int;sp_klen:int;sp_vlen:int;sp_none:bool;sp_digest:Digest.t;sp_alive:Obj.t Weak.t option}
let spill_dir = Sys.getenv_opt "FORMALRV_VM_SPILL_DIR"
let spill_check = Sys.getenv_opt "FORMALRV_VM_SPILL_CHECK" = Some "1"
let spill_corrupt = Sys.getenv_opt "FORMALRV_VM_TEST_SPILL_CORRUPT"
let spill_tables : (Obj.t * (Digest.t, spilled list) Hashtbl.t) list ref = ref []
let spill_stats = Array.make 4 0 (* entries spilled, bytes written, entries read, bytes read *)
let spill_end = ref 0
let spill_chan : (out_channel * in_channel) option ref = ref None
let spill_changed = ref ""
let spill_check_failed m = prerr_endline ("FORMALRV_VM_SPILL_CHECK: "^m); exit 87
let spill_open () = match !spill_chan with
  | Some c -> c
  | None -> try
    let dir,own=match spill_dir with
      | Some d -> d,false
      | None -> let d=Filename.temp_file "resource_vm_spill" "" in Sys.remove d; Sys.mkdir d 0o700; d,true in
    let file=Filename.temp_file ~temp_dir:dir "spill" ".bin" in
    let c=(open_out_bin file,open_in_bin file) in
    spill_chan:=Some c;
    at_exit (fun () -> close_out_noerr (fst c); close_in_noerr (snd c);
      (try Sys.remove file with Sys_error _ -> ()); if own then (try Sys.rmdir dir with Sys_error _ -> ()));
    (* a signal ends the run through [exit], so that the files go *)
    List.iter (fun (s,code) -> try Sys.set_signal s (Sys.Signal_handle (fun _ ->
        prerr_endline (Printf.sprintf "resource_vm: stopped by a signal (exit %d)" code); exit code)) with _ -> ())
      [Sys.sighup,129;Sys.sigint,130;Sys.sigterm,143];
    c
    with Sys_error m ->
      vm_failure "SPILL_IO" ("the spill file cannot be made in "^(match spill_dir with Some d -> d | None -> "the temporary directory")^": "^io_reason m)
let spill_read off n =
  let oc,ic=spill_open () in
  try flush oc; seek_in ic off; really_input_string ic n
  with Sys_error m -> vm_failure "SPILL_IO" m | End_of_file -> vm_failure "SPILL_IO" "the spill file ends early"
let spill_bad_read m = if spill_check then spill_check_failed m else vm_failure "SPILL_IO" m
let spill_flip what s = if spill_corrupt<>Some what || s="" then s else (
  let b=Bytes.of_string s and i=String.length s/2 in
  Bytes.set b i (Char.chr (Char.code (Bytes.get b i) lxor 1)); Bytes.to_string b)
let spill_loc tbl kb =
  match List.assq_opt tbl !spill_tables with
  | None -> None
  | Some idx -> let d=Digest.string kb in
    Option.bind (Hashtbl.find_opt idx d) (List.find_opt (fun l ->
      let stored=spill_read l.sp_off l.sp_klen in
      if Digest.string stored <> d then spill_bad_read "a spilled key reads back other than it was written";
      stored = kb))
let spill_put tbl key v none = try
  let kb=Marshal.to_string key [Marshal.No_sharing] in
  match spill_loc tbl kb with
  | Some l ->
    (* spilled before, read back and taken out again: the same entry, as nothing writes an entry *)
    if spill_check && Digest.string (Marshal.to_string v []) <> l.sp_digest then
      spill_check_failed "an entry taken out of RAM again differs from its spilled copy"
  | None ->
    let vb=Marshal.to_string v [] and oc,_=spill_open () in
    (try output_string oc (spill_flip "key" kb); output_string oc (spill_flip "value" vb) with Sys_error m -> vm_failure "SPILL_IO" m);
    let alive=if not spill_check then None else (let w=Weak.create 1 in Weak.set w 0 (Some (Obj.repr v)); Some w) in
    let l={sp_off= !spill_end;sp_klen=String.length kb;sp_vlen=String.length vb;sp_none=none;sp_digest=Digest.string vb;sp_alive=alive} in
    spill_end:= !spill_end+l.sp_klen+l.sp_vlen;
    let idx=match List.assq_opt tbl !spill_tables with
      | Some i -> i | None -> let i=Hashtbl.create 1024 in spill_tables:=(tbl,i):: !spill_tables; i in
    let d=Digest.string kb in
    Hashtbl.replace idx d (l::Option.value ~default:[] (Hashtbl.find_opt idx d));
    spill_stats.(0)<-spill_stats.(0)+1; spill_stats.(1)<-spill_stats.(1)+l.sp_klen+l.sp_vlen;
    if spill_check then (try Gc.finalise (fun v ->
        if Digest.string (Marshal.to_string v []) <> l.sp_digest then spill_changed:="a spilled entry was changed in RAM after it was spilled") v
      with Invalid_argument _ -> ())
  with e -> vm_failure "SPILL_IO" ("an entry cannot be spilled: "^Printexc.to_string e)
let spill_find tbl key =
  if !spill_tables=[] then None else try
  match spill_loc tbl (Marshal.to_string key [Marshal.No_sharing]) with
  | None -> None
  | Some l ->
    let vb=spill_read (l.sp_off+l.sp_klen) l.sp_vlen in
    spill_stats.(2)<-spill_stats.(2)+1; spill_stats.(3)<-spill_stats.(3)+l.sp_klen+l.sp_vlen;
    if Digest.string vb <> l.sp_digest then spill_bad_read "a spilled entry reads back other than it was written";
    let v=try Marshal.from_string vb 0 with e -> spill_bad_read ("a spilled entry cannot be read back: "^Printexc.to_string e) in
    if spill_check then (
      if Digest.string (Marshal.to_string v []) <> l.sp_digest then spill_check_failed "a spilled entry read back does not marshal to its bytes";
      (match Option.bind l.sp_alive (fun w -> Weak.get w 0) with
       | Some o when Digest.string (Marshal.to_string o []) <> l.sp_digest -> spill_check_failed "a spilled entry was changed in RAM after it was spilled"
       | _ -> ()));
    Some (v,l.sp_none)
  with e -> spill_bad_read ("a spilled entry cannot be read back: "^Printexc.to_string e)
(* the end of a checked run *)
let spill_final () = if spill_check then (
  Gc.full_major ();
  List.iter (fun (_,idx) -> Hashtbl.iter (fun _ ls -> List.iter (fun l ->
      match Option.bind l.sp_alive (fun w -> Weak.get w 0) with
      | Some o when Digest.string (Marshal.to_string o []) <> l.sp_digest -> spill_changed:="a spilled entry was changed in RAM after it was spilled"
      | _ -> ()) ls) idx) !spill_tables;
  if !spill_changed<>"" then spill_check_failed !spill_changed)
let () = at_exit (fun () -> if Sys.getenv_opt "FORMALRV_VM_CACHE_STATS"=Some "1" then
  Printf.eprintf "resource_vm cache: %d entries spilled, %d bytes; %d read back, %d bytes%s\n%!" spill_stats.(0) spill_stats.(1)
    spill_stats.(2) spill_stats.(3) (if spill_check then "; every read checked" else ""))
let () = ignore (spill_open ())
(* provenance.environment: the variables the VM reads that are set (a value that holds a path, with
   a `/`, a `\` or a drive prefix such as `C:`, is shown as "set"); [memory] the memory bounds and
   the run's memory parameters, which change no verdict by construction (a stack too small, or a full
   disk, can only end the run as VM_FAILURE), [other] the rest *)
let environment_provenance () =
  let is_path v = String.contains v '/' || String.contains v '\\'
    || (String.length v >= 2 && v.[1] = ':' && (match v.[0] with 'A'..'Z' | 'a'..'z' -> true | _ -> false)) in
  let memory=["FORMALRV_VM_CACHE_LIMIT";"FORMALRV_VM_CACHE_WORDS";"FORMALRV_VM_CACHE_SCOPE";"FORMALRV_VM_CACHE_STATS";
              "FORMALRV_VM_SPILL_DIR";"FORMALRV_VM_SPILL_CHECK";"TMPDIR";"OCAMLRUNPARAM";"CAMLRUNPARAM"]
  and other=["FORMALRV_VM_ABSTRACT_TABLE_ARGS";"FORMALRV_VM_ACTUAL_SERVICES";"FORMALRV_VM_ARM_MEMO_CHECK";
    "FORMALRV_VM_CM_EXPORT_HULL";"FORMALRV_VM_CM_TRACE";"FORMALRV_VM_DIAG";"FORMALRV_VM_DIAG_EVERY";
    "FORMALRV_VM_EVERY_STEP_ONLY";"FORMALRV_VM_FINDINGS_TRACE";"FORMALRV_VM_FOOTPRINT_POINTS";"FORMALRV_VM_FRESH_LOOPS";
    "FORMALRV_VM_IDLE_TRACE";"FORMALRV_VM_LOC_BLOCK";"FORMALRV_VM_LOC_COUNT_ONLY";"FORMALRV_VM_MEASURE";
    "FORMALRV_VM_MEMORY_TAILS";"FORMALRV_VM_MEMPROF";"FORMALRV_VM_MEMPROF_LIVE";"FORMALRV_VM_MEMPROF_TIME";
    "FORMALRV_VM_NO_ABSTRACT_CASE";"FORMALRV_VM_NO_ARM_MEMO";"FORMALRV_VM_NO_CASE_JOIN";"FORMALRV_VM_NO_FLOOR_CONSTANT";
    "FORMALRV_VM_NO_MERGE_EXACT";"FORMALRV_VM_NO_PARAM";"FORMALRV_VM_NO_PRODUCT_ZERO";"FORMALRV_VM_NO_RECORD_CASE";
    "FORMALRV_VM_NO_REUSE";"FORMALRV_VM_NO_WIRES_DIFFER";"FORMALRV_VM_PARAM_COUNTS_LOOP_REFUSALS";
    "FORMALRV_VM_PARTITION_FACTOR";"FORMALRV_VM_PROGRESS";"FORMALRV_VM_PROGRESS_EVERY";
    "FORMALRV_VM_STAIRCASE_GROUPS";"FORMALRV_VM_STRUCTURE_LIMIT";"FORMALRV_VM_SUM_TERMS";"FORMALRV_VM_TIME_LIMIT";
    "FORMALRV_VM_TEST_SPILL_CORRUPT";"FORMALRV_VM_TEST_CHILD_FAIL";"V44_OBL";"V44_TRACE";"V44_TRACE_DEPTH"] in
  let set names="["^String.concat "," (List.filter_map (fun n -> match Sys.getenv_opt n with
      | Some v -> Some (json_string (n^"="^(if is_path v then "set" else v))) | None -> None) names)^"]" in
  obj ["memory",set memory;"other",set other]
let pf_none_restored ((s:summary),none) = if none && s.ports.pf != pf_none then {s with ports={s.ports with pf=pf_none}} else s
(* FORMALRV_VM_CACHE_WORDS=N: a generation also changes when the current one would hold more than
   N/2 estimated words *)
let cache_words = match Option.bind (Sys.getenv_opt "FORMALRV_VM_CACHE_WORDS") int_of_string_opt with
  | Some n when n > 0 -> Some n | _ -> None
let summary_words (s:summary) =
  let p=s.ports and l=List.length in
  64 + 28 * (l p.borrowed + l p.returned + l p.consumed + l p.private_names + l p.windows
    + l p.unwindowed + l p.rreads + l p.rraw + l p.rwrites + l p.rdecodes + l p.fw + l p.pf.nw + l p.pf.nd
    + l p.pf.np + l p.pf.dq + l p.pf.gw + l s.cexp + l s.cimp + l s.obligations + l s.credit + l s.envelope)
let gen_words : (Obj.t * int ref) list ref = ref []
let gen_words_of tbl = match List.assq_opt tbl !gen_words with
  | Some r -> r | None -> let r=ref 0 in gen_words:=(tbl,r):: !gen_words; r
let gen_words_add tbl s = if cache_words<>None then (let r=gen_words_of tbl in r:= !r+summary_words s)
(* FORMALRV_VM_CACHE_SCOPE=1|2: the entries an outermost single-trip region of a step loop adds
   (level 2: parametric ones too) leave RAM at its end *)
let cache_scope_level = match Sys.getenv_opt "FORMALRV_VM_CACHE_SCOPE" with Some "1" -> 1 | Some "2" -> 2 | _ -> 0
let cache_scope : (unit -> unit) list ref option ref = ref None
let cache_scoped cond f =
  if not (cache_scope_level>0 && cond && !cache_scope=None) then f () else begin
    let log=ref [] in
    cache_scope:=Some log;
    let finish ()=cache_scope:=None; List.iter (fun k -> k ()) !log in
    match f () with v -> finish (); v | exception e -> finish (); raise e
  end
let gen_find (cur:('a,summary) Hashtbl.t) (old:('a,summary) Hashtbl.t ref) key =
  match Hashtbl.find_opt cur key with
  | Some _ as r -> r
  | None -> (match Hashtbl.find_opt !old key with
    | Some v as r -> Hashtbl.remove !old key; Hashtbl.add cur key v; gen_words_add (Obj.repr cur) v; r
    | None ->
      (match spill_find (Obj.repr cur) key with
       | Some x -> let v=pf_none_restored x in Hashtbl.add cur key v; gen_words_add (Obj.repr cur) v; Some v
       | None -> None))
let gen_add ?(param=false) (cur:('a,summary) Hashtbl.t) (old:('a,summary) Hashtbl.t ref) key v =
  let tbl=Obj.repr cur in
  let full=match cache_words with
    | Some limit -> Hashtbl.length cur>0 && !(gen_words_of tbl)+summary_words v>limit/2 | None -> false in
  if Hashtbl.length cur >= cache_limit || full then (
    cache_drops := !cache_drops + Hashtbl.length !old;
    Hashtbl.iter (fun k (s:summary) -> spill_put tbl k s (s.ports.pf==pf_none)) !old;
    if cache_words<>None then gen_words_of tbl:=0;
    old := Hashtbl.copy cur; Hashtbl.reset cur);
  Hashtbl.add cur key v; gen_words_add tbl v;
  match !cache_scope with
  | Some log when not param || cache_scope_level>=2 ->
    log:=(fun () -> List.iter (fun (t:('a,summary) Hashtbl.t) -> match Hashtbl.find_opt t key with
        | Some s -> Hashtbl.remove t key; spill_put tbl key s (s.ports.pf==pf_none)
        | None -> ()) [cur; !old]) :: !log
  | _ -> ()
(* Printed contracts as the verdict's basis (specs/DESIGN_v2.md, 2026-10-05). All off by default.
   --require-specs: every called gadget has a complete constant contract and every printed contract
   was checked against a body in this run. --collect-contract-violations: contract refusals are
   listed, never admitted. *)
let require_specs=ref false
(* `--statement K`: the program's body is reduced to its K-th top-level statement (1 is the first), as
   written and at its own time. A piece of a listing for a localized audit: the gadgets that statement
   reaches are walked with the arguments the program gives them, and nothing else is. The verdict is the
   verdict of that reduced program, not of the listing: it carries `program_statement` ("K/N"), and
   `--require-specs` refuses the option. 0: the whole program. *)
let only_statement=ref 0
(* `--inner J` (with `--statement K`): the K-th statement is one call of a gadget G, and that call is
   given a copy of G (named G~inner, with G's printed contract) whose body is G's J-th top-level
   statement (1 is the first), as written and at its own time: a piece of that call for a localized
   audit (one range loop of a transform, say). A statement of a body keeps its time: a statement with
   a time stamp is placed by it, a loop without one starts with the frame, unless an earlier statement
   of the body has a span that varies over the region (FORMALRV_VM_ABSTRACT_TABLE_ARGS=1 can make one):
   later statements are then timed from its end, and the piece starts them with the frame. Every other
   call of G keeps G's whole body. Everything else is as for `--statement`: the gadgets the statement
   reaches are walked with the arguments it gives them, the verdict is that reduced program's and
   carries `program_inner` ("G:J/N"), and `--require-specs` refuses the option. What the pieces of one
   call do not check together is what G's statements do side by side: storage, capacity, records one
   writes and another reads, the order of their times (CHAIN), and the sums of a contract's profile
   over them. 0: G's whole body. *)
let only_inner=ref 0
(* `--trips LO:HI` (with `--inner J`): G's J-th statement is a loop `for A <= v < B step S ns:` (or
   `every P ns:`) whose body statements all have time stamps, and the copy walks its trips
   max(A, LO) .. min(B, HI) - 1 only, each at its own time: the loop is written from
   X = min(B, max(A, LO)) to min(B, max(X, HI)) (the listing's truncated subtraction), and every body
   statement's stamp is moved by the time of the trips left out before it, (Σ t < X - A . S[v := t + A])
   for a step loop, (X - A)*P for an `every` loop (P not depending on v), so trip v starts where the
   whole loop starts it. What the parts of one loop do not check together is what their trips do side by side
   (a record one part writes and a later part reads, trips that run at once). "": the whole loop. *)
let only_trips=ref ""
(* `--root "G(a, b, ...)"`: the program's body is one call of the gadget G at time 0, with these
   arguments (expressions over the listing's parameters and inputs, as in a call statement). A piece
   for a localized audit of a gadget below the program's top level: G and what it reaches are walked
   as that call walks them, in the program's registers. The arguments are the caller's to choose: the
   VM does not check that the program ever makes this call. The verdict is that reduced program's,
   carries `program_root` (the call's text), and `--require-specs` refuses the option. A gadget that
   uses storage its callers allocate does not validate alone (USE_BEFORE_ALLOCATION at the end of
   the walk); its measurements are then in the diagnostics only. `--root @FILE` reads the call from a
   file. "": the listing's program. *)
let only_root=ref ""
(* Protocol finding `would_refuse_require_specs` (report only). A check that --require-specs adds
   is written inside [rs_check]. With the option it runs as written. Without it, it runs to find
   what the option would refuse: its first refusal is kept (code, line) and nothing is raised;
   once one is kept the later checks are skipped, as the option's run would have ended there.
   Up to that refusal the two runs are the same walk (the option changes nothing else), so the
   kept refusal is the option's own, except where the option's refusal is raised inside a walk
   that a caller answers with another walk (a parametric or whole-range walk): the option's run
   then goes on and ends at the first refusal that no caller answers. *)
let pf_would_refuse : (string * int) option ref = ref None
let rs_check f =
  if !require_specs then f ()
  else if !pf_would_refuse=None then (try f () with
    | Error(code,_,line) -> pf_would_refuse:=Some (code,line)
    | Time_limit _ as e -> raise e
    | Split_loop _ | Residue_split _ -> pf_would_refuse:=Some ("NONUNIFORM_LOOP",0)
    | _ -> pf_would_refuse:=Some ("EXCEPTION",0))
(* --report-contracts: the per-gadget measurements (`contracts`, `unreached_gadgets`) in the report,
   as under --require-specs, with no other effect. *)
let report_contracts=ref false
(* --exact-footprints: no footprint is taken from a symbolic region whose borrowed sites may coincide
   (see apply_contract); every reported footprint is then measured at the called instances. *)
let exact_footprints=ref false
(* Under --exact-footprints: the most points of a region that are enumerated to measure a footprint
   per instance (FORMALRV_VM_FOOTPRINT_POINTS). A larger region keeps the region bound. *)
let footprint_points = match Option.bind (Sys.getenv_opt "FORMALRV_VM_FOOTPRINT_POINTS") int_of_string_opt with
  | Some n when n>0 -> n | _ -> 4096
(* a machine input file was given (--machine) *)
let machine_given=ref false
(* The fields of a maintenance contract that the round body is measured against. Every other field
   of a maintenance contract (decoders, blocks, logical_ancilla, period, syndrome_bits) is a model
   input: no body verifies it. `spec inputs.<contract>` restates such fields as authored input; it
   lives in the machine file, which pins it. *)
let maintenance_verified=["round";"block_qubits";"measure_qubits";"gates";"classical_data_bandwidth";"ancilla_bandwidth";"qubit_routing_bandwidth";
  (* rule 4b's switch: no quantity, the VM applies it itself *)
  "round_credit";
  (* a phase's measure bits: at least the syndrome bits its round body writes *)
  "syndrome_bits";
  (* compared by the classical-memory rule: decoder_window_rounds = the machine's field, and
     buffer_bits = decoder_window_rounds x the measure bits of one round (DECODER_WINDOW) *)
  "buffer_bits";"decoder_window_rounds"]
(* `blocks` of a per-code contract is fixed by the data register (blocks x block_qubits = its width)
   exactly when that contract is the only one; with several codes the split is not. *)
let single_code=ref false
(* the declared maintenance mode of the listing being checked *)
let maintenance_declared : string option ref = ref None
(* The round gadget an explicit declaration names, and whether the program walk called it on qubits
   of the data register. *)
let explicit_round : string option ref = ref None
let explicit_name="maintenance explicit"
let maintenance_input spec k =
  not (List.mem k maintenance_verified)
  && not (k="blocks" && !single_code)
  && not (List.mem_assoc "decode_batch_rounds" spec && (k="decoders" || k="decode_batch_rounds"))
let input_name name = if String.length name>7 && String.sub name 0 7="inputs." then Some (String.sub name 7 (String.length name-7)) else None
let collect_violations=ref false
(* Walks whose refusal a caller may answer with a narrower or exact walk (a parametric walk, a walk
   over a loop's whole range): there a contract refusal is raised as usual, never collected. *)
let speculation=ref 0
let violations : ((string * string) * (string * Z.t * Z.t * string)) list ref = ref []
(* Per gadget whose contract check ran: instances checked, and the largest footprint, span and
   service peaks and the hull of the busy windows they were measured at. *)
type contract_measure={mutable cinstances:int;
  (* Of those, the checks that ran inside a parametric or whole-range walk. There the callee is
     measured over a region of argument values, not at one called instance: the figures are bounds
     over the region (for example two borrowed blocks that coincide at the called arguments are
     counted apart), sound and possibly above the measurement at the instances called. The verdict
     does not depend on it: a contract the region's bound exceeds makes that walk fail and the exact
     walk decide. FORMALRV_VM_NO_PARAM=1 measures every instance exactly. *)
  mutable csymbolic:int;mutable cfoot:Z.t;
  (* footprints: [cfoot] over the checks at called instances (and, under --exact-footprints, over
     symbolic checks whose sites are pairwise disjoint over the region: exact at each instance);
     [cbound] over the other symbolic checks, a bound over their regions; [cmeasured] counts the former *)
  mutable cbound:Z.t;mutable cmeasured:int;
  (* under --exact-footprints: how many `qubits` checks of each kind (see apply_contract) *)
  mutable cchecks:(string*int) list;mutable cspan:Z.t;cpeaks:int array;mutable cwindow:(Z.t*Z.t) option}
let contract_measures : (string, contract_measure) Hashtbl.t = Hashtbl.create 64
(* Was a contract of this gadget measured against an instance the program's summary is made of (or
   a maintenance round body)? Where the program's walk was refused there is no such summary, and
   the report of a refused run lists the measurements made up to the refusal, as it always did. *)
let contract_measured name =
  if !program_walked then reach_has !program_reach name || reach_has !round_body_reach name
  else Hashtbl.mem contract_measures name
(* (spec, field) pairs some check read in this run. *)
let spec_reads : (string * string, unit) Hashtbl.t = Hashtbl.create 256
(* The pre-contract summary and declared span of the latest call whose contract was applied. *)
let last_contract_input : (string * summary * Z.t) option ref = ref None
let maintenance_rounds : (string * string) list list ref = ref []
let maintenance_decode : (string * string) list list ref = ref []
let maintenance_routing_undeclared=ref false
let loc_count_only = Sys.getenv_opt "FORMALRV_VM_LOC_COUNT_ONLY" = Some "1"
let budget_check line code label actual limit = if actual>limit && not loc_count_only then fail line code (Printf.sprintf "%s: reservation %d exceeds limit %d" label actual limit)
let budget_check_z line code label actual limit = if Z.gt actual limit && not loc_count_only then
  fail line code (Printf.sprintf "%s: reservation %s exceeds limit %s" label (Z.to_string actual) (Z.to_string limit))
let sweep ?(bvol=Z.zero) ?(qvol=Z.zero) ?(qbvol=Z.zero) ?(opc=Array.make nopc Z.zero) ?(profile=false) ?lower events finish ops calls loops compressed =
  let events=List.sort(fun a b->let c=Z.compare a.at b.at in if c<>0 then c else
    let c=compare a.line b.line in if c<>0 then c else compare a.memory b.memory) events in
  let start=match events with e::_->e.at | []->finish in
  let live=ref 0 and peak=ref 0 and minimum=ref 0 and used=zero() and peaks=zero() in
  let blocks_live=ref 0 and vol=ref Z.zero and q_live=ref 0 and qv=ref Z.zero and qb_live=ref 0 and qbv=ref Z.zero in
  (* design T: what the frame holds from each instant on, newest first: (time, level) entries, see below *)
  let levels=ref [] in
  let rec run = function
  | []->()
  | e::rest->
    (* Net all same-time service deltas: finishes and starts share a boundary.
       Memory preserves source order; a negative total reveals unmatched frees. *)
    let same,tail=let rec take xs acc=match xs with x::ys when Z.equal x.at e.at->take ys (x::acc) | _->List.rev acc,xs in take rest [e] in
    let before= !live and top=ref min_int in
    List.iter(fun x->live:=signed_add x.line !live x.memory;
      minimum:=min !minimum !live;
      peak:=max !peak !live;
      top:=max !top !live;
      Array.iteri(fun i d->used.(i)<-signed_add x.line used.(i) d)x.services;
      blocks_live:= !blocks_live+x.blocks;q_live:= !q_live+x.q;qb_live:= !qb_live+x.qb) same;
    (* Design T. While the events of one instant are taken, the level passes through the values
       after each of them. If none is above the level before the instant (the instant only
       releases), the frame holds at most that earlier level until the instant's last event and
       its new level from then on: one entry, the new level at the instant. Otherwise the largest
       value is held at the instant, and the new level from the next nanosecond on (times are
       whole nanoseconds). *)
    if profile then levels:=(if !top<=before then [e.at, !live] else [Z.succ e.at, !live;e.at, !top]) @ !levels;
    Array.iteri(fun i n->if n<0 then fail e.line "INTERNAL" "negative service demand";peaks.(i)<-max peaks.(i) n)used;
    (* live blocks times the time to the next event; any still live are charged to the frame's end *)
    (let upto=match tail with y::_ -> Z.sub y.at e.at | [] -> Z.max Z.zero (Z.sub finish e.at) in
     vol:=Z.add !vol (Z.mul (Z.of_int (max 0 !blocks_live)) upto);
     qv:=Z.add !qv (Z.mul (Z.of_int (max 0 !q_live)) upto);
     qbv:=Z.add !qbv (Z.mul (Z.of_int (max 0 !qb_live)) upto));
    run tail in run events;
  if Array.exists((<>)0) used then fail 0 "MAINTENANCE_RETAINED" "a maintained patch outlives the frame that allocated it";
  (* The service-busy window: from the first to the last event that changes a service reservation.
     An event is laid at its numeric time. An event laid from the frame's oldest base is at its exact
     time; once a statement of varying length has moved the base, later statements are laid at the
     base's upper bound, so their exact times are no later than laid (hi is an upper bound) but may be
     earlier. They still run after the start of the first statement that moved a base, which is laid
     from the oldest base and so exact: [lower]. The window starts at the earlier of the two. *)
  let busy=List.fold_left (fun acc (e:event) -> if Array.exists ((<>) 0) e.services then
      (match acc with None -> Some (e.at,e.at) | Some (a,b) -> Some (Z.min a e.at,Z.max b e.at)) else acc) None events in
  let busy=Option.map (fun (a,b) -> (match lower with Some t -> Z.min a t | None -> a),b) busy in
  {credit=[];first_off=None;start;finish;peak= !peak;minimum= !minimum;retained= !live;services=peaks;ops;bvol=Z.add bvol !vol;qvol=Z.add qvol !qv;qbvol=Z.add qbvol !qbv;opc;cpk=cm_zero;cpt=cm_zero;ctail=Z.zero;cexp=[];cimp=[];calls;loops;compressed;ports=no_ports;obligations=[];reach=0;exact=None;select=None;envelope=[];busy;
   (* design T: only where every event is at its exact time (no moved base: [lower] is then absent) *)
   tail=(if profile && lower=None then Some (tail_of_levels (max 0 !live) !peak (List.rev !levels)) else None)}

(* The staircase service charge of one region of an `every` loop (proto F1, 2026-10-04; user
   decision of 2026-10-04: every GE2021 result must pass the independent resource VM, and VM
   changes come only as general, sound refinements).
   The region's [n] trips start [period] apart; trip j (from 0) reserves at most [unit] per service,
   and only inside [c0 + j*period, c1 + j*period) relative to the region start (the body's busy
   window, the assumption under which [o] = ceil((c1-c0)/period), capped by the trip overlap, bounds
   the trips reserving at once). The flat charge is o*unit over the clipped window [w0, w1), and
   every trip has ended its reservation by w1. The staircase instead charges
     up-step j   (+unit) at u_j = c0 + j*period,              j = 0 .. o-1,
     down-step k (-unit) at d_k = min(w1, c1 + (n-o+k)*period), k = 0 .. o-1,
   both clipped to [w0, w1].
   Soundness. Let A(t) be the trips whose window has opened by t and D(t) the down-steps fired by t.
   At most o trips reserve at once, and only trips j < A(t), so live(t) <= min(A(t), o), which is the
   count of up-steps fired. If down-step k has fired, every trip j <= n-o+k has closed its window
   (it closes by c1 + j*period <= d_k unclipped, and by w1 in any case), so live(t) <= o - D(t) when
   D(t) >= 1, and live(t) <= min(A(t),o) - D(t) follows (A(t) <= n, o <= n). So the staircase,
   min(A(t),o) - D(t), bounds the live trips at every instant, per service. Every step interval
   [u_k, d_k) lies inside [w0, w1), so the curve is pointwise at or below the flat charge: no new
   refusal of any service check can arise, and nothing else (times, ports, memory, records) changes.
   Grouping (more than [staircase_groups] steps): consecutive steps share one up-step at the group's
   earliest up and one down-step at its latest down, which moves starts earlier and ends later only.
   None (fall back to the flat pair) unless period > 0, 1 < o <= n, the region's services are
   exactly o*unit, and u_k < d_k for every k (so the curve never goes negative). *)
let staircase_groups = match Sys.getenv_opt "FORMALRV_VM_STAIRCASE_GROUPS" with
  | Some n -> (try max 1 (int_of_string n) with Failure _ -> 4096) | None -> 4096
let staircase_regions = ref 0
let staircase line duration (w0,w1) (s:summary) (period,n,o,(c0,c1),unit) =
  if Z.sign period<=0 || o<=1 || n<o || not (Z.lt c0 c1) || not (Z.lt w0 w1)
     || Array.length unit<>Array.length s.services
     || not (Array.for_all2 (fun a u -> a=mul line o u) s.services unit) then None else
  let clip x=Z.max w0 (Z.min x w1) in
  let up j=clip (Z.add c0 (Z.mul (Z.of_int j) period))
  and down k=clip (Z.min w1 (Z.add c1 (Z.mul (Z.of_int (n-o+k)) period))) in
  let ok=ref true in
  for k=0 to o-1 do if not (Z.lt (up k) (down k)) then ok:=false done;
  if not !ok then None else (
    incr staircase_regions;
    diag_bump diag_partitions (Printf.sprintf "staircase line %d" line);
    let size=(o+staircase_groups-1)/staircase_groups in
    let groups=(o+size-1)/size in
    Some (List.concat (List.init groups (fun g ->
      let first=g*size and last=min o ((g+1)*size)-1 in
      let k=last-first+1 in
      let amount=Array.map (fun u->mul line k u) unit in
      [up first,amount;down last,Array.map (~-) amount]))))

(* The memory staircase of one region of an `every` loop (H). The region's [n] trips start [period]
   apart. Trip j starts no earlier than j*period and ends no later than e_j = min(duration,
   width + j*period), both relative to the region start; while it runs it holds at most [unit]
   qubits (the body's peak), and from its end on exactly its retained storage, of which [kept] =
   max(0, retained) is counted. At most [o] trips run at once (the bound the flat charge uses).
   The flat charge is (n-1)*kept + o*unit from the region's start to its end. The staircase charges
     +kept          at j*period,                                j = 0 .. n-1   (trip j has started),
     +(unit - kept) at j*period,                                j = 0 .. o-1,
     -(unit - kept) at min(duration, width + (n-o+k)*period),   k = 0 .. o-1.
   Soundness. At time t let S be the trips started (S <= A(t) = the +kept steps fired), I of them
   running and S - I ended. The region holds at most I*unit + (S - I)*kept = S*kept + I*(unit-kept)
   (unit >= kept >= 0; an ended trip with negative retained storage holds less than nothing, which
   the region's end event settles, as before). I <= min(A(t), o) - D(t), D the down-steps fired,
   by the argument of [staircase] above. So the curve A*kept + (min(A,o) - D)*(unit-kept) bounds
   the region's qubits at every instant; it is at most n*kept + o*(unit-kept) <= the flat charge,
   so no check can newly fail. Starts are lower bounds and ends upper bounds; the amounts are those
   of the flat charge. Above [staircase_groups] steps consecutive steps are grouped at the group's
   earliest up and latest down.
   A period of 0 is every trip starting at once (o = n): one step up, one down.
   None (the flat charge stands) unless period >= 0, 1 <= o <= n, unit >= kept, the region's peak is
   exactly (n-1)*kept + o*unit, and every up-step precedes its down-step.
   Design T (VM_PEAK_STAIRCASE.md, 9.3 and 9.4). With the body's tail (in the trip's own time: 0 at
   the trip's start), the trip that is j periods old is charged T(j*period) = max(kept,
   tail(j*period)) instead of [unit]:
     +(T(j*period) - kept)       at j*period,                              j = 0 .. o-1,
     -(T((o-1-k)*period) - kept) at min(duration, width + (n-o+k)*period), k = 0 .. o-1.
   A region is a run of consecutive trips of one loop at the loop's period. A loop cut at a
   pivot is two regions, each charged for its own trips with its own body's tail: the argument
   below uses only the ages of a region's own trips, so a region's steps bound its trips whatever
   its neighbour lays (after its last start they keep the youngest ranks' charges: an over-count
   at the seam, as H's). Residue classes are not regions: their bodies are joined into one
   ([merge_exclusive], the larger tail at each time of the body's clock) and the region is charged
   for every trip of the range with that body.
   Soundness. An `every` loop starts trip j exactly j*period after the region's start (the body has
   a tail only if no base moved in it, and trips laid from a gap base come here without one). Call
   C_i = T(i*period) the charge of the trip that is i periods old; C_0 = unit. Between two starts
   the trip charged C_i has an age above i*period and below (i+1)*period, where it holds at most
   tail(i*period): a tail never increases. At an instant where a trip starts, the trips written
   out stand in trip order, so the older trips' statements of that instant are taken before the
   new trip's. While they are taken, the trip charged C_i passes through its level before the
   instant, through values not above that level, and through values that tail((i+1)*period)
   bounds (what a step at an instant bounds: [tail_of_levels]); all are at most C_i, and the new
   trip holds nothing yet: the region is within the charge of the period before. When the new
   trip's statements are taken, each older trip is at its level after the instant, at most
   tail((i+1)*period) = C_(i+1), its new charge, and the new trip holds at most unit. So with S
   trips started and R running the region holds at most S*kept + the sum over i < R of
   (C_i - kept), whose terms are nonnegative and never increase with i. R <= min(A, o) - D as
   above. The up-steps add the terms in order of i, and all of them have fired before the first
   down-step (required below); the down-steps take the terms of the highest i away first, so after
   D of them the curve holds the o - D largest terms: a bound for any R <= o - D. T <= unit term by
   term, so the curve is at or below H's. Without a tail, with more than [staircase_groups] trips
   in flight, or when a clipped down-step would not follow the last up-step: H's steps. *)
let memory_staircase line duration (s:summary) (period,n,o,unit,kept,width,tail) =
  if Z.sign period<0 || o<1 || n<o || unit<kept || kept<0 || Z.sign width<=0 || Z.sign duration<=0
     || s.peak<>add line (mul line (n-1) kept) (mul line o unit) then None else
  let clip x=Z.min x duration in
  let up j=clip (Z.mul (Z.of_int j) period)
  and down k=clip (Z.add width (Z.mul (Z.of_int (n-o+k)) period)) in
  let ok=ref true in
  for k=0 to o-1 do if not (Z.lt (up k) (down k)) then ok:=false done;
  if not !ok then None else (
    diag_bump diag_partitions (Printf.sprintf "memory-staircase line %d" line);
    let grouped count f =
      let size=(count+staircase_groups-1)/staircase_groups in
      List.concat (List.init ((count+size-1)/size) (fun g ->
        let first=g*size and last=min count ((g+1)*size)-1 in f first last (last-first+1))) in
    let aged=match tail with
      | Some ((_,u1)::_ as steps) when o>1 && o<=staircase_groups && u1=unit && Z.lt (up (o-1)) (down 0) ->
        let part j=max 0 (min unit (tail_at steps (Z.mul (Z.of_int j) period)) - kept) in
        let parts=Array.init o part in
        if Array.for_all (fun x -> x=unit-kept) parts then None else Some parts
      | _ -> None in
    let flight=match aged with
      | Some parts ->
        diag_bump diag_partitions (Printf.sprintf "tail-staircase line %d" line);
        List.filter (fun (_,dm) -> dm<>0)
          (List.init o (fun j -> up j,parts.(j)) @ List.init o (fun k -> down k,-parts.(o-1-k)))
      | None -> if unit=kept then [] else
      grouped o (fun first last k -> [up first,mul line k (unit-kept);down last,-(mul line k (unit-kept))]) in
    let started=if kept=0 then [] else grouped n (fun first _ k -> [up first,mul line k kept]) in
    Some (List.sort (fun (a,x) (b,y) -> let c=Z.compare a b in if c<>0 then c else compare x y) (flight @ started),
          mul line n kept))

(* Translation-invariant reuse of flat gadget summaries. A gadget qualifies when
   its body has no loops, guards or calls, its span mentions no formal, and every
   formal occurs only as a pure operand offset reg[f + c] or reg[f + a:f + b].
   Then all timing, services, peaks and counts are independent of the formal
   arguments, and every site of formal f moves by the same delta. At reuse the
   register bounds and the separation of formals sharing a register are
   re-checked with the current bounds; anything ambiguous walks the body again. *)
type shape_entry={sformal:string;sreg:string;slo:Z.t;shi:Z.t}
let offset_shapes : (string, shape_entry list option) Hashtbl.t = Hashtbl.create 16
(* Fix I. Gadgets whose summary must not be reused by translation, although the scan below reads
   them: a register that holds a formal's sites also holds an operand no formal places (a fixed
   address, a global, a parity family's binder), or a formal places a `source` record cell.
   Translation moves a port site by the formal whose region contains it at the first call. A site
   no formal places stays where it is at every call; at the first call it may lie inside a formal's
   region, or be merged with a formal's site into one port site, and would then be moved with the
   formal, or counted once for two. Nothing in a stored summary tells the two kinds apart, so such
   a gadget is walked at every placement. (A `source` cell is recorded under the register
   "source c", which no formal region names: it would not be moved at all.) *)
let reuse_unsafe : (string, unit) Hashtbl.t = Hashtbl.create 16
let operand_re = Str.regexp "\\([a-z]+\\)\\[\\([^]]*\\)\\]"
let mentions_name name text =
  let re=Str.regexp ("\\(^\\|[^A-Za-z0-9_']\\)"^Str.quote name^"\\($\\|[^A-Za-z0-9_']\\)") in
  try ignore(Str.search_forward re text 0); true with Not_found -> false
let offset_shape (g:gadget) span_text =
  match Hashtbl.find_opt offset_shapes g.name with
  | Some r -> r
  | None ->
    let result = try
      if List.exists (fun f -> mentions_name f span_text) g.formals then raise Exit;
      let extents = Hashtbl.create 8 in
      let fixed_regs = ref [] and source_formal = ref false in
      let endpoint e =
        let e=trim e in
        match match_re "\\([A-Za-z_][A-Za-z0-9_']*\\)\\( *\\+ *\\([0-9]+\\)\\)?" e with
        | Some (f::rest) when List.mem f g.formals ->
            let c=match rest with [_;n] when n<>"" -> Z.of_string n | _ -> Z.zero in Some f,c
        | _ -> if List.exists (fun f -> mentions_name f e) g.formals then raise Exit else None,Z.zero in
      List.iter (fun (n:node) ->
        if n.children<>[] then raise Exit;
        let t=n.text in
        if starts "for " t || starts "when " t || find t "call "<>None then raise Exit;
        let rest=Buffer.create (String.length t) and pos=ref 0 in
        (try while true do
          let i=Str.search_forward operand_re t !pos in
          let reg=Str.matched_group 1 t and inner=Str.matched_group 2 t and j=Str.match_end () in
          Buffer.add_string rest (String.sub t !pos (i - !pos)); Buffer.add_char rest ' ';
          pos:=j;
          let reg=match reg with "d"->"data" | "a"->"ancilla" | "s"->"syndrome" | r->r in
          let sourced=ends "source" (trim (String.sub t 0 i)) in
          (match split ~sep:':' inner with
           | [a] -> (match endpoint a with
               | Some f,c -> let key=(f,reg) in
                   if sourced then source_formal:=true;
                   let lo,hi=Option.value ~default:(c,Z.succ c) (Hashtbl.find_opt extents key) in
                   Hashtbl.replace extents key (Z.min lo c,Z.max hi (Z.succ c))
               | None,_ -> fixed_regs:=reg:: !fixed_regs)
           | [a;b] -> (match endpoint a, endpoint b with
               | (Some f,c),(Some f2,d) when f=f2 -> let key=(f,reg) in
                   if sourced then source_formal:=true;
                   let lo,hi=Option.value ~default:(c,Z.succ d) (Hashtbl.find_opt extents key) in
                   Hashtbl.replace extents key (Z.min lo c,Z.max hi (Z.succ d))
               | (None,_),(None,_) -> fixed_regs:=reg:: !fixed_regs
               | _ -> raise Exit)
           | _ -> raise Exit)
        done with Not_found -> ());
        Buffer.add_string rest (String.sub t !pos (String.length t - !pos));
        let outside=Buffer.contents rest in
        if List.exists (fun f -> mentions_name f outside) g.formals then raise Exit) g.body;
      if !source_formal || Hashtbl.fold (fun (_,reg) _ acc -> acc || List.mem reg !fixed_regs) extents false then
        Hashtbl.replace reuse_unsafe g.name ();
      Some (Hashtbl.fold (fun (f,reg) (lo,hi) acc -> {sformal=f;sreg=reg;slo=lo;shi=hi}::acc) extents [])
    (* Any operand this conservative scan cannot read (for example a nested
       table read data[T[x]]) only makes the gadget ineligible for reuse. *)
    with Exit | Error _ -> None in
    Hashtbl.replace offset_shapes g.name result; result
type template={targs:(string*affine) list;tbounds:(string*(int*int)) list;tsummary:summary_t}
(* An obligation inside a loop region must hold on every trip: replace the loop
   symbol by its enclosing hull, exactly as [repeat_ports] does for ports. *)
let hull_obligations symbol first count obligations =
  compact_obligations @@ List.rev_map (fun ((reg,base,n) as o) -> match List.assoc_opt symbol base.terms with
    | None -> o
    | Some k -> let at=if Z.sign k>=0 then first else first+count-1 in
      (reg,{c=Z.add base.c (Z.mul k (Z.of_int at));terms=List.remove_assoc symbol base.terms},
       Z.add n (Z.mul (Z.abs k) (Z.of_int (count-1))))) obligations
(* Which formals to try as parameters. This choice affects only speed: the
   parametric walk itself is the proof. A formal qualifies when every
   occurrence outside brackets is inside a call argument that is again passed
   to a qualifying callee formal (greatest fixpoint, optimistic on recursion). *)
let param_formal_cache : (string, string list) Hashtbl.t = Hashtbl.create 64
let param_strict_cache : (string, string list) Hashtbl.t = Hashtbl.create 64
let param_in_progress : (string, unit) Hashtbl.t = Hashtbl.create 8
(* Gadgets whose parametric walk was refused on a resource-profile bound. The refusal is a property
   of the gadget's summary, so the parametric walk is not retried: callers go straight to the exact
   walk, which is always sound. *)
let profile_failed : (string, unit) Hashtbl.t = Hashtbl.create 16
let is_ident_start c = (c>='a' && c<='z') || (c>='A' && c<='Z') || c='_'
let is_ident_char c = is_ident_start c || (c>='0' && c<='9') || c='\''
let outside_identifiers text =
  let n=String.length text and depth=ref 0 and i=ref 0 and acc=ref [] in
  while !i<n do
    let ch=text.[!i] in
    if ch='[' then (incr depth;incr i)
    else if ch=']' then (decr depth;incr i)
    else if is_ident_start ch && (!i=0 || not(is_ident_char text.[!i-1])) then (
      let j=ref(!i+1) in while !j<n && is_ident_char text.[!j] do incr j done;
      if !depth=0 then acc:=(String.sub text !i (!j - !i), !i):: !acc;
      i:= !j)
    else incr i
  done; !acc
(* Proto F6: identifiers inside the brackets of a table read T[...] (T an input or listing table),
   at any depth. Used when a parametric walk refuses because a table is read at a parameter's
   whole range: those formals are then kept concrete for the gadget and the walk is retried with
   the rest (as for a non-affine parameter), so the parametric summary is one per index value. *)
let table_index_identifiers text =
  let n=String.length text and acc=ref [] and stack=ref [] and i=ref 0 in
  let is_table name = Hashtbl.mem input_tables name || Hashtbl.mem bounded_tables name in
  while !i<n do
    let ch=text.[!i] in
    if ch='[' then (
      (* the identifier just before the bracket *)
      let j=ref (!i-1) in while !j>=0 && text.[!j]=' ' do decr j done;
      let e= !j+1 in while !j>=0 && is_ident_char text.[!j] do decr j done;
      let name=if e> !j+1 then String.sub text (!j+1) (e- !j-1) else "" in
      stack:=is_table name :: !stack; incr i)
    else if ch=']' then ((match !stack with _::r->stack:=r | []->()); incr i)
    else if is_ident_start ch && (!i=0 || not(is_ident_char text.[!i-1])) then (
      let j=ref(!i+1) in while !j<n && is_ident_char text.[!j] do incr j done;
      if List.mem true !stack then acc:=String.sub text !i (!j - !i) :: !acc;
      i:= !j)
    else incr i
  done; !acc
(* The places of a text that read as "x and y differ" on two names, as the compiler prints it:
   1 - (1 - (x - y + (y - x))). A formal that stands in a loop bound, a time or a selector only
   inside such a place can still be tried as a parameter: where the expression is that form on
   such parameters (and numbers), the affine evaluator gives it the value 1 under an obligation
   ([eval]). The test is on the text, and what stands around the place can make the expression
   another one (a factor after it). So a formal spared here is a strict parameter
   ([strict_params]): no evaluator but the affine one reads it, and where the rule does not give
   the expression its value the parametric walk ends for that formal, which is then kept at the
   caller's values as before. None under FORMALRV_VM_NO_WIRES_DIFFER=1. *)
let wires_differ_re =
  let name="[A-Za-z_][A-Za-z0-9_']*" in
  Str.regexp ("1 - (1 - (\\("^name^"\\) - \\("^name^"\\) \\+ (\\2 - \\1)))")
let wires_differ_spans text =
  if not wires_differ_on then [] else
  let rec from i acc =
    match (try Some (Str.search_forward wires_differ_re text i) with Not_found -> None) with
    | None -> acc
    | Some a ->
      let b=Str.match_end () in
      (* not the end of a longer number or name (21 - (1 - ...)) *)
      let whole= a=0 || not (is_ident_char text.[a-1]) in
      from b (if whole then (a,b)::acc else acc) in
  if String.length text<27 then [] else from 0 []
let rec param_formals gadgets (g:gadget) =
  match Hashtbl.find_opt param_formal_cache g.name with
  | Some r->r
  | None when Hashtbl.mem param_in_progress g.name -> g.formals
  | None->
    Hashtbl.replace param_in_progress g.name ();
    let formal=Hashtbl.create 16 in List.iter(fun f->Hashtbl.replace formal f ())g.formals;
    let bad=Hashtbl.create 16 and uses=ref [] in
    let spared=Hashtbl.create 4 in
    let mark text limit =
      let exempt=wires_differ_spans text in
      List.iter(fun (w,p)->if p<limit && Hashtbl.mem formal w then (
        if List.exists (fun (a,b) -> a<=p && p<b) exempt then Hashtbl.replace spared w ()
        else Hashtbl.replace bad w ()))(outside_identifiers text) in
    mark g.span_text max_int;
    let rec visit (n:node) =
      let t=n.text in
      (match (if starts "@" t then find t " call " else None) with
       | None->mark t max_int
       | Some p->
         mark t p;
         (try
           let rest=trim (String.sub t (p+6) (String.length t-p-6)) in
           let callee,args=split_at 0 rest "(" in
           let callee=trim callee in
           let callee=if starts "uncompute " callee then "!rev!"^trim(sub callee 10 (String.length callee)) else callee in
           let args=split (sub args 0 (String.length args-1)) in
           List.iteri(fun i a->List.iter(fun (w,_)->if Hashtbl.mem formal w then uses:=(w,callee,i):: !uses)(outside_identifiers a)) args
         with Error _ | Invalid_argument _ | Not_found -> mark t max_int));
      List.iter visit n.children in
    List.iter visit g.body;
    let ok f = not(Hashtbl.mem bad f) && List.for_all(fun (w,callee,i)->w<>f ||
        (match List.assoc_opt callee gadgets with
         | Some h->(match List.nth_opt h.formals i with Some hf->List.mem hf (param_formals gadgets h) | None->false)
         | None->false)) !uses in
    let r=List.filter ok g.formals in
    (* The strict formals ([strict_params]): those spared above, and those handed to a strict
       formal of a callee (the same symbol reaches the callee's loop bound). A callee not decided
       yet (recursion) counts as strict: the side on which nothing is taken another way. *)
    let strict f = Hashtbl.mem spared f || List.exists (fun (w,callee,i) -> w=f &&
        (match List.assoc_opt callee gadgets with
         | Some h -> (match List.nth_opt h.formals i, Hashtbl.find_opt param_strict_cache h.name with
             | Some hf, Some hs -> List.mem hf hs
             | _ -> true)
         | None -> true)) !uses in
    Hashtbl.remove param_in_progress g.name;
    Hashtbl.replace param_strict_cache g.name (List.filter strict r);
    Hashtbl.replace param_formal_cache g.name r; r
let param_disabled = Sys.getenv_opt "FORMALRV_VM_NO_PARAM" = Some "1"
let time_limit = Option.map float_of_string (Sys.getenv_opt "FORMALRV_VM_TIME_LIMIT")
let time_check line where = match time_limit with
  | Some l when Sys.time () > l -> raise (limit_passed "TIME_LIMIT" line (Printf.sprintf "more than %.0f cpu seconds (%s)" l where))
  | _ -> ()
let obl_dumped : (string, unit) Hashtbl.t = Hashtbl.create 4
(* A callee sees the caller's loop symbols only through its arguments. Bounds of
   other enclosing loops (including single-trip regions, whose symbol is never
   bound to a value) cannot influence its walk, so they are dropped from both
   the walk and the summary key. Loop symbols are fresh per walk; keeping them
   would make every sibling call a cache miss. *)
(* Full index range of every loop symbol. A loop split into regions keeps one
   symbol; a callee summary proved for the whole range holds on every region,
   so calls first try (or reuse) the whole-range summary and fall back to the
   region's own bounds if that wider proof refuses. *)
let loop_ranges : (string, int * int) Hashtbl.t = Hashtbl.create 64
let relevant_bounds bounds args =
  List.filter (fun (v,_) -> List.exists (fun a -> List.mem_assoc v a.terms) args) bounds
(* Maintenance contracts (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md, P3).
   One code: `spec maintenance`, and `spec maintenance.<phase>` for each further check phase.
   Several codes: no `spec maintenance`; for each code C `spec maintenance@<C>` with `blocks`, C's
   data blocks (and `logical_ancilla: 1` on the code of the encoded ancillas), and
   `spec maintenance@<C>.<phase>`.
   A block is charged its base contract every round, and each phase one phase round of `round` ns,
   with its loads, once every `period` ns. Phases may coincide, so the capacity checks take, for
   one block, the sum over the base contract and its phases of the measure qubits and of the
   service loads: an upper bound. Every spec named like a maintenance contract is charged or
   refused, never ignored. *)
type mphase={ph_name:string;ph_period:int;ph_round:int;ph_bits:int}
type mcontract={mc_code:string;          (* "" for `spec maintenance` *)
  mc_blocks:int option;                  (* the declared data blocks of a `maintenance@` contract *)
  mc_bq:int;mc_mq:int;mc_load:int array; (* block qubits; measure qubits and loads, phases included *)
  mc_base_mq:int;mc_round:int option;    (* the base contract alone *)
  mc_bits:int;                           (* measure bits of one round: base measure qubits + each phase's syndrome_bits *)
  mc_ancilla:bool;mc_phases:mphase list;
  mc_one_basis:bool}                     (* rule 5: the base's rounds and its one phase's alternate on one set *)
let maintenance_name name =
  if name="maintenance" then Some ("",None)
  else if starts "maintenance." name then Some ("",Some (sub name 12 (String.length name)))
  else if starts "maintenance@" name then (
    let rest=sub name 12 (String.length name) in
    match String.index_opt rest '.' with
    | None -> Some (rest,None)
    | Some i -> Some (String.sub rest 0 i,Some (sub rest (i+1) (String.length rest))))
  else None
let maintenance_contracts line specs value =
  let refuse m=fail line "MAINTENANCE" m in
  let ident s=s<>"" && not (String.exists (fun c->match c with 'A'..'Z'|'a'..'z'|'0'..'9'|'_'->false | _->true) s) in
  let named=List.filter_map (fun (name,spec)->match maintenance_name name with
    | None -> None
    | Some (code,phase) ->
      if (starts "maintenance@" name && not (ident code)) || (match phase with Some p->not (ident p) | None->false) then
        refuse ("spec "^name^" is not a maintenance contract: expected maintenance, maintenance.<phase>, maintenance@<Code> or maintenance@<Code>.<phase>");
      Some (name,code,phase,spec)) (List.rev specs) in
  let multi=List.exists (fun (_,code,_,_)->code<>"") named in
  List.iter (fun (name,code,_,_)->if multi && code="" then
    refuse ("spec "^name^" cannot stand beside maintenance@<Code> contracts: a program has spec maintenance or one contract for each code")) named;
  List.iter (fun (name,code,phase,_)->if phase<>None && not (List.exists (fun (_,c,p,_)->c=code && p=None) named) then
    refuse ("spec "^name^" has no base contract spec maintenance"^(if code="" then "" else "@"^code)^": it cannot be charged")) named;
  let forbid name spec keys=List.iter (fun k->if List.mem_assoc k spec then
    fail line "SPEC_FIELD" (k^" does not belong to spec "^name)) keys in
  let need name spec k=if List.mem_assoc k spec then value spec k else
    fail line "MISSING_SPEC" ("spec "^name^" is missing field "^k) in
  let contracts=List.filter_map (fun (name,code,phase,spec)->if phase<>None then None else (
    forbid name spec (["period";"syndrome_bits"] @ (if code="" then ["blocks";"logical_ancilla"] else []));
    let f=value spec in
    let d=Array.make 6 0 in
    d.(0)<-f "gates";d.(2)<-f "decoders";d.(3)<-f "classical_data_bandwidth";d.(5)<-f "ancilla_bandwidth";
    (* F3 (a fix): a declared routing load is charged, per block, like the other loads; absent, the
       contract declares none. *)
    if List.mem_assoc "qubit_routing_bandwidth" spec then d.(4)<-f "qubit_routing_bandwidth";
    let bq,base_mq=f "block_qubits",f "measure_qubits" in
    let blocks=if code="" then None else Some (need name spec "blocks") in
    (match blocks with Some b when b<0 -> refuse ("spec "^name^": blocks is negative") | _ -> ());
    let ancilla=code<>"" && List.mem_assoc "logical_ancilla" spec && (match f "logical_ancilla" with
      | 0 -> false | 1 -> true
      | n -> refuse (Printf.sprintf "spec %s: logical_ancilla is %d; it is 1 on the one contract that patch allocations are charged to" name n)) in
    let mq=ref base_mq and bits=ref base_mq in
    (* Rule 5, one check basis (CainXu2026 F22; owner approval 2 November 2026): `check_bases: 1 total` on the base
       contract of a code with exactly one phase states that the base's rounds and the phase's alternate on one set
       of measure qubits, a full syndrome being one of each.  The block then holds the larger of the two measure
       pools, and at each instant one round's load: the larger of the two, not their sum.  The phase's period is the
       full syndrome, at least both rounds. *)
    let one_basis=List.mem_assoc "check_bases" spec && (match f "check_bases" with
      | 1 -> true | 2 -> false
      | n -> fail line "MAINTENANCE_BASES" (Printf.sprintf "spec %s: check_bases is %d; it is 1 (alternate rounds) or 2" name n)) in
    let base_load=Array.copy d in
    let phases=List.filter_map (fun (pname,c,p,pspec)->match p with
      | Some id when c=code ->
        forbid pname pspec (["block_qubits";"logical_ancilla";"check_bases"] @ (if code="" then ["blocks"] else []));
        let g=need pname pspec in
        (match blocks with
         | Some b -> let pb=g "blocks" in
           if pb<>b then refuse (Printf.sprintf "spec %s: blocks %d differs from spec %s blocks %d" pname pb name b)
         | None -> ());
        let period=g "period" and round=g "round" in
        if period<=0 || round<=0 then fail line "MAINTENANCE_PERIOD"
          (Printf.sprintf "spec %s: round %d ns and period %d ns must be positive" pname round period);
        if round>period then fail line "MAINTENANCE_PERIOD"
          (Printf.sprintf "spec %s: one phase round of %d ns does not fit in its period of %d ns" pname round period);
        if one_basis then begin
          (* rule 5: one round at a time, so the larger load and the larger pool; but decoders for both
             streams, since an X batch's decode runs on while the Z round and its decode follow *)
          List.iter (fun (i,k)->d.(i)<-max base_load.(i) (g k)) [0,"gates";3,"classical_data_bandwidth";5,"ancilla_bandwidth"];
          d.(2)<-add line base_load.(2) (g "decoders");
          if List.mem_assoc "qubit_routing_bandwidth" pspec then d.(4)<-max base_load.(4) (g "qubit_routing_bandwidth");
          mq:=max base_mq (g "measure_qubits");
          (match List.assoc_opt "round" spec with
           | Some _ when period < f "round" + round -> fail line "MAINTENANCE_PERIOD"
               (Printf.sprintf "spec %s: check_bases 1: its period %d ns is below the full syndrome, %d ns of spec %s and %d ns of its own" pname period (f "round") name round)
           | Some _ -> ()
           | None -> fail line "MAINTENANCE_BASES" (Printf.sprintf "spec %s: check_bases 1 needs its round" name))
        end else begin
        List.iter (fun (i,k)->d.(i)<-add line d.(i) (g k)) [0,"gates";2,"decoders";3,"classical_data_bandwidth";5,"ancilla_bandwidth"];
        (* F3: the phase's routing load, when declared, adds like its other loads *)
        if List.mem_assoc "qubit_routing_bandwidth" pspec then d.(4)<-add line d.(4) (g "qubit_routing_bandwidth");
        mq:=add line !mq (g "measure_qubits")
        end;
        let sb=g "syndrome_bits" in
        bits:=add line !bits sb;
        Some {ph_name=id;ph_period=period;ph_round=round;ph_bits=sb}
      | _ -> None) named in
    if one_basis && List.length phases<>1 then
      fail line "MAINTENANCE_BASES" (Printf.sprintf "spec %s: check_bases 1 alternates two rounds: the code has %d phases besides its base, not 1" name (List.length phases));
    (* a phased or per-code contract is counted in rounds of its own: its round is required *)
    let round=if code<>"" || phases<>[] then Some (need name spec "round")
      else if List.mem_assoc "round" spec then Some (f "round") else None in
    (match round with
     | Some r when r<=0 && (code<>"" || phases<>[]) -> refuse ("spec "^name^": round must be positive")
     | _ -> ());
    Some {mc_one_basis=one_basis;mc_code=code;mc_blocks=blocks;mc_bq=bq;mc_mq= !mq;mc_load=d;mc_base_mq=base_mq;mc_round=round;
      mc_bits= !bits;mc_ancilla=ancilla;mc_phases=phases})) named in
  if List.length (List.filter (fun c->c.mc_ancilla) contracts)>1 then
    refuse "more than one maintenance contract declares logical_ancilla: patch allocations are charged to one code";
  contracts
(* The contract that patch allocations are charged to. *)
let maintenance_patch contracts = match contracts with
  | [c] when c.mc_code="" -> Some c
  | cs -> List.find_opt (fun c->c.mc_ancilla) cs
(* The data register in blocks of each contract. One code: whole blocks of its block_qubits.
   Several codes: the declared blocks, whose qubits add up to the register exactly. *)
let maintenance_data initial contracts = match contracts with
  | [] -> []
  | [c] when c.mc_code="" ->
    if c.mc_bq<=0 || initial mod c.mc_bq<>0 then fail 0 "MAINTENANCE" "the data register is not whole maintained blocks";
    [c,initial/c.mc_bq]
  | cs ->
    let width=List.fold_left (fun w c->
      if c.mc_bq<=0 then fail 0 "MAINTENANCE" ("spec maintenance@"^c.mc_code^": block_qubits must be positive");
      add 0 w (mul 0 (Option.get c.mc_blocks) c.mc_bq)) 0 cs in
    if width<>initial then fail 0 "MAINTENANCE"
      (Printf.sprintf "the data register of %d qubits is not the declared blocks: the sum over maintenance@<Code> of blocks x block_qubits is %d (%s)"
        initial width (String.concat " + " (List.map (fun c->Printf.sprintf "%d x %d %s" (Option.get c.mc_blocks) c.mc_bq c.mc_code) cs)));
    List.map (fun c->c,Option.get c.mc_blocks) cs
(* One block's measure bits per ns: the base contract's over its round, and each phase's
   syndrome_bits over that phase's round (phases may coincide). *)
let maintenance_bit_rate c =
  List.fold_left (fun q p->Q.add q (Q.of_ints p.ph_bits p.ph_round))
    (match c.mc_round with Some r when r>0 -> Q.of_ints c.mc_base_mq r | _ -> Q.zero) c.mc_phases
(* Rule 3, the idle cadence (`idle_period` on spec maintenance). Block j is data[j*bq, (j+1)*bq). It
   is busy over [at_time - aslack, max at_time until] of every action of the program frame that names
   one of its qubits: a statement's operands, and a child's windows and unwindowed borrows, which hold
   every use under it (a loop's over all its trips, a guard's and a case's over every arm), at most
   that much earlier than laid and never later. A site with a symbolic address makes every block busy.
   An idle stretch is a gap between busy intervals, or between one and the run's ends (0 and
   [horizon]). Of a stretch of s ns, n = floor(s / round) - 2 active rounds are removed, the rounds
   into and out of active service kept; the block is stored over those n rounds' time, n round, and
   counted ceil(n round / period) idle rounds; the rest of the stretch stays active. A stretch with
   n <= 0 stays active throughout. n only grows as a stretch grows or two join, and so does
   n - ceil(n round / period) when period >= round: a finer view never counts fewer active rounds,
   nor fewer rounds in all, and the idle rounds cover the stored time. Returns, summed over blocks:
   removed active rounds, idle rounds, stored ns (a diagnostic), counted stretches, blocks never
   named; None when the sweep would exceed its work cap (then nothing is idle). *)
let idle_cadence ~blocks ~bq ~horizon ~round ~period (actions:frame_action list) =
  let bq=Z.of_int bq and r=Z.of_int round and p=Z.of_int period in
  let uses=List.concat_map (fun (a:frame_action) ->
      let t0=Z.max Z.zero (Z.sub a.at_time a.aslack) and t1=Z.max a.at_time a.until in
      List.filter_map (fun (s:site) ->
          if s.reg<>"data" || Z.sign s.count<=0 then None
          else if s.base.terms<>[] then Some (0,blocks,t0,t1)
          else (
            let clip z=Z.to_int (Z.max Z.zero (Z.min z (Z.of_int blocks))) in
            Some (clip (Z.fdiv s.base.c bq),clip (Z.succ (Z.fdiv (Z.pred (Z.add s.base.c s.count)) bq)),t0,t1)))
        (a.borrow @ a.allocate @ a.release @ a.private_frame @ a.give @ a.take)) actions in
  let uses=Array.of_list (List.filter (fun (lo,hi,_,_)->lo<hi) uses) in
  let points=Array.of_list (List.sort_uniq compare
      (0 :: blocks :: Array.fold_left (fun l (lo,hi,_,_)->lo::hi::l) [] uses)) in
  let by_lo=Array.copy uses in Array.sort (fun (a,_,_,_) (b,_,_,_)->compare a b) by_lo;
  let trace=Sys.getenv_opt "FORMALRV_VM_IDLE_TRACE"=Some "1" in
  let work=ref 0 and next=ref 0 and active=ref [] in
  let removed=ref Z.zero and idle_ns=ref Z.zero and rounds=ref Z.zero and stretches=ref Z.zero and untouched=ref 0 in
  try
    for i=0 to Array.length points-2 do
      let lo=points.(i) and hi=points.(i+1) in
      (* the uses over this segment: those starting at or before it and ending after it *)
      while !next<Array.length by_lo && (let (l,_,_,_)=by_lo.(!next) in l<=lo) do active:=by_lo.(!next):: !active; incr next done;
      active:=List.filter (fun (_,h,_,_)->h>lo) !active;
      work:= !work+List.length !active;
      if !work>50_000_000 then raise Exit;
      let m=Z.of_int (hi-lo) in
      if !active=[] then untouched:= !untouched+(hi-lo);
      let busy=List.sort compare (List.map (fun (_,_,t0,t1)->t0,t1) !active) in
      let stretch a b=
        let gone=Z.sub (Z.fdiv (Z.sub b a) r) (Z.of_int 2) in
        if Z.sign gone>0 then (
          let stored=Z.mul gone r in
          if trace then Printf.eprintf "IDLE %d %d %s %s\n%!" lo hi (Z.to_string (Z.add a r)) (Z.to_string (Z.add (Z.add a r) stored));
          removed:=Z.add !removed (Z.mul m gone);
          idle_ns:=Z.add !idle_ns (Z.mul m stored);
          rounds:=Z.add !rounds (Z.mul m (Z.cdiv stored p));
          stretches:=Z.add !stretches m) in
      let cursor=List.fold_left (fun cursor (t0,t1)->
          if Z.gt t0 cursor then stretch cursor (Z.min t0 horizon);
          Z.max cursor t1) Z.zero busy in
      if Z.gt horizon cursor then stretch cursor horizon
    done;
    Some (!removed,!rounds,!idle_ns,!stretches,!untouched)
  with Exit -> None
(* Rule 1: a listing uses the frame table when one of its statements names it *)
let uses_frame_table (source:source)=
  let names_table=Str.regexp "pauli_frame_update[ \t]+table\\b" in
  let rec uses (n:node)=(try ignore (Str.search_forward names_table n.text 0); true with Not_found->false)
    || List.exists uses n.children in
  List.exists uses source.body || List.exists (fun (_,(g:gadget))->List.exists uses g.body) source.gadgets
let interpret source =
 program_reach:=0; round_body_reach:=0; program_walked:=false; root_frame_actions:=None; idle_trips_on:=false; idle_replace:=[]; round_credit:=None;
 frame_table_on:=uses_frame_table source;
 let frame_cell={reg=frame_table_reg;base={c=Z.zero;terms=[]};count=Z.one;top=None} in
 (* A guard's selector is the guard's; an input table named like a register would be read as a value. *)
 if !frame_table_on then List.iter (fun r->if Hashtbl.mem input_tables r || Hashtbl.mem bounded_tables r then
     fail 0 "FRAME_TABLE" ("in a listing that uses the table, an input table cannot be named like register "^r))
   ["c";"syndrome";"s";"data";"ancilla";"d";"a"];
 let machine k=List.assoc k source.machine in
 let actions=ref [] and structured=ref false in
 let widths=List.map(fun(k,e)->k,constant_z 0 (k^" register bound") (eval 0 source.env [] e))source.widths in
 (* The registers operands are bounded by: the program's, except while a maintenance contract's
    round body is measured in a frame of its own (then the extents of that gadget's header). *)
 let widths_now=ref widths in
 let spec_value line env bounds spec key = match List.assoc_opt key spec with
   | Some e->
     (* kept in every run: the end-of-run check of --require-specs reads it, also as a finding *)
     (match List.find_opt (fun (_,s)->s==spec) source.specs with
       | Some (name,_) -> Hashtbl.replace spec_reads (name,key) () | None -> ());
     constant line key (with_contract_scope (fun () -> without_wires_differ (fun () -> eval line env bounds e)))
   | None->fail line "MISSING_SPEC" ("missing field "^key) in
 (* A contract's times, in ns (`runtime` and the two ends of a service window, which lie within
    it): naturals of any size. A span is computed as one (an hours-long schedule times a loop of a
    million trips passes 2^62 ns, 146 years), and a declared limit must be able to state what is
    computed. Every other contract field is a machine quantity (qubits, services) and stays a
    native integer. *)
 let spec_time line env bounds spec key = match List.assoc_opt key spec with
   | Some e->
     (match List.find_opt (fun (_,s)->s==spec) source.specs with
       | Some (name,_) -> Hashtbl.replace spec_reads (name,key) () | None -> ());
     constant_z line key (with_contract_scope (fun () -> without_wires_differ (fun () -> eval line env bounds e)))
   | None->fail line "MISSING_SPEC" ("missing field "^key) in
 let spec_runtime line env bounds spec = spec_time line env bounds spec "runtime" in
 (* A factory contract is the machine's: every field is read in the program's global scope, wherever
    the request stands, so a loop binder or a formal named like a variable of the contract changes nothing. *)
 let factory_values=Hashtbl.create 32 in
 let factory_value line spec key=
   let id=(match List.find_opt (fun (_,s)->s==spec) source.specs with Some (n,_)->n | None->""),key in
   match Hashtbl.find_opt factory_values id with
   | Some v -> v
   | None ->
     (* the frame's bindings shadow [env]: evaluated in a frame of its own *)
     let v=with_fresh_frame (fun () -> spec_value line source.env [] spec key) in
     Hashtbl.replace factory_values id v; v in
 let factory=List.assoc_opt "factory" source.specs in
 let factory_ccz=List.assoc_opt "factory_ccz" source.specs in
 let factory_autoccz=List.assoc_opt "factory_autoccz" source.specs in
 let factory_y=List.assoc_opt "factory_y" source.specs in
 (* Rule 2: the contracts that declare their supply *)
 let supply_contracts=List.filter (fun (name,spec)->
     List.mem name factory_contract_names
     && (List.mem_assoc "output_period" spec || List.mem_assoc "delivery" spec)) source.specs in
 reactive_off:=supply_contracts<>[];
 List.iter (fun (name,spec)->
     if not (List.mem_assoc "output_period" spec && List.mem_assoc "delivery" spec) then
       fail 0 "FACTORY_SUPPLY" ("spec "^name^": output_period and delivery are declared together");
     (* every load the factory carries is declared, as for a request of the old rule *)
     List.iter (fun k->if not (List.mem_assoc k spec) then fail 0 "MISSING_SPEC" ("spec "^name^": a supply contract declares "^k))
       ["latency";"output_qubits";"workspace_qubits";"gates";"decoders";"classical_data_bandwidth";"qubit_routing_bandwidth"];
     List.iter (fun k->if factory_value 0 spec k<=0 then
         fail 0 "FACTORY_SUPPLY" ("spec "^name^": "^k^" must be positive"))
       ["output_period";"delivery";"latency";"output_qubits";"workspace_qubits"];
     (* a factory makes one state in a latency at best; a pipelined or batch factory declares more slots *)
     if factory_value 0 spec "output_period"<factory_value 0 spec "latency" then
       fail 0 "FACTORY_SUPPLY" ("spec "^name^": output_period is below latency: a factory makes one state per latency at best; declare more factories")) supply_contracts;
 let maintenance=List.assoc_opt "maintenance" source.specs in
 let decoder_bandwidth=List.assoc_opt "decoder_bandwidth" source.machine in
 let decoder_window_rounds=List.assoc_opt "decoder_window_rounds" source.machine in
 let maintenance_round=match maintenance with
   | Some spec when List.mem_assoc "round" spec -> Some (spec_value 0 source.env [] spec "round")
   | _ -> None in
 let decode_rounds=ref 0 in
 (* One maintained block: its measure qubits and its service load. *)
 let mcache=ref None in
 let mcontracts line = match !mcache with
   | Some m -> m
   | None -> let m=maintenance_contracts line source.specs (fun spec key->spec_value line source.env [] spec key) in
     mcache:=Some m; m in
 let block_load line = match mcontracts line with
   | [] -> fail line "MAINTENANCE" "a patch allocation needs spec maintenance"
   | cs -> (match maintenance_patch cs with
     | None -> fail line "MAINTENANCE" "a patch allocation needs the maintenance@<Code> contract with logical_ancilla: 1 total"
     | Some c -> c.mc_bq,c.mc_mq,c.mc_load) in
 (* F3 (a fix, 2026-10-04): a maintenance contract or factory contract may declare only the fields
    the VM reads for it; any other declared field (for example qubits, factories or latency on
    spec maintenance, or ancilla_bandwidth on spec factory) would be ignored silently, so it is
    refused. Fields the VM reads for some contracts and forbids on others (period on a base
    contract, blocks on spec maintenance, ...) keep their own refusals in maintenance_contracts. *)
 (let used_maintenance=["block_qubits";"measure_qubits";"gates";"decoders";"classical_data_bandwidth";
     "ancilla_bandwidth";"qubit_routing_bandwidth";"round";"buffer_bits";"decoder_window_rounds";"period";
     "syndrome_bits";"blocks";"logical_ancilla";"decode_batch_rounds";"idle_period";"round_credit";"check_bases"]
  and used_factory=["output_qubits";"workspace_qubits";"latency";"gates";"decoders";"classical_data_bandwidth";
     "qubit_routing_bandwidth";"error_rate";"output_period";"delivery"] in
  List.iter (fun (name,spec)->
    let used=if maintenance_name name<>None then Some used_maintenance
      else if List.mem name ["factory";"factory_ccz";"factory_autoccz";"factory_y"] then Some used_factory else None in
    match used with
    | None -> ()
    | Some u -> List.iter (fun (k,_)->if not (List.mem k u) then fail 0 "SPEC_FIELD"
        (Printf.sprintf "spec %s declares %s, which the VM does not read for this contract: a declared load is charged or refused, never ignored" name k)) spec)
    (List.rev source.specs));
 (* phase or per-code contracts are present *)
 let mextended=List.exists (fun (name,_)->starts "maintenance." name || starts "maintenance@" name) source.specs in
 (* Rule 3: the idle cadence, declared on spec maintenance alone ([units_of_spec]; a model input,
    restated in spec inputs.maintenance under --require-specs): one code without phases, at least one
    round, and the round body that names one block. *)
 let idle_period=match maintenance with
   | Some spec when List.mem_assoc "idle_period" spec ->
     let refuse m=fail 0 "IDLE_MAINTENANCE" ("spec maintenance: "^m) in
     let p=spec_value 0 source.env [] spec "idle_period" in
     if p<=0 then refuse "idle_period must be positive";
     (match maintenance_round with
      | Some r when r>0 -> if p<r then refuse (Printf.sprintf
          "idle_period %d ns is below the round of %d ns: an idle block is kept at most at the active cadence" p r)
      | _ -> refuse "idle_period needs the round it slows: declare round");
     if mextended then refuse
       "idle_period is for one code without phases: a phase's rounds are not slowed, and the blocks of several codes have no declared places";
     if not (List.mem_assoc "maintenance" source.round_bodies) then
       refuse "idle_period needs the round body that names one block (round_body)";
     Some p
   | _ -> None in
 idle_trips_on:=idle_period<>None;
 (* Classical memory is computed when the machine or a spec declares a memory field, or the command
    line asks. buffer_bits and decoder_window_rounds belong to spec maintenance only. *)
 List.iter (fun (name,spec)->List.iter (fun k->if name<>"maintenance" && List.mem_assoc k spec then
   fail 0 "SPEC_FIELD" (k^" belongs to spec maintenance, not spec "^name)) ["buffer_bits";"decoder_window_rounds"]) source.specs;
 let spec_has k=List.exists (fun (_,spec)->List.mem_assoc k spec) source.specs in
 if List.mem_assoc "classical_memory" source.machine || List.mem_assoc "decoder_window_rounds" source.machine
   || spec_has "classical_memory" || spec_has "buffer_bits" || spec_has "decoder_window_rounds" then cm_on:=true;
 (* The window is declared, never inferred: the VM has no code-distance field. *)
 let cm_window_source=if not !cm_on then "" else (
   (match maintenance with Some spec -> cm_block_bits:=spec_value 0 source.env [] spec "measure_qubits" | None -> ());
   if mextended then (
     cm_block_bits:=(match maintenance_patch (mcontracts 0) with Some c -> c.mc_bits | None -> 0);
     if maintenance=None && not (List.mem_assoc "decoder_window_rounds" source.machine) then fail 0 "DECODER_WINDOW"
       "maintenance@<Code> contracts exist and the machine does not declare decoder_window_rounds: declare the machine field decoder_window_rounds (rounds of syndrome a decoder buffers per maintained block); the VM does not infer it");
   (match List.assoc_opt "decoder_window_rounds" source.machine with
    | Some n when n<=0 -> fail 0 "DECODER_WINDOW" "decoder_window_rounds must be positive"
    | _ -> ());
   match List.assoc_opt "decoder_window_rounds" source.machine, maintenance with
   | Some n,Some spec ->
     cm_window:=n;
     let declared k=if List.mem_assoc k spec then Some (spec_value 0 source.env [] spec k) else None in
     (match declared "decoder_window_rounds" with
      | Some w when w<>n -> fail 0 "DECODER_WINDOW"
          (Printf.sprintf "spec maintenance decoder_window_rounds %d differs from the machine field decoder_window_rounds %d" w n)
      | _ -> ());
     (match declared "buffer_bits" with
      | Some b when not (Z.equal (Z.of_int b) (Z.mul (Z.of_int n) (Z.of_int !cm_block_bits))) -> fail 0 "DECODER_WINDOW"
          (Printf.sprintf "spec maintenance buffer_bits %d differs from decoder_window_rounds x measure_qubits = %d x %d" b n !cm_block_bits)
      | _ -> ());
     "machine"
   | Some n,None -> cm_window:=n; "machine"
   | None,None -> "no spec maintenance"
   | None,Some _ -> fail 0 "DECODER_WINDOW"
       "spec maintenance exists and the machine does not declare decoder_window_rounds: declare the machine field decoder_window_rounds (rounds of syndrome a decoder buffers per maintained block); the VM does not infer it") in
 if !cm_on && trim !cm_outputs<>"" then (
   cm_output_sites:=parse_sites 0 source.env [] ~records:true !cm_outputs;
   List.iter (fun (o:site)->match List.assoc_opt o.reg widths with
     | Some w when o.base.terms<>[] || Z.gt (Z.add o.base.c o.count) w ->
       fail 0 "OUTPUT_RECORDS" (o.reg^" output exceeds program register bound")
     | _ -> ()) !cm_output_sites);
 let is_factory name=List.mem name ["factory";"factory_ccz";"factory_autoccz";"factory_y"] in
 (* A service window belongs to a gadget contract that declares the six services it bounds. *)
 List.iter (fun (name,spec)->if List.mem_assoc window_lo spec then (
     if not (List.mem_assoc name source.gadgets) then
       fail 0 "SPEC_FIELD" ("service_window belongs to a gadget contract, not spec "^name);
     if not (Array.for_all (fun k->List.mem_assoc k spec) service_fields) then
       fail 0 "SPEC_FIELD" ("spec "^name^": service_window needs the six service fields it bounds")))
   (List.rev source.specs);
 single_code:=List.length (List.filter (fun (name,_)->match maintenance_name name with
     | Some (code,None) -> code<>"" | _ -> false) source.specs)=1;
 maintenance_declared:=source.mmode;
 (* The declared mode against the listing. Every maintenance charge comes from a maintenance
    contract (the data register's blocks at the root; a patch allocation, refused without one), so
    a listing declared `explicit` or `none` is charged no maintenance exactly when it carries no
    such contract: that is required. `background` requires the contract. *)
 (let contracts=List.filter (fun (name,_)->maintenance_name name<>None) source.specs in
  match source.mmode,contracts with
  | Some ("explicit"|"none" as m),(name,_)::_ -> fail 0 "MAINTENANCE_MODE"
      (Printf.sprintf "the listing declares `maintenance %s` and carries spec %s: with that mode no maintenance contract may charge" m name)
  | Some "background",[] -> fail 0 "MAINTENANCE_MODE" "the listing declares `maintenance background` and carries no maintenance contract"
  | _ -> ());
 (* `explicit` is a checked claim under --require-specs: it names the round call (measured below). *)
 if source.mmode=Some "explicit" && source.mround=None then rs_check (fun () -> fail 0 "MAINTENANCE_MODE"
   "`maintenance explicit` names its round call under --require-specs: `maintenance explicit <gadget>(<literal arguments>)`");
 (* --require-specs: nothing a reader ignores may sit in the listing. A resource_interface clause is
    not read by this VM; its keys must at least be the ones the interface reader knows. *)
 rs_check (fun () -> List.iter (fun (name,(text,l))->
     let inner=match find text "{",String.rindex_opt text '}' with
       | Some a,Some b when b>a -> sub text (a+1) b
       | _ -> fail l "UNCHECKED_FIELD" ("spec "^name^": resource_interface is not one closed clause") in
     List.iter (fun entry->if trim entry<>"" then (
         let key=trim (match String.index_opt entry ':' with Some c -> String.sub entry 0 c | None -> entry) in
         if not (List.mem key ["borrows";"private";"returns";"private_qubits";"reads";"controls";"writes";"pending";"decodes";"routing"]) then
           fail l "UNCHECKED_FIELD" (Printf.sprintf "spec %s: resource_interface key %s is read by no reader" name key)))
       (String.split_on_char ';' inner)) (List.rev source.interfaces));
 (* `spec inputs.<contract>`: authored values of the fields of a maintenance contract that no round
    body verifies. Each must be such a field and equal the contract's. *)
 List.iter (fun (name,spec)->match input_name name with
   | None -> ()
   | Some target ->
     (match (if maintenance_name target<>None then List.assoc_opt target source.specs else None) with
      | None -> fail 0 "MAINTENANCE_INPUT" ("spec "^name^" names no maintenance contract of this listing")
      | Some m -> List.iter (fun (k,e)->
          if not (maintenance_input m k) then fail 0 "MAINTENANCE_INPUT"
            (Printf.sprintf "spec %s: %s is verified by the VM; it is not an input" name k);
          if List.assoc_opt k m<>Some e then fail 0 "MAINTENANCE_INPUT"
            (Printf.sprintf "spec %s: %s differs from spec %s" name k target)) spec)) (List.rev source.specs);
 (* `decode_batch_rounds: r` on a maintenance contract. The syndrome of an idle block is decoded in
    batches of r rounds: one batch is one decode job of r x b bits, b the measure bits of one round
    (a base contract: measure_qubits; a phase: syndrome_bits). Batches arrive every r x T, T the time
    between two rounds (base: round; phase: period), so the k = `decoders` decoders of the block keep
    up exactly when job(r) <= k x r x T. job is the duration this VM gives a `decode_syndrome` of
    that many bits (the statement rule below, at "let duration=match decoder_bandwidth"): the
    decoder latency alone when the machine declares no decoder_bandwidth or the bits pass in the
    latency (ceil(1000 x bits / decoder_bandwidth) <= decoder_latency_ns); otherwise the record
    needs an input phase of at least ceil(1000 x bits / decoder_bandwidth) ns and the job is that
    plus the latency. A batch may not exceed the rounds a decoder buffers: the machine must declare
    decoder_window_rounds, and r <= it. *)
 List.iter (fun (name,spec)->match maintenance_name name with
   | Some (_,phase) when List.mem_assoc "decode_batch_rounds" spec ->
     let refuse m=fail 0 "MAINTENANCE_DECODE" ("spec "^name^": "^m) in
     let get k=if List.mem_assoc k spec then spec_value 0 source.env [] spec k else refuse ("decode_batch_rounds needs field "^k) in
     let r=get "decode_batch_rounds" and k=get "decoders" in
     let per_round=get (if phase=None then "measure_qubits" else "syndrome_bits")
     and between=get (if phase=None then "round" else "period") in
     if r<1 then refuse "decode_batch_rounds must be at least 1";
     (* A batch of r rounds holds syndrome up to r rounds old before its decode starts: how many
        rounds a decoder may wait for is a limit of the machine, which the contract cannot choose. *)
     if not (List.mem_assoc "decoder_window_rounds" source.machine) then
       refuse "decode_batch_rounds needs the machine field decoder_window_rounds (the rounds of syndrome a decoder may buffer): without it nothing bounds the batch";
     List.iter (fun (where,w)->match w with
       | Some w when r>w -> refuse (Printf.sprintf "decode_batch_rounds %d exceeds decoder_window_rounds %d of %s" r w where)
       | _ -> ())
       ["the machine",List.assoc_opt "decoder_window_rounds" source.machine;
        "the contract",(if List.mem_assoc "decoder_window_rounds" spec then Some (get "decoder_window_rounds") else None)];
     let z=Z.of_int in
     let bits=Z.mul (z r) (z per_round) in
     let latency=z (machine "decoder_latency_ns") in
     let job=if Z.sign bits=0 then Z.zero else (match decoder_bandwidth with
       | None -> latency
       | Some bw ->
         if bw<=0 then fail 0 "DECODER_THROUGHPUT" "decoder_bandwidth must be positive";
         let need=Z.cdiv (Z.mul bits (z 1000)) (z bw) in
         if Z.leq need latency then latency else Z.add need latency) in
     let capacity=Z.mul (Z.mul (z k) (z r)) (z between) in
     if Z.gt job capacity then refuse (Printf.sprintf
       "one decode batch of %d rounds (%s bits) takes %s ns, more than the %s ns that %d decoders have for it (decoders x decode_batch_rounds x %s = %d x %d x %d ns)"
       r (Z.to_string bits) (Z.to_string job) (Z.to_string capacity) k (if phase=None then "round" else "period") k r between);
     maintenance_decode:=["spec",name;"decode_batch_rounds",string_of_int r;"decoders",string_of_int k;"batch_bits",Z.to_string bits;
       "job_ns",Z.to_string job;"capacity_ns",Z.to_string capacity;"margin_ns",Z.to_string (Z.sub capacity job);
       (* the decode delay the contract implies: the age of the oldest round of a batch when its
          job starts (r x T) and when it ends (r x T + job) *)
       "oldest_round_age_at_job_start_ns",Z.to_string (Z.mul (z r) (z between));
       "oldest_round_age_at_job_end_ns",Z.to_string (Z.add (Z.mul (z r) (z between)) job);
       "decoder_window_rounds",string_of_int (List.assoc "decoder_window_rounds" source.machine)]:: !maintenance_decode
   | _ -> ()) (List.rev source.specs);
 (* Rule 5: with one set of measure qubits a full syndrome (the phase's period P) holds one base round and
    one phase round, so batches of both streams arrive every r x P and the block's decoders, both
    contracts' together, keep up when job_base(r) + job_phase(r) <= (k_base + k_phase) x r x P; both
    contracts batch r rounds. *)
 List.iter (fun (name,spec)->match maintenance_name name with
   | Some (code,None) when List.mem_assoc "check_bases" spec && spec_value 0 source.env [] spec "check_bases"=1 ->
     let refuse m=fail 0 "MAINTENANCE_DECODE" ("spec "^name^": check_bases 1: "^m) in
     (match List.filter (fun (n,_)->match maintenance_name n with Some (c,Some _) -> c=code | _ -> false) source.specs with
      | [(pname,pspec)] when List.mem_assoc "decode_batch_rounds" spec && List.mem_assoc "decode_batch_rounds" pspec ->
        let get sp k=if List.mem_assoc k sp then spec_value 0 source.env [] sp k else refuse ("both contracts need "^k) in
        let r=get spec "decode_batch_rounds" and rp=get pspec "decode_batch_rounds" in
        if r<>rp then refuse (Printf.sprintf "spec %s batches %d rounds and spec %s %d: one stream is decoded in batches of one size" name r pname rp);
        let z=Z.of_int in
        let job bits=if Z.sign bits=0 then Z.zero else
          let latency=z (machine "decoder_latency_ns") in
          (match decoder_bandwidth with
           | None -> latency
           | Some bw -> let need=Z.cdiv (Z.mul bits (z 1000)) (z (max 1 bw)) in if Z.leq need latency then latency else Z.add need latency) in
        let jb=job (Z.mul (z r) (z (get spec "measure_qubits"))) and jp=job (Z.mul (z r) (z (get pspec "syndrome_bits"))) in
        let k=get spec "decoders" + get pspec "decoders" and period=get pspec "period" in
        let capacity=Z.mul (Z.mul (z k) (z r)) (z period) in
        if Z.gt (Z.add jb jp) capacity then refuse (Printf.sprintf
          "a batch of both streams (%s + %s ns) is more than the %s ns that %d decoders have for it (decoders x decode_batch_rounds x period = %d x %d x %d ns)"
          (Z.to_string jb) (Z.to_string jp) (Z.to_string capacity) k k r period)
      | _ -> ())
   | _ -> ()) (List.rev source.specs);
 let gadget_read=["qubits";"runtime";"returned_ancilla_qubits";window_lo;window_hi] @ Array.to_list service_fields
 and program_read=["qubits";"runtime";"classical_memory"] in
 rs_check (fun () ->
   (* 1. the modes whose verdict is not the default check of the printed contracts *)
   if Sys.getenv_opt "FORMALRV_VM_ACTUAL_SERVICES"=Some "1" then
     fail 0 "MODE" "--require-specs: FORMALRV_VM_ACTUAL_SERVICES=1 charges callers measured services, not the printed contracts";
   if !only_statement<>0 then
     fail 0 "MODE" "--require-specs: --statement walks one statement of the program, not the program";
   if !only_inner<>0 then
     fail 0 "MODE" "--require-specs: --inner walks one statement of a gadget's body, not the gadget";
   if !only_trips<>"" then
     fail 0 "MODE" "--require-specs: --trips walks part of a loop, not the loop";
   if !only_root<>"" then
     fail 0 "MODE" "--require-specs: --root walks one call of a gadget, not the program";
   if !memory_tails then
     fail 0 "MODE" "--require-specs: --memory-tails charges a call the storage its body still holds, not its memory in full until it returns";
   if loc_count_only then fail 0 "MODE" "--require-specs: FORMALRV_VM_LOC_COUNT_ONLY=1 skips every budget check";
   if not !validate_resources then fail 0 "MODE" "--require-specs: --bounds-only does not admit allocations and drops borrowed sites from a footprint";
   let literal=function Bin('*',(N _ | Large _),N _) -> true | _ -> false in
   List.iter (fun (name,spec)->
     let gadget=List.mem_assoc name source.gadgets in
     if gadget || name="program" then (
       (* 2. constants only: a folder fixes the machine and the execution inputs *)
       List.iter (fun (k,e)->if not (literal e) then fail 0 "SPEC_NOT_CONSTANT"
         (Printf.sprintf "spec %s: %s is not a literal" name (if k=window_lo || k=window_hi then "service_window" else k))) spec;
       (* 3. a field no check reads (the read marks are tested again when the run ends) *)
       List.iter (fun (k,_)->if not (List.mem k (if gadget then gadget_read else program_read)) then fail 0 "UNCHECKED_FIELD"
         (Printf.sprintf "spec %s declares %s, which no check reads" name k)) spec)
     else if premise_name name<>None then ()
     else if maintenance_name name=None && not (is_factory name) && input_name name=None then
       (* 5. a contract of nothing *)
       fail 0 "UNCHECKED_SPEC" ("spec "^name^" names no gadget, program, maintenance or factory contract: nothing checks it")
     else if maintenance_name name<>None then (
       (* every maintenance contract, base or phase, whatever its loads, is measured against a body *)
       if not (List.mem_assoc name source.round_bodies) then
         fail 0 "UNCHECKED_SPEC" ("spec "^name^" has no round_body: no body is measured against it");
       (* its decoders are derived and recomputed, not typed: a contract whose rounds produce measure
          bits (base: measure_qubits; phase: syndrome_bits) carries decode_batch_rounds *)
       (let bits_field=if snd (Option.get (maintenance_name name))=None then "measure_qubits" else "syndrome_bits" in
        if List.mem_assoc bits_field spec && spec_value 0 source.env [] spec bits_field<>0
           && not (List.mem_assoc "decode_batch_rounds" spec) then fail 0 "UNCHECKED_FIELD"
          (Printf.sprintf "spec %s: %s is not 0 and the contract has no decode_batch_rounds: under --require-specs its decoders are recomputed from the batch, not taken as an input" name bits_field));
       (* its other fields are model inputs: restated in spec inputs.<contract>, pinned by the machine file *)
       let given=Option.value ~default:[] (List.assoc_opt ("inputs."^name) source.specs) in
       List.iter (fun (k,_)->if maintenance_input spec k then (
           if not (List.mem_assoc k given) then fail 0 "UNCHECKED_FIELD"
             (Printf.sprintf "spec %s: %s is a model input that no round body verifies; it must be restated in spec inputs.%s (of the machine file)" name k name);
           if not !machine_given then fail 0 "UNCHECKED_FIELD"
             (Printf.sprintf "spec %s: %s is a model input; --require-specs needs the --machine file that pins spec inputs.%s" name k name))) spec))
     (List.rev source.specs));
 (* A contract refusal: raised, or listed under --collect-contract-violations (never inside a
    speculative walk, whose refusal the caller answers with another walk). *)
 let contract_refusal line code name key measured limit message =
   if !collect_violations && !speculation=0 then (
     let k=(name,key) in
     let larger=match List.assoc_opt k !violations with Some (_,m,_,_) -> Z.gt measured m | None -> true in
     if larger then violations:=(k,(code,measured,limit,message))::List.remove_assoc k !violations)
   else fail line code message in
 (* The contract of gadget [name] applied to the measured summary [s] of one called instance with
    declared span [duration]: every printed bound is compared with the measurement, and the caller
    is charged the printed services over the printed window. [s] may be a translated template
    (the measurement of another placement of the same body). *)
 let contract_step name line local bounds duration (s:summary) =
   last_contract_input:=Some (name,s,duration);
   let record ?(measured=true) ?(kind="") footprint window =
     let m=match Hashtbl.find_opt contract_measures name with
       | Some m -> m
       | None -> let m={cinstances=0;csymbolic=0;cbound=Z.zero;cmeasured=0;cchecks=[];cfoot=Z.zero;cspan=Z.zero;cpeaks=Array.make (Array.length s.services) 0;cwindow=None} in
         Hashtbl.replace contract_measures name m; m in
     m.cinstances<-m.cinstances+1;
     if kind<>"" then m.cchecks<-(kind,1+Option.value ~default:0 (List.assoc_opt kind m.cchecks))::List.remove_assoc kind m.cchecks;
     if !speculation>0 then m.csymbolic<-m.csymbolic+1;
     if (!speculation>0 && not !exact_footprints) || not measured then m.cbound<-Z.max m.cbound footprint
     else (m.cfoot<-Z.max m.cfoot footprint; m.cmeasured<-m.cmeasured+1);
     m.cspan<-Z.max m.cspan duration;
     Array.iteri (fun i n->m.cpeaks.(i)<-max m.cpeaks.(i) n) s.services;
     m.cwindow<-busy_hull [m.cwindow;window] in
   match List.assoc_opt name source.specs with
   | None->
     rs_check (fun () -> fail line "MISSING_SPEC" ("called gadget "^name^" has no spec"));
     s
   | Some spec->
     rs_check (fun () -> List.iter (fun k->if not (List.mem_assoc k spec) then fail line "MISSING_SPEC"
         (Printf.sprintf "spec %s lacks %s: a called gadget declares qubits, runtime and the six services" name k))
       ("qubits"::"runtime"::Array.to_list service_fields));
     (* Inside a parametric or whole-range walk the borrowed sites are symbolic. Two sites that
        the region cannot prove disjoint (they coincide at some arguments, for example the block
        at [base] and the block at [base + w] when w = 0) are counted apart there: a bound over the
        region that is above the footprint at the called instance. Whether such a walk was used
        depends on the contract (a contract below the bound makes it fail and the exact walk
        measure the instance). The report therefore keeps the two apart (`qubits`, measured at
        called instances; `qubits_region_bound`). Under --exact-footprints such a walk is refused
        here, for a reason that does not depend on the contract, and the walk that answers it
        measures the called instances: every footprint is then a measurement, at the cost of the
        parametric walks lost. *)
     if !exact_footprints && !speculation>0 && !validate_resources then (
       let rec pairs=function
         | [] -> ()
         | (x:site)::rest ->
           List.iter (fun (y:site)->
             if x.reg=y.reg && x.base.terms<>y.base.terms
                && not (try disjoint_sites line bounds x y with Error _ | Split_loop _ | Not_found -> false) then
               fail line "FOOTPRINT_REGION" (name^": two borrowed sites may coincide over the region of this walk; the footprint is measured at the called instances")) rest;
           pairs rest in
       pairs (merge_sites line s.ports.borrowed));
     let footprint=if !validate_resources then Z.add (Z.of_int s.peak) (site_count line s.ports.borrowed) else Z.of_int s.peak in
     (* [footprint] is a bound over the region this summary covers: the private peak (its largest
        value over the region) plus the SUM of the borrowed sites' sizes. Where the sites are
        symbolic (a loop index, an abstracted argument), sites that coincide at an instance are
        counted apart, so the sum can exceed every instance's footprint. The contract's `qubits`
        speaks of one called instance. Under --exact-footprints, outside the walks a caller may
        answer with another walk, the check and the report use the largest footprint of an
        instance: each point of the symbols the borrowed sites depend on is enumerated (a
        superset of the instances called: the symbols' ranges), the sites are placed there, and
        the qubits of their union are counted; the result is the region's peak plus the largest
        such count. It is at least the footprint of every instance and at most the region bound.
        [measured]: [footprint] is such a per-instance figure (also when no site is symbolic).
        Not available (a symbol without a finite range, more than [footprint_points] points, a
        site the table cannot place): the region bound stays, and the report says so. *)
     let symbolic_sites=List.exists (fun (x:site)->x.base.terms<>[]) s.ports.borrowed in
     let exception Region_sum of string in
     let footprint,measured,kind=
       if not !exact_footprints then footprint,true,""
       else if not symbolic_sites || not !validate_resources then footprint,true,"concrete"
       (* a parametric or whole-range walk that passed the test above: its sites are pairwise
          disjoint at every point, so their sum is every instance's footprint *)
       else if !speculation>0 then footprint,true,"disjoint_sites" else
       (try
         let symbols=List.sort_uniq compare (List.concat_map (fun (x:site)->List.map fst x.base.terms) s.ports.borrowed) in
         let ranges=List.map (fun v->
           let lo,hi=(try interval line bounds {c=Z.zero;terms=[v,Z.one]} with Error _ | Not_found -> raise (Region_sum "symbol_without_range")) in
           if Z.gt lo hi then raise (Region_sum "symbol_without_range"); v,lo,hi) symbols in
         let points=List.fold_left (fun n (_,lo,hi)->
           let n=Z.mul n (Z.succ (Z.sub hi lo)) in if Z.gt n (Z.of_int footprint_points) then raise (Region_sum "above_point_limit"); n) Z.one ranges in
         ignore points;
         let best=ref Z.zero in
         let rec walk_points env=function
           | [] ->
             let placed=List.map (fun (x:site)->
               {x with base={c=List.fold_left (fun c (v,k)->Z.add c (Z.mul k (List.assoc v env))) x.base.c x.base.terms;terms=[]};top=None})
               s.ports.borrowed in
             best:=Z.max !best (site_count line (merge_sites line placed))
           | (v,lo,hi)::rest ->
             let x=ref lo in
             while Z.leq !x hi do walk_points ((v,!x)::env) rest; x:=Z.succ !x done in
         walk_points [] ranges;
         Z.add (Z.of_int s.peak) !best,true,"enumerated"
       with
       | Region_sum why -> footprint,false,why
       | Error _ | Split_loop _ | Not_found -> footprint,false,"site_not_placed") in
     (match List.assoc_opt "qubits" spec with
      | Some _->let limit=spec_value line local bounds spec "qubits" in
        if Z.gt footprint (Z.of_int limit) then contract_refusal line "GADGET_BUDGET" name "qubits" footprint (Z.of_int limit)
          (Printf.sprintf "%s qubit footprint: reservation %s exceeds limit %d" name (Z.to_string footprint) limit)
      | None->());
     (match List.assoc_opt "returned_ancilla_qubits" spec with Some _ when !validate_resources ->
       if not(Z.equal (Z.of_int (spec_value line local bounds spec "returned_ancilla_qubits")) (site_count line s.ports.returned)) then
         fail line "GADGET_RETURN_SPEC" (name^": declared returned storage differs from checked allocation identities") | _->());
     (match List.assoc_opt "runtime" spec with
      | Some _->let limit=spec_runtime line local bounds spec in
        if Z.gt duration limit && not loc_count_only then contract_refusal line "GADGET_BUDGET" name "runtime" duration limit
          (Printf.sprintf "%s: reservation %s exceeds limit %s" (name^" runtime") (Z.to_string duration) (Z.to_string limit))
      | None->());
     let present=Array.map(fun k->List.mem_assoc k spec)service_fields in
     if Array.exists Fun.id present && not(Array.for_all Fun.id present) then fail line "GADGET_PROFILE" (name^": incomplete six-service reservation");
     (* The measured busy window, as [absorb] would hold the measured services: clipped to the span. *)
     let measured_window=if not (Array.exists ((<>) 0) s.services) then None else Some (match s.busy with
       | Some (b0,b1) -> let c x=Z.max Z.zero (Z.min x duration) in
         let b0=c b0 and b1=c b1 in if Z.lt b0 b1 then b0,b1 else Z.zero,duration
       | None -> Z.zero,duration) in
     if Array.for_all Fun.id present then (
       let previous=Option.value ~default:(Array.make (Array.length s.services) 0) (Hashtbl.find_opt measured_services name) in
       Hashtbl.replace measured_services name (Array.mapi (fun i n->max n previous.(i)) s.services);
       Hashtbl.replace measured_footprint name (Z.max footprint (Option.value ~default:Z.zero (Hashtbl.find_opt measured_footprint name)));
       let profile=Array.map(spec_value line local bounds spec)service_fields in
       Array.iteri(fun i n->if n>profile.(i) && not loc_count_only then
         contract_refusal line "GADGET_PROFILE_NOT_ADMITTED" name service_fields.(i) (Z.of_int n) (Z.of_int profile.(i))
           (Printf.sprintf "%s: reservation %d exceeds limit %d" (name^" "^service_fields.(i)^" conservative upper bound") n profile.(i)))s.services;
       (* The declared service window [lo, hi) from the gadget's start, 0 <= lo <= hi <= runtime: the
          measured busy window must lie inside it. Sound for the caller: it is charged peaks at
          least the measured ones over a window that holds the measured one. *)
       let window=match List.assoc_opt window_lo spec with
         | None -> None
         | Some _ ->
           let lo=spec_time line local bounds spec window_lo and hi=spec_time line local bounds spec window_hi in
           let text=Printf.sprintf "[%s, %s)" (Z.to_string lo) (Z.to_string hi) in
           if Z.sign lo<0 then fail line "GADGET_WINDOW" (name^": declared service window "^text^" starts before the gadget");
           if Z.gt lo hi then fail line "GADGET_WINDOW" (name^": declared service window "^text^" ends before it starts");
           let bound,what=match List.assoc_opt "runtime" spec with
             | Some _ -> spec_runtime line local bounds spec,"declared runtime"
             | None -> duration,"declared span" in
           if Z.gt hi bound then fail line "GADGET_WINDOW"
             (Printf.sprintf "%s: declared service window %s ends after the %s %s" name text what (Z.to_string bound));
           (match measured_window with
            | Some (m0,m1) when (Z.lt m0 lo || Z.gt m1 hi) && not loc_count_only ->
              contract_refusal line "GADGET_WINDOW" name "service_window" m1 hi
                (Printf.sprintf "%s: busy window [%s, %s) outside declared %s" name (Z.to_string m0) (Z.to_string m1) text);
              (* only when collecting: the caller is charged over both *)
              Some (Z.min lo m0,Z.max hi m1)
            | _ -> Some (lo,hi)) in
       record ~measured ~kind footprint measured_window;
       (* Measurement mode keeps each gadget's actual demand instead of its
          contract, so tight contracts can be derived bottom-up. *)
       if Sys.getenv_opt "FORMALRV_VM_ACTUAL_SERVICES"=Some "1" then s else
       (* The empty call. The span of this instance is 0 at every point of the region ([duration] is
          the span's upper end) and the body, verified against the contract above, measures no
          service: nothing can be held over an empty interval, so the caller is charged the
          measurement (no service), not the contract's profile, which [absorb] would refuse as a
          nonzero reservation with zero span. Everything else of the measured summary passes on as
          for any call: a nonzero peak is still that refusal, and retained storage, borrowed sites
          and record windows are absorbed as measured. A declared service window is satisfied (no
          measured window). A span that is only possibly 0 has a positive upper end: unchanged. *)
       if Z.sign duration=0 && measured_window=None then s else
       (* only when collecting can a measured peak exceed the contract here: charge the larger *)
       let profile=if !collect_violations then Array.mapi (fun i n->max n profile.(i)) s.services else profile in
       match window with
       (* The contract declares no window: it is held over the whole declared span. *)
       | None -> {s with services=profile;busy=Some (Z.zero,duration)}
       (* Held over the declared window, within the span of this instance. *)
       | Some (lo,hi) -> {s with services=profile;busy=Some (lo,Z.min hi duration)})
     else (record ~measured ~kind footprint measured_window; s) in
 (* The contract step of one called instance, and what the instance reached ([reach]): what its
    body reached, the gadget itself, and the explicit round gadget when this is a call of it on
    qubits of the data register (an explicit listing keeps its data alive by such calls). *)
 let apply_contract name line local bounds duration (s:summary) =
   let round= !explicit_round=Some name && List.exists (fun (x:site)->x.reg="data") s.ports.borrowed in
   let charged=contract_step name line local bounds duration s in
   let reach=reach_add (reach_union s.reach charged.reach) name in
   {charged with reach=if round then reach_add reach reach_round else reach} in
 let templates : (string,template) Hashtbl.t = Hashtbl.create 16 in
 let translate_template line bounds g args =
   match offset_shape g g.span_text, Hashtbl.find_opt templates g.name with
   | Some _, Some _ when Hashtbl.mem reuse_unsafe g.name -> None
   | Some _, Some _ when !frame_table_on -> None
   | Some shape, Some t ->
     (try
       (* The template's obligations are replaced below by the register bounds of the formals'
          regions at this placement, and its parameter-domain obligations ("P:", which speak of the
          first call's arguments, not of sites) are not needed. Anything else it carries (a
          disjointness or a table extent assumed under a parameter) holds at the first placement
          only: no reuse. *)
       if List.exists (fun (reg,_,_) -> String.contains reg ':' && reg<>"P:") t.tsummary.obligations then raise Exit;
       let arg f=List.assoc f (List.combine g.formals args) and targ f=List.assoc f t.targs in
       let delta f=combine line (-1) (arg f) (targ f) in
       let region bnds base e={reg=e.sreg;base=combine line 1 base {c=e.slo;terms=[]};count=Z.sub e.shi e.slo;top=None} in
       (* current placement must respect register bounds and keep formals apart *)
       let current=List.map (fun e->e,region bounds (arg e.sformal) e) shape in
       let deferred=ref [] in
       List.iter (fun (_,site)->
         if has_param site.base then deferred:=(site.reg,site.base,site.count):: !deferred else
         let lo,hi=interval line bounds site.base in
         if Z.sign lo<0 || Z.gt (Z.add hi site.count) (List.assoc site.reg !widths_now) then raise Exit) current;
       List.iter (fun (e1,s1)->List.iter (fun (e2,s2)->
         if e1.sformal<>e2.sformal && s1.reg=s2.reg && not(disjoint_sites line bounds s1 s2) then raise Exit) current) current;
       (* At the first placement the regions of different formals must be apart too. Where they
          overlap, one formal's site can lie inside the other's region and be merged with one of
          its sites into a single port site, which the other formal alone would then move. With
          the regions apart, a port site inside one region holds that formal's sites only. *)
       let placed=List.map (fun e->e,region t.tbounds (targ e.sformal) e) shape in
       List.iter (fun (e1,s1)->List.iter (fun (e2,s2)->
         if e1.sformal<>e2.sformal && s1.reg=s2.reg && not(disjoint_sites line t.tbounds s1 s2) then raise Exit) placed) placed;
       (* each template port site must belong to exactly one formal region *)
       let owners site=List.filter (fun e->e.sreg=site.reg &&
           contains_site line t.tbounds (region t.tbounds (targ e.sformal) e) site) shape in
       let move site=if not(List.exists (fun e->e.sreg=site.reg) shape) then site else
         match owners site with
         | [e]->{site with base=combine line 1 site.base (delta e.sformal)}
         | _->raise Exit in
       let p=t.tsummary.ports in
       diag_bump diag_walks ("reused "^g.name);
       Some {t.tsummary with obligations=compact_obligations !deferred;ports={borrowed=List.map move p.borrowed;returned=List.map move p.returned;
         consumed=List.map move p.consumed;private_names=List.map move p.private_names;
         windows=List.map(fun (s,f,l)->(move s,f,l))p.windows;unwindowed=List.map move p.unwindowed;
         rreads=List.map(fun (s,x)->(move s,x))p.rreads;rraw=List.map(fun (s,x)->(move s,x))p.rraw;
         rwrites=List.map(fun (s,x)->(move s,x))p.rwrites;rdecodes=List.map(fun (s,x)->(move s,x))p.rdecodes;
         fw=p.fw;pf=pf_map move Fun.id p.pf};
         cexp=List.map (fun (s,k)->(move s,k)) t.tsummary.cexp;cimp=List.map move t.tsummary.cimp}
     with Exit | Not_found | Error _ -> None)
   | _ -> None in
 let check_obligation line bounds (reg,base,count) =
   let lo,hi=match String.split_on_char ':' reg with
     | [kind; rw; ww; _] when kind="D" || kind="E" || kind="U" || starts "B#" kind ->
       refined_interval line bounds base (fun lo hi ->
         Z.geq lo (Z.of_string rw) || Z.leq (Z.add hi (Z.pred count)) (Z.neg (Z.of_string ww)))
     | _ -> interval line bounds base in
   if starts "T:" reg then (
     let name=String.sub reg 2 (String.length reg-2) in
     match Hashtbl.find_opt bounded_tables name with
     | Some(extent,_,_)->bounded_table_interval line name extent false
         (zint line "table interval" lo) (zint line "table interval" (Z.add hi (Z.pred count)))
     | None->fail line "INTERNAL" "table obligation without a bounded table")
   else if starts "D:" reg || starts "E:" reg || starts "U:" reg || starts "B#" reg then (
     (* d = write base - read base ranges over [lo, hi + count - 1]: disjoint on one side.
        E: the same for a held qubit band (read) and a later target (write). *)
     match String.split_on_char ':' reg with
     | [kind; read_width; write_width; _] ->
       if not (Z.geq lo (Z.of_string read_width) || Z.leq (Z.add hi (Z.pred count)) (Z.neg (Z.of_string write_width))) then (
         if starts "B#" kind then fail line "LOOP_BORROW_OVERLAP" (Printf.sprintf
           "overlapping loop trips borrow %s: at these arguments the second starts %s..%s qubits after the first, within widths %s and %s"
           (Option.value ~default:"two groups" (Hashtbl.find_opt borrow_groups (int_of_string (sub kind 2 (String.length kind)))))
           (Z.to_string lo) (Z.to_string (Z.add hi (Z.pred count))) read_width write_width)
         else if kind="U" then fail line "DUPLICATE_OPERAND" "operands a parametric summary assumed distinct overlap at these arguments"
         else if kind="E" then fail line "QUBIT_BUSY" "qubit bands a parametric summary assumed disjoint overlap at these arguments"
         else fail line "RECORD_NOT_READY" "record bands a parametric summary assumed disjoint overlap at these arguments")
     | _ -> fail line "INTERNAL" "malformed disjointness obligation")
   else if reg="P:" then (
     if Z.sign lo<0 || Z.gt (Z.add hi count) (Z.succ param_big) then
       fail line "PARAMETER_DOMAIN" "argument outside the parametric summary domain")
   else if Z.sign lo<0 || (match List.assoc_opt reg !widths_now with
       | Some w -> Z.gt (Z.add hi count) w
       | None -> false (* the source record register declares no width *)) then
     fail line "REGISTER_BOUNDS" (reg^" operand exceeds program register bound") in
 let subst_affine line subst a =
   if not (List.exists (fun (v,_) -> List.mem_assoc v subst) a.terms) then a else
   List.fold_left (fun acc (v,k) -> match List.assoc_opt v subst with
     | Some b -> combine line 1 acc (scale line k b)
     | None -> combine line 1 acc {c=Z.zero;terms=[v,k]}) (scalar_z a.c) a.terms in
 let instantiate line bounds subst s =
   let sites l=merge_sites line (List.rev_map (fun x->{x with base=subst_affine line subst x.base}) l) in
   let obligations=List.filter_map (fun (reg,base,count) ->
     let base=subst_affine line subst base in
     if has_param base then Some (reg,base,count) else (
       (try check_obligation line bounds (reg,base,count) with Error _ as ex ->
         if Sys.getenv_opt "V44_TRACE"=Some "1" then Printf.eprintf "OBLIGATION %s [%s + %s] count %s failed
%!" reg
           (String.concat " + " (List.map (fun (v,k)->Z.to_string k^"*"^v) base.terms)) (Z.to_string base.c) (Z.to_string count);
         raise ex); None)) s.obligations
     |> compact_obligations in
   let p=s.ports in
   let one x={x with base=subst_affine line subst x.base} in
   {s with obligations;ports={borrowed=sites p.borrowed;returned=sites p.returned;
     consumed=sites p.consumed;private_names=sites p.private_names;
     windows=List.map(fun (x,f,l)->(one x,f,l))p.windows;unwindowed=sites p.unwindowed;
     rreads=List.map(fun (x,t)->(one x,t))p.rreads;rraw=List.map(fun (x,t)->(one x,t))p.rraw;
     rwrites=List.map(fun (x,t)->(one x,t))p.rwrites;rdecodes=List.map(fun (x,t)->(one x,t))p.rdecodes;
     fw=p.fw;pf=pf_map one Fun.id p.pf};
     cexp=List.map (fun (x,k)->(one x,k)) s.cexp;cimp=List.map one s.cimp;
     credit=List.map (fun (x,w,n,o)->(one x,w,n,o)) s.credit} in
 let summaries_old_t=ref (Hashtbl.create 1) in
 let param_summaries=Hashtbl.create 64 and param_summaries_old=ref (Hashtbl.create 1) and param_failures=Hashtbl.create 16 and param_successes=Hashtbl.create 16 in
 let wide_failed=Hashtbl.create 16 in
 (* Loop symbols. A loop's index symbol is named by what it stands for: the loop's line, the depth
    of its frame and its bounds. Two walks of the same loop statement in the same position then
    use the same symbol, so what was learnt about a call inside the loop (its summary, under the
    argument expressions and ranges that are its key) is found again when an enclosing region or
    gadget is walked again; with a fresh number per walk nothing keyed on an inner loop was ever
    shared. Every table keyed by the symbol is rewritten or cleared when the loop is entered. A
    name that is live in [bounds] (the loop inside itself through a call) gets a fresh number, as
    does every loop under FORMALRV_VM_FRESH_LOOPS=1 (the naming before this rule). *)
 let fresh_loops=Sys.getenv_opt "FORMALRV_VM_FRESH_LOOPS"=Some "1" in
 let loop_symbol bounds description =
   let named="loop#"^description in
   let symbol=if fresh_loops || List.mem_assoc named bounds
       || List.exists (fun (v,_) -> residue_owner v=named) bounds then "loop#"^string_of_int !serial else named in
   Hashtbl.remove no_residue symbol; Hashtbl.remove relational symbol;
   symbol in
 (* Arm memo. A `case` with a selector that varies walks every arm the selector takes, each as a closed
    frame, and merges them as alternatives. An arm whose statements are leaves (no body of their own, no
    `for`, `when`, `case` or `call`) is walked from its own lines and from the values of the names those
    lines mention; the selector, the other arms and the call that reached the gadget do not enter it.
    Its summary is kept only when every such value is a number or an expression in parameters of
    parametric walks: then no loop symbol, with its range, its residue classes and the gap rule that
    belongs to its loop, can have entered the walk. The names are resolved as the walk resolves them
    ([lookup_var]: a binding of the frame before a formal or a global), so an arm that names a loop
    binder of its own gadget is never kept while the binder is a symbol. The key: the arm's line, those
    values, the frame depth and the walk's modes. Not kept at all: an arm of the program's own frame,
    an arm walked with an inherited timing base or under pinned expressions, an arm that mentions an
    input table. A gadget that is one large `case` (a fan ladder: 1,480 arms) so walks each arm once
    per placement of its formals, however many calls and selector expressions select it.
    FORMALRV_VM_NO_ARM_MEMO=1 walks every arm every time, as before. FORMALRV_VM_ARM_MEMO_CHECK=1
    walks the arm again on every use of a kept summary and refuses (INTERNAL) when the two differ. *)
 let arm_memo=Hashtbl.create 1024 and arm_memo_old=ref (Hashtbl.create 1)
 and arm_names : (int, string list option) Hashtbl.t=Hashtbl.create 1024 in
 let arm_memo_on=Sys.getenv_opt "FORMALRV_VM_NO_ARM_MEMO"<>Some "1" in
 let arm_memo_check=Sys.getenv_opt "FORMALRV_VM_ARM_MEMO_CHECK"=Some "1" in
 (* Check mode. A kept summary and the summary of a walk made now are compared whole, but for the
    serial number that ends the name of a deferred disjointness obligation (`U:1:1:<serial>`, `D:`,
    `E:`, `B#`): a walk draws a fresh one, and nothing reads it but the name's uniqueness. A
    difference stops the run at once, with a line on stderr and exit code 86. It is not raised as a
    refusal: a refusal inside a parametric or widened walk is taken by that walk's fallback (the
    call is walked exactly instead), and the run would end with a verdict and no trace of the
    difference. *)
 let memo_same (a:summary) (b:summary) =
   let unnumbered ((reg,base,count) as o) =
     if starts "U:" reg || starts "D:" reg || starts "E:" reg || starts "B#" reg then
       (match String.rindex_opt reg ':' with Some i -> (String.sub reg 0 i,base,count) | None -> o)
     else o in
   (* sorted: the order the obligations were merged in can follow the serials *)
   let plain (s:summary) = {s with obligations=List.sort compare (List.map unnumbered s.obligations)} in
   (try compare (plain a) (plain b)=0 with Invalid_argument _ -> false) in
 let memo_check_failed line what =
   prerr_endline (Printf.sprintf "FORMALRV_VM_ARM_MEMO_CHECK: line %d: %s" line what);
   exit 86 in
 let arm_ident=Str.regexp "[A-Za-z_][A-Za-z0-9_']*" in
 let names_of_arm (arm:node) = match Hashtbl.find_opt arm_names arm.line with
   | Some r -> r
   | None ->
     let leaf (n:node) = n.children=[] && not (starts "for " n.text || starts "when " n.text || starts "case " n.text)
       && find n.text "call "=None in
     let r=if arm.children=[] || not (List.for_all leaf arm.children) then None else (
       let seen=Hashtbl.create 16 in
       List.iter (fun (n:node) ->
         let pos=ref 0 in
         (try while true do
            let _=Str.search_forward arm_ident n.text !pos in
            Hashtbl.replace seen (Str.matched_string n.text) (); pos:=Str.match_end ()
          done with Not_found -> ())) arm.children;
       let names=List.sort compare (Hashtbl.fold (fun k () a -> k :: a) seen []) in
       if List.exists (fun n -> Hashtbl.mem input_tables n || Hashtbl.mem bounded_tables n) names then None
       else Some names) in
     Hashtbl.replace arm_names arm.line r; r in
 (* The join of a `case`'s arms. Two things, both off under FORMALRV_VM_NO_CASE_JOIN=1.
    (1) The arms' qubit windows are joined as one list, and the frame that holds the `case` checks
    every entry. Arms of one gadget repeat many entries exactly (a fan ladder's 1,480 arms all
    build the same fan-out on the same ancillas at the same times). An entry equal to an earlier
    one, the same site over the same window, is left out: in the frame's check it has the same
    time, line and owner as that earlier entry and is handled directly after it, where it finds
    the site already borrowed, reserves it again for the same owner until the same time, and adds
    a use the window hull already has. The first of each kept entry stays where it was.
    (2) The joined summary is computed from the arms' summaries and from nothing else. When every
    arm was found in the arm memo or put there, the arms' keys name those summaries, and the join
    is kept under the list of keys (a few dozen joins: each can hold a million windows). Under
    FORMALRV_VM_ARM_MEMO_CHECK=1 a kept join is computed again on every use and compared. *)
 let case_join_on=Sys.getenv_opt "FORMALRV_VM_NO_CASE_JOIN"<>Some "1" in
 (* FORMALRV_VM_PARAM_COUNTS_LOOP_REFUSALS=1: the former count of parametric-walk refusals (see
    [param_walk_once]). *)
 let param_counts_loop_refusals=Sys.getenv_opt "FORMALRV_VM_PARAM_COUNTS_LOOP_REFUSALS"=Some "1" in
 (* [every_read_plain]: the line of an `every` loop that is to be read as written by the next visit
    of its node (see the statement rule for an `every` loop whose trip count moves with a step loop). *)
 let every_read_plain=ref 0 and every_step_only=Sys.getenv_opt "FORMALRV_VM_EVERY_STEP_ONLY"=Some "1" in
 let abstract_case_on=Sys.getenv_opt "FORMALRV_VM_NO_ABSTRACT_CASE"<>Some "1" in
 (* the record case (draft): a listing opts in by writing `case record ...`; no earlier listing can *)
 let record_case_on=Sys.getenv_opt "FORMALRV_VM_NO_RECORD_CASE"<>Some "1" in
 (* 24 joins in RAM, or FORMALRV_VM_CACHE_LIMIT; a join that leaves RAM is spilled *)
 let case_limit=if Sys.getenv_opt "FORMALRV_VM_CACHE_LIMIT"<>None then cache_limit else 24 in
 let case_memo=Hashtbl.create 64 and case_memo_old=ref (Hashtbl.create 1) in
 let case_find key = match Hashtbl.find_opt case_memo key with
   | Some _ as r -> r
   | None -> (match Hashtbl.find_opt !case_memo_old key with
     | Some v as r -> Hashtbl.remove !case_memo_old key; Hashtbl.add case_memo key v; r
     | None ->
       (match spill_find (Obj.repr case_memo) key with
        | Some ((a,b,c,s),none) -> let v=(a,b,c,pf_none_restored (s,none)) in Hashtbl.add case_memo key v; Some v
        | None -> None)) in
 let case_add key v =
   if Hashtbl.length case_memo>=case_limit then (
     Hashtbl.iter (fun k ((_,_,_,(s:summary)) as v) -> spill_put (Obj.repr case_memo) k v (s.ports.pf==pf_none)) !case_memo_old;
     case_memo_old:=Hashtbl.copy case_memo; Hashtbl.reset case_memo);
   Hashtbl.add case_memo key v in
 let same_windows_once (l:(site*Z.t*Z.t) list) =
   if not case_join_on then l else (
     let seen=Hashtbl.create 4096 in
     let kept=List.filter (fun w -> if Hashtbl.mem seen w then false else (Hashtbl.add seen w (); true)) l in
     if Sys.getenv_opt "V44_TRACE"=Some "8" then Printf.eprintf "CASE_JOIN windows %d kept %d\n%!" (List.length l) (List.length kept);
     kept) in
 if Sys.getenv_opt "V44_TRACE"=Some "6" then at_exit (fun () ->
   Printf.eprintf "SIZES residue_info %d residue_capable %d relational %d loop_ranges %d abstract_bounds %d borrow_ids %d sum_memo %d summaries %d+%d param_summaries %d+%d wide_failed %d relational_memo %d expression_cache %d exact_call_lines %d no_residue %d heapMB %d residue_info %d envelope_ranges %d measured %d abstract %d diag %d probe %d
%!"
     (Hashtbl.length residue_info) (Hashtbl.length residue_capable) (Hashtbl.length relational) (Hashtbl.length loop_ranges)
     (Hashtbl.length abstract_bounds) (Hashtbl.length borrow_ids) (Hashtbl.length sum_memo) (Hashtbl.length summaries) (Hashtbl.length !summaries_old_t)
     (Hashtbl.length param_summaries) (Hashtbl.length !param_summaries_old) (Hashtbl.length wide_failed) (Hashtbl.length relational_memo)
     (Hashtbl.length expression_cache) (Hashtbl.length exact_call_lines) (Hashtbl.length no_residue)
     ((Gc.quick_stat ()).Gc.heap_words*8/1048576) (Hashtbl.length residue_info) (Hashtbl.length envelope_ranges)
     (Hashtbl.length measured_services) (Hashtbl.length abstract_bounds) (Hashtbl.length diag_partitions) (Hashtbl.length probe_sites));
 (* The timing base a loop, guard or case body inherits; read and cleared on frame entry, so a
    callee's frame never sees its caller's. *)
 let frame_base_in=ref None in
 let rec walk stack env bounds nodes =
  let pending=Hashtbl.create 8 and saved_sink= !obligation_sink and saved_loops= !pf_loops in
  obligation_sink:=pending;
  Fun.protect ~finally:(fun () -> obligation_sink:=saved_sink; pf_loops:=saved_loops)
    (fun () -> Vm_progress.gadget (match stack with (name,_,_)::_ -> name | [] -> "program")
       (fun () -> walk_frame pending stack env bounds nodes))
 and walk_frame pending stack env bounds nodes =
  let events=ref [] and finish=ref Z.zero and ops=ref Z.zero and calls=ref Z.zero and loops=ref Z.zero and compressed=ref false and frames=ref [] and recs=ref [] in
  let reached=ref 0 in
  (* rule 4: every span this frame lays, [lo, hi] with its credit, and whether all are at their exact times *)
  let spans=ref [] and spans_exact=ref true in
  (* rule 4: the record cells this frame's own statements surely write (no enclosing arm a run may skip),
     each with the time its write completes, and the cells its children write *)
  let stmt_writes=ref [] and child_writes=ref [] in
  let bvol=ref Z.zero and qvol=ref Z.zero and qbvol=ref Z.zero and opc=ref (Array.make nopc Z.zero) and envelope=ref [] in
  let cacc=ref [] and cevents=ref [] and cm_root= !cm_root_next in cm_root_next:=false;
  (* protocol findings (report only): this frame's record-reading statements, its children's
     needs and the parity outputs, for [check_records] *)
  let pfstmt:(int,bool*string) Hashtbl.t=Hashtbl.create 4 and pfwr:(int,string) Hashtbl.t=Hashtbl.create 4
  and pfloose:(int,unit) Hashtbl.t=Hashtbl.create 4 and pfgw=ref []
  (* rule U1: the case arms taken in place that the walk is inside (innermost first), and the ranks
     walked inside some *)
  and arms_in=ref [] and pfctx:(int,int list) Hashtbl.t=Hashtbl.create 4
  and pfwhole:(int,int*string) Hashtbl.t=Hashtbl.create 4 and pfneeds=ref [] and pfdq=ref [] in
  (* The timing base (docs/design/DECLARED_TRIP_CLOCKS.md): after a statement whose span varies
     with a loop symbol, later statements are declared at base + c for a constant c >= 0 and laid
     out at the base's numeric upper bound + c. Moving together keeps their order, overlaps and
     gaps exact. [inexact]: a varying end that could not become the base bounds the frame. *)
  let inherited= !frame_base_in in
  frame_base_in:=None;
  (* Bases, newest first; the oldest is the inherited base or the frame's own clock (0 at 0). *)
  let bases=ref [Option.value inherited ~default:(Symsum.zero,Z.zero)] and inexact=ref false in
  (* The laid start of the first statement that moved the base (see [sweep]'s busy window). *)
  let first_moved=ref None in
  let newest ()=List.hd !bases in
  let current_base ()=if inherited<>None || List.length !bases>1 then Some (newest ()) else None in
  let has_base ()=current_base ()<>None || !inexact in
  (* The base of this frame's own moves, against the inherited one: its laid position less a lower bound
     of where it really is.  What this frame exports is widened by it ([rec_event.rslack]). *)
  let slack_seen=ref None and extra_slack=ref Z.zero in
  let slack_now ()=Z.add !extra_slack (match !bases with
    | [_] | [] -> Z.zero
    | ((b,lb)::_) as now ->
      (match !slack_seen with
       | Some (at,v) when at==now -> v
       | _ ->
         let ib,ilb=Option.value inherited ~default:(Symsum.zero,Z.zero) in
         (* No base lies before the start of the statement that first moved one, however loose [lo]
            is: that start is exact (a call declared from the oldest base at an offset >= 0, CHAIN; a
            loop or guard at its child's earliest event), every later base is the end of a statement
            declared from the newest one at an offset >= 0 whose duration [advance] has checked covers
            the newest base's laid end, every value being a natural number, and a gap base is at
            least the lower bound it was laid from.  So b - ib >= [first_moved] - ilb. *)
         let least=match !first_moved with Some t -> Z.sub t ilb | None -> Z.zero in
         let v=try
             (* a difference with no free symbol, only explicit tables, has one value: the true
                distance of the two bases, so the slack is exactly what was laid beyond it; an
                interval of it would bound each table read by the table's range *)
             let d=Symsum.sub b ib in
             let lo=match (try Some (Symsum.eval (fun _ -> raise Not_found) d)
                           with Not_found | Symsum.Unsupported _ | Division_by_zero | Invalid_argument _ -> None) with
               | Some q -> q
               | None -> fst (sinterval 0 bounds d) in
             Z.max Z.zero (Z.sub (Z.sub lb ilb) (Z.max least (q_floor lo)))
           with Error _ | Symsum.Unsupported _ | Not_found | Division_by_zero -> Z.max Z.zero (Z.sub (Z.sub lb ilb) least) in
         slack_seen:=Some (now,v); v)) in
  let only_case=ref None and statements=ref 0 in
  (* [first_off] of this frame; [optional]: a statement walked here that a run may skip *)
  let first_bound=ref None and optional=ref 0 in
  let note_first t=if !optional=0 then first_bound:=Some (match !first_bound with Some u -> Z.min u t | None -> t) in
  (* Step Z2: the frame state an abandoned attempt may have absorbed into, restorable. *)
  let snapshot () =
    let e= !events and f= !finish and o= !ops and c= !calls and l= !loops and cp= !compressed and bv= !bvol and qv0= !qvol and qbv0= !qbvol and oc0= !opc and ca0= !cacc and ce0= !cevents
    and fr= !frames and r= !recs and b= !bases and ix= !inexact and oc= !only_case and st= !statements and en= !envelope and fm= !first_moved
    and pend=Hashtbl.copy pending and owner= !absorb_owner and pn= !pfneeds and pq= !pfdq and pg= !pfgw and rc= !reached
    and sp= !spans and spx= !spans_exact and sw= !stmt_writes and cw= !child_writes in
    (fun () -> spans:=sp; spans_exact:=spx; stmt_writes:=sw; child_writes:=cw; reached:=rc; pfneeds:=pn; pfdq:=pq; pfgw:=pg; events:=e; finish:=f; ops:=o; bvol:=bv; qvol:=qv0; qbvol:=qbv0; opc:=oc0; cacc:=ca0; cevents:=ce0; calls:=c; loops:=l; compressed:=cp; frames:=fr; recs:=r;
       bases:=b; inexact:=ix; only_case:=oc; statements:=st; envelope:=en; first_moved:=fm; absorb_owner:=max owner !absorb_owner;
       Hashtbl.reset pending; Hashtbl.iter (Hashtbl.replace pending) pend) in
  (* A statement's numeric time for events, its exact time, and, when it is declared from an
     older base, the time left until the next newer base: it must have ended by then. *)
  let place line start =
    let tp=match start with `Fixed t -> Symsum.of_z t | `Sym tp -> tp in
    let rec find next = function
      | [] -> fail line "CHAIN" (if !inexact
          then "a start follows a variable-length statement that earlier parallel work may outlast"
          else "a start after a variable-length statement is a base's end plus a constant; this one differs from the latest by "
            ^Symsum.to_string (Symsum.sub tp (fst (newest ()))))
      | (b,lb) :: older ->
        (* An offset is constant when its exact range over the region is one point: the
           region may pin a table read that the other side keeps symbolic. *)
        let c=Symsum.sub tp b in
        let c=if Symsum.is_const c then Some (Symsum.const_value c) else
          (match sinterval line bounds c with lo,hi when Q.equal lo hi -> Some lo | _ -> None
           | exception (Error _ | Symsum.Unsupported _) -> None) in
        match c with None -> find (Some b) older | Some c ->
        if not (Z.equal (Q.den c) Z.one) || Q.sign c<0 then fail line "CHAIN"
          ("a start after a variable-length statement must not precede its end (offset "^Q.to_string c^" ns)");
        Z.add lb (Q.num c), tp, Option.map (fun n -> Symsum.sub n tp) next in
    find None !bases in
  let within line deadline dur_p = match deadline with
    | None -> ()
    | Some d ->
      let slack=Symsum.sub d dur_p in
      let lo,_=sinterval line bounds slack in
      if Q.sign lo<0 && not (domain_nonnegative line bounds slack) then fail line "CHAIN"
        "a statement declared from an earlier base may run past a later variable-length statement's end" in
  let exact_at t = let b,lb=newest () in Symsum.add b (Symsum.of_z (Z.sub t lb)) in
  (* A statement laid out over [time, time + dur_hi] with exact start and duration: a varying
     duration makes its end the base when every earlier statement (latest laid end [before]) has
     ended by then at every point of the region. *)
  let advance line ~before time start_p dur_p dur_hi =
    if not (Symsum.is_const dur_p) then (
      let gap=Symsum.sub dur_p (Symsum.of_z (Z.sub before time)) in
      let lo,_=sinterval line bounds gap in
      if Q.sign lo>=0 || domain_nonnegative line bounds gap then (
        bases:=(Symsum.add start_p dur_p, Z.add time dur_hi) :: !bases; inexact:=false;
        first_moved:=Some (match !first_moved with Some t -> Z.min t time | None -> time))
      else (
        if probe_on then probe_bump (Printf.sprintf "inexact end line %d: gap down to %s (laid end before %s, start %s, duration %s)"
          line (Q.to_string lo) (Z.to_string before) (Z.to_string time)
          (let d=Symsum.to_string dur_p in if String.length d>160 then String.sub d 0 160^"..." else d));
        inexact:=true)) in
  let event ?(blocks=0) ?(q=0) ?(qb=0) ?(cx=cm_zero) at memory services line =
    events:={at;memory;services;line;blocks;q;qb}::!events;
    if !cm_on then (
      let round=Z.mul (Z.of_int blocks) (Z.of_int !cm_block_bits) in
      let all=Z.add (Z.mul (Z.of_int 2) (Z.of_int memory)) (Z.mul (Z.of_int !cm_window) round) in
      cevents:={cat=at;ckey=line;cmem=memory;cd=[|Z.add cx.(0) all;cx.(1);cx.(2);Z.add cx.(3) round|]}:: !cevents) in
  (* [event] in two halves, for a region whose qubit curve is a staircase (H): the qubit event
     alone, and the classical-memory event alone, exactly as [event] would record it. *)
  let qevent ?(q=0) ?(qb=0) at memory services line =
    events:={at;memory;services;line;blocks=0;q;qb}::!events in
  let cevent ~cx line at memory =
    if !cm_on then
      cevents:={cat=at;ckey=line;cmem=memory;cd=[|Z.add cx.(0) (Z.mul (Z.of_int 2) (Z.of_int memory));cx.(1);cx.(2);cx.(3)|]}:: !cevents in
  let interval line start duration memory services =
    let stop=Z.add start duration in finish:=Z.max !finish stop;
    if !reactive_uniform<>[] then spans:=(start,stop,[],-1):: !spans;
    if Z.sign duration>0 then (event start memory services line;event stop (-memory) (Array.map (~-) services) line)
    else if memory<>0 || Array.exists((<>)0)services then fail line "DURATION" "nonzero reservation with zero span" in
  let absorb ?ramp ?mramp ?owner ?(credit=[]) ?(trips=[]) line start duration s =
    List.iter defer s.obligations;
    reached:=reach_union !reached s.reach;
    let stop=Z.add start duration in finish:=Z.max !finish stop;
    let owner=if !validate_resources then (match owner with Some o -> o | None -> incr absorb_owner; !absorb_owner) else -1 in
    (* rule U1: a region of a loop whose period is charged shares the loop's owner and takes a rank
       of its own, after the regions before it *)
    let rank=if owner>=0 && owner<> !absorb_owner then (incr absorb_owner; !absorb_owner) else owner in
    if rank>=0 && !arms_in<>[] then Hashtbl.replace pfctx rank !arms_in;
    if !validate_resources then (
      (* a region of a loop whose period is charged at its upper end is laid late: in this frame too, its
         uses and reads start from the lower bound *)
      let ein= !extra_slack in
      let lowered x=Z.max Z.zero (Z.sub x ein) in
      frames:={at_time=lowered start;until=stop;rank=line;at_line=line;owner;akind=0;
        allocate=[];borrow=s.ports.unwindowed;release=[];private_frame=s.ports.private_names;give=s.ports.returned;take=s.ports.consumed;aslack=slack_now ()}::!frames;
      if Sys.getenv_opt "V44_TRACE"=Some "2" then List.iter (fun (site,f,l) -> Printf.eprintf "WINDOW line %d owner %d %s[%s+%s] [%s, %s] (start %s, duration %s)
%!" line owner site.reg (String.concat "+" (List.map (fun (v,k)->Z.to_string k^"*"^v) site.base.terms)) (Z.to_string site.base.c)
        (Z.to_string (Z.add start f)) (Z.to_string (Z.add start l)) (Z.to_string start) (Z.to_string duration)) s.ports.windows;
      (* rule 3b: the trips' windows go with the window at the same place of the list, and only when the
         list is the one they were made for, window by window *)
      let trips=if cm_root && trips<>[] && List.length trips=List.length s.ports.windows
                   && List.for_all2 (fun (k,_) w -> k=w) trips s.ports.windows then Array.of_list (List.map snd trips) else [||] in
      List.iteri(fun index (site,f,l)->
        (* storage the child allocated and gives back is its own until then: its uses are not moved *)
        let own=Z.sign ein>0 && List.exists (fun r->contains_site line bounds r site) s.ports.returned in
        let at f=if own then Z.add start f else lowered (Z.add start f) in
        let fa={at_time=at f;until=Z.add start l;rank=line;at_line=line;owner;akind=0;
          allocate=[];borrow=[site];release=[];private_frame=[];give=[];take=[];aslack=slack_now ()} in
        frames:=fa::!frames;
        (* rule 3b: the program frame's loop window, one per trip, for the idle cadence alone *)
        if Array.length trips>0 then (match trips.(index) with
          | Some per -> idle_replace:=(fa,List.map (fun (x,f,l)->{fa with at_time=at f;until=Z.add start l;borrow=[x]}) per):: !idle_replace
          | None -> ()))s.ports.windows;
      let add kind items=List.iter(fun (site,x)->recs:={rtime=Z.add start x;rlast=Z.add start x;rissue=lowered start;rowner=owner;rrank=rank;rkind=kind;rsite=site;rline=line;rslack=slack_now ()}::!recs)items in
      let add_reads kind items=List.iter(fun (site,(x,y))->
          recs:={rtime=lowered (Z.add start x);rlast=Z.add start y;rissue=lowered (Z.add start x);rowner=owner;rrank=rank;rkind=kind;rsite=site;rline=line;rslack=slack_now ()}::!recs)items in
      add_reads 0 s.ports.rreads;add_reads 1 s.ports.rraw;add 2 s.ports.rwrites;add 3 s.ports.rdecodes;
      if !reactive_uniform<>[] then child_writes:=List.map fst s.ports.rwrites @ !child_writes;
      List.iter (fun (i,c)->recs:={rtime=Z.add start c;rlast=Z.add start c;rissue=lowered (Z.add start i);rowner=owner;rrank=rank;rkind=2;rsite=frame_cell;rline=line;rslack=slack_now ()}::!recs) s.ports.fw;
      if s.ports.pf!=pf_none then (
        let needs kind=List.iter (fun (n:pf_need)->
          pfneeds:=(kind,owner,rank,{n with nfirst=Z.add start n.nfirst;nlast=Z.add start n.nlast;nvia=line}):: !pfneeds) in
        needs 0 s.ports.pf.nw;needs 1 s.ports.pf.nd;needs 2 s.ports.pf.np;
        List.iter (fun (p,t,c,m,g)->pfgw:=(rank,p,Z.add start t,c,m,g):: !pfgw) s.ports.pf.gw;
        (match s.ports.pf.nall with Some mark -> Hashtbl.replace pfwhole owner mark | None -> ());
        List.iter (fun (site,t)->pfdq:=(site,Z.add start t,start,owner):: !pfdq) s.ports.pf.dq));
    if s.retained>s.peak then fail line "INTERNAL" "retained storage exceeds private peak";
    (* a region laid late (a period charged at its upper end) is charged from a lower bound of its real
       start, as a box: in this frame its laid start is not on the clock of its siblings *)
    let early= !extra_slack in
    if !reactive_uniform<>[] then (
      if Z.sign early>0 then spans_exact:=false;
      spans:=(Z.max Z.zero (Z.sub start early),stop,credit,owner):: !spans);
    let mramp=if Z.sign early>0 then None else mramp and ramp=if Z.sign early>0 then None else ramp in
    let stairs=if Z.sign duration>0 then (match mramp with Some m -> memory_staircase line duration s m | None -> None) else None in
    (* Design T (VM_PEAK_STAIRCASE.md, 9.5): a child that carries a tail and is laid at its exact
       time (no base has moved in this frame, so [start] is the child's clock 0 exactly) is charged
       its decreasing curve instead of a box at its peak: its peak at [start], each lower level from
       that level's time on, a step at or after the span dropped (from the span's end the caller
       charges the retained storage, as for the box). In the form of H's steps: the amounts to add,
       and the level the curve stands at when the span ends. A region of a loop lays its own steps
       ([mramp]) and carries no tail.
       Text order. The steps are events on the call's line, and [sweep] takes one instant's events
       by line, then by amount. That is the child's place in the program written out: its
       statements stand where the call stands. A statement of this frame on an earlier line that
       requests at the instant of a down-step is taken before it (the sum passes through the
       child's level before the instant: counted). One on a later line is taken after it, and
       needs "the child is at or below the step's level once its own events of that instant are
       done": what a step at an instant bounds ([tail_of_levels]: the new level at the instant
       only when the instant only releases, otherwise from the next nanosecond).
       A statement later in the text but declared from the frame's own clock after a base has
       moved (an older base, [place]) is laid at its exact time, like the curve: the two meet at
       exact times, in text order at a shared instant. A statement laid from the moved base is
       after the child's whole span ([advance] moves a base only past every earlier laid end). *)
    let stairs=match stairs,s.tail with
      | None,Some ((_,u1)::rest) when !memory_tails && mramp=None && Z.sign duration>0 && not (has_base ()) && u1=s.peak
                                     && List.exists (fun (t,_) -> Z.lt t duration) rest ->
        let steps,last=List.fold_left (fun (acc,prev) (t,u) ->
          if Z.lt t duration then ((t,u-prev)::acc,u) else (acc,prev)) ([Z.zero,u1],u1) rest in
        Some (List.rev steps,last)
      | _ -> stairs in
    if Z.sign duration>0 then (
      (match stairs with
       | None -> event ~cx:(cm_part s.cpk s.peak) (Z.max Z.zero (Z.sub start early)) s.peak (zero ()) line
       | Some (steps,_) ->
         (* Only the qubit curve changes. The classical-memory events are the two the flat charge
            lays, with the same amounts and the same sort keys (the classical sweep orders one
            instant's events by line and then by qubit amount, so that a region's end comes before
            the next region's start: the amounts recorded there stay the flat ones). *)
         cevent ~cx:(cm_part s.cpk s.peak) line start s.peak;
         qevent start 0 (zero ()) line;
         List.iter (fun (at,dm) -> qevent (Z.add start at) dm (zero ()) line) steps);
      (* Services are held over the summary's busy window only, clipped to its span: outside it the
         summary reserves none. Services without a window are held over the whole span. *)
      if Array.exists ((<>) 0) s.services then (
        let b0,b1=match s.busy with
          | Some (b0,b1) -> let c x=Z.max Z.zero (Z.min x duration) in
            let b0=c b0 and b1=c b1 in if Z.lt b0 b1 then b0,b1 else Z.zero,duration
          | None -> Z.zero,duration in
        let flat () = events:={at=Z.max Z.zero (Z.sub (Z.add start b0) early);memory=0;services=s.services;line;blocks=0;q=0;qb=0}
          ::{at=Z.add start b1;memory=0;services=Array.map (~-) s.services;line;blocks=0;q=0;qb=0}:: !events in
        match ramp with
        | None -> flat ()
        | Some r -> (match staircase line duration (b0,b1) s r with
          | None -> flat ()
          | Some steps -> List.iter (fun (at,services) ->
              events:={at=Z.add start at;memory=0;services;line;blocks=0;q=0;qb=0}:: !events) steps));
      (* Transfer returned storage atomically; it never disappears at return. *)
      (* from the callee's tail start its reservation drops to its own peak after that point: a
         caller that reads an export later charges it from there *)
      (let split= !cm_on && Z.sign s.ctail>0 && Z.lt s.ctail duration in
       if split then cevents:={cat=Z.add start s.ctail;ckey=min_int;cmem=0;cd=cm_map2 Z.sub s.cpt s.cpk}:: !cevents;
       match stairs with
       | None -> event ~cx:(Array.map Z.neg (cm_part (if split then s.cpt else s.cpk) s.peak)) ~q:s.retained ~qb:s.retained stop (s.retained-s.peak) (zero ()) line
       | Some (_,charged) ->
         (* the curve stands at [charged] = n*kept here; the region leaves s.retained *)
         cevent ~cx:(Array.map Z.neg (cm_part (if split then s.cpt else s.cpk) s.peak)) line stop (s.retained-s.peak);
         qevent ~q:s.retained ~qb:s.retained stop (s.retained-charged) (zero ()) line))
    else if s.peak<>0 || Array.exists((<>)0)s.services then fail line "DURATION" "nonzero call reservation with zero span"
    else if s.retained<>0 then event ~q:s.retained ~qb:s.retained stop s.retained (zero()) line;
    ops:=Z.add !ops s.ops;bvol:=Z.add !bvol s.bvol;qvol:=Z.add !qvol s.qvol;qbvol:=Z.add !qbvol s.qbvol;opc:=opc_add !opc s.opc;calls:=Z.add !calls s.calls;loops:=Z.add !loops s.loops;
    envelope:=envelope_add !envelope s.envelope;
    (* A zero-span region's classical bits: a one-ns reservation. Its exports may still be live;
       its imports are read by its end. *)
    if !cm_on && Z.sign duration=0 && Array.exists (fun x->Z.sign x<>0) s.cpk then
      cevents:={cat=stop;ckey=max_int;cmem=0;cd=s.cpk}
        ::{cat=Z.succ stop;ckey=min_int;cmem=0;cd=Array.map Z.neg s.cpk}:: !cevents;
    let cm_origin=Z.min stop (Z.add start (Z.max Z.zero s.ctail)) in
    List.iter (fun (x,k)->cacc:=(stop,(if k land 2<>0 then 2 else 3)+(if k land 4<>0 then 3 else 0),x,cm_origin):: !cacc) s.cexp;
    List.iter (fun x->cacc:=(stop,0,x,stop):: !cacc) s.cimp;
    compressed:= !compressed || s.compressed in
  (* A loop or guard: absorb it, then let a varying end become the base. *)
  let absorb_timed ?credit line start duration s =
    let before= !finish and start_p=exact_at start in
    absorb ?credit line start duration s;
    advance line ~before start start_p (match s.exact with Some w->w | None->Symsum.of_z duration) duration in
  (* A bounded-table read charged at its interval's upper end: counted once per execution of this
     frame, its interval [lo, hi] kept for the report. *)
  let charge line use names lo hi = List.iter (fun name ->
      let key=(name,line,use) in
      envelope:=envelope_add !envelope [key,Z.one];
      Hashtbl.replace envelope_ranges key (match Hashtbl.find_opt envelope_ranges key with
        | Some (a,b) -> Z.min a lo,Z.max b hi | None -> lo,hi)) names in
  (* An `every` loop whose trip count moves with an enclosing step loop is summed as `step P`
     (its horizon bounds the `every` horizon from above); step SE never undoes this. *)
  let every_as_step line env bounds text =
    let t=replace "≤" "<=" text in
    try
      let lo_text,rest=split_at line (sub t 4 (String.length t)) "<=" in
      let _,rest=split_at line rest "<" in
      let hi_text,_=split_at line rest " every " in
      let count=Symsum.sub (seval line env bounds (expression line hi_text))
        (seval line env bounds (expression line lo_text)) in
      not (Symsum.is_const count) && List.exists (Hashtbl.mem relational) (poly_symbols [] count)
      && Q.sign (fst (sinterval line bounds count)) >= 0
    (* [Param_refusal]: the header holds a strict parameter, which the symbolic evaluator does not
       read. This is only the question whether the loop is taken as a step loop; it is not, and
       its bounds are then evaluated as an `every` loop's, exactly or with the refusal. *)
    with Error _ | Split_loop _ | Symsum.Unsupported _ | Not_found | Param_refusal _ -> false in
  (* The parts of a `for lo <= v < hi step S ns:` header, texts and parsed expressions. *)
  let step_header line text =
    try
      let t=replace "≤" "<=" text in
      let lo_text,rest=split_at line (sub t 4 (String.length t)) "<=" in
      let binder,rest=split_at line rest "<" in
      let hi_text,step=split_at line rest " step " in
      let step=trim(sub step 0 (String.length step-1)) in
      if not (ends " ns" step) then None else
      let step_text=trim(sub step 0 (String.length step-3)) in
      Some (lo_text,trim binder,hi_text,step_text,expression line lo_text,expression line hi_text,expression line step_text)
    with Error _ | Not_found | Invalid_argument _ -> None in
  let rec walk_nodes env bounds nodes =
  let sites line ~records ?(fallback=1) text =
    let ranges=parse_sites line env bounds ~records ~fallback text in
    List.iter(fun s->if Z.sign s.count>0 then (
      if has_param s.base then defer (s.reg,s.base,s.count) else
      let lo,hi=interval_affine line bounds s.base in
      let extent=Z.add hi s.count in
      (* The source record register declares no width: it is not a machine register. *)
      let over=match List.assoc_opt s.reg !widths_now with Some w -> Z.gt extent w | None -> false in
      if Z.sign lo<0 || over then fail line "REGISTER_BOUNDS" (s.reg^" operand exceeds program register bound")))ranges;
    ranges in
  Vm_progress.iter (match nodes with (n:node)::_ -> Printf.sprintf "@%d" n.line | [] -> "@") ~line:(fun (n:node) -> n.line) (fun (node:node)->
    incr statements;
    incr seen_nodes;
    if !seen_nodes>structure_limit then
      raise (limit_passed "STRUCTURE_LIMIT" node.line (Printf.sprintf "more than %d distinct summary nodes" structure_limit));
    diag_line:=node.line;
    if !seen_nodes land 1023=0 then (!diag_tick (); Vm_progress.phase := ""; Vm_progress.tick ());
    if !seen_nodes land 1023=0 then (match time_limit with
      | Some l when Sys.time () > l -> raise (limit_passed "TIME_LIMIT" node.line (Printf.sprintf "more than %.0f cpu seconds" l))
      | _ -> ());
    if !seen_nodes mod 5000000=0 && Sys.getenv_opt "FORMALRV_VM_PROGRESS"=Some "1" then
      Printf.eprintf "PROGRESS nodes=%d line=%d cpu=%.1f partitions=%d walks=%d reuses=%d
%!" !seen_nodes node.line (Sys.time ())
        (Hashtbl.fold (fun _ n a->a+n) diag_partitions 0)
        (Hashtbl.fold (fun k n a->if String.length k>7 && String.sub k 0 7="reused " then a else a+n) diag_walks 0)
        (Hashtbl.fold (fun k n a->if String.length k>7 && String.sub k 0 7="reused " then a+n else a) diag_walks 0);
    let line=node.line and text=node.text in
    if text="skip" && node.children=[] then ()
    else if starts "case " text && ends ":" text then (
      structured:=true;
      let sel_text=trim(sub text 5 (String.length text-1)) in
      let arms=List.map (fun (arm:node) ->
          if not (ends ":" arm.text) || arm.children=[] then fail arm.line "CASE" "an arm is `N:` with a body";
          natural_z arm.line (trim (sub arm.text 0 (String.length arm.text-1))), arm) node.children in
      if arms=[] then fail line "CASE" "a case needs an arm";
      if List.length (List.sort_uniq Z.compare (List.map fst arms))<>List.length arms then fail line "CASE" "duplicate arm label";
      (* Record case (draft, awaiting the owner's approval): `case record b0, b1, ...:`
         selects on the run-time value v = sum over i of parity(b_i)·2^i of its record bands.  Exactly one arm
         runs per point, the one labelled v, or none when no arm is: the arms are exclusive alternatives,
         joined as a bounded-table case joins them (one window, the largest arm's footprint at each instant,
         every record an arm writes counted as written after the case).  The selector's bands are read as a
         guard reads its bands: from the case's start until its first operation decides it, decoded and
         complete there, and, with the frame table, after every earlier table update.  A label must be a
         value the bands can take (below 2^k); a case with one arm is a guard, and is refused here. *)
      let record_sel=record_case_on && starts "record " sel_text in
      let record_text=if record_sel then trim (sub sel_text 7 (String.length sel_text)) else "" in
      let record_sites=if record_sel then sites line ~records:true record_text else [] in
      let record_bits=if record_sel then List.length (operand_list record_text) else 0 in
      if record_sel then (
        if record_bits=0 || record_bits>16 then fail line "CASE" "a record case reads 1 to 16 bands";
        if List.length arms<2 then fail line "CASE" "a record case needs two arms; one arm is a guard";
        List.iter (fun (l,(arm:node)) -> if Z.geq l (Z.shift_left Z.one record_bits) then
          fail arm.line "CASE" "a record case's label is a value of its bands, below 2^k") arms);
      (* A selector that a residue class reads at two values, one on each side of a trip
         (`case 1 - (1 - m)`: the first trip against the rest), is constant on the class's trips on
         each side: the loop is cut there (one cut, an exact partition) rather than both arms charged
         at every trip of the class. *)
      let constant_apart v pivot = match List.assoc_opt v bounds, Hashtbl.find_opt residue_info v with
        | Some (l,h), Some (mv,rho,_) when l<pivot && pivot<=h ->
          let mv=Z.to_int mv and rho=Z.to_int rho in
          let side lo hi =
            let lo=lo+(((rho-lo) mod mv)+mv) mod mv and hi=hi-(((hi-rho) mod mv)+mv) mod mv in
            let side_bounds=(v,(lo,hi))::List.remove_assoc v bounds in
            lo>hi || (try let a=value line env side_bounds sel_text in
                        (* one value on the side: every index it names has one point there *)
                        List.for_all (fun (x,_) -> match List.assoc_opt x side_bounds with
                          | Some (l,h) -> l=h | None -> false) a.terms
                      with Error _ | Split_loop _ | Residue_split _ | Not_found | Param_refusal _ -> false) in
          side l (pivot-1) && side pivot h
        | _ -> false in
      match (if record_sel then None else try Some (constant_z line "case selector" (value line env bounds sel_text))
             with
             | Split_loop (v,pivot) as request when constant_apart v pivot ->
               diag_bump diag_partitions (Printf.sprintf "case-class-split line %d" line); raise request
             | Error("NONUNIFORM_LOOP",_,_) | Split_loop _ -> None) with
      | Some v -> (match List.assoc_opt v arms with Some arm -> walk_nodes env bounds arm.children | None -> ())
      | None ->
        (* Exclusive alternatives: one arm runs per point of the region. *)
        (* Bounded case (owner decision 2026-10-08): a selector that reads a table known only by
           its bounds has no exact value; every arm whose label lies in the selector's interval is
           charged, as alternatives (a sound over-approximation). *)
        (* The same for an abstract classical argument (owner decision 2026-10-12, textbook Shor's
           constants: "every bit of every constant charged as set" is the figure wanted). A callee
           that was handed a value by its interval only (`cst*2^w % N` under a loop over w) and
           selects on it (`case 1 - (1 - cst)`: is the constant 0; `case (cst/2^i) % 2`: is a bit
           set) has no exact selector, and no loop inside the callee owns the symbol, so no
           partition can give one: the walk refused, and the caller fell back to one exact walk
           per trip of its loop. Where the selector cannot be evaluated and every symbol in it is
           such an argument, the arms whose labels lie in the selector's interval are charged as
           alternatives, as for a bounded table. An upper bound over every value the argument can
           have; the summary may not name the symbol afterwards (the guard on abstracted calls).
           The refusal is caught whatever its reason (also a table read at a varying index inside
           such a selector): nothing of the failed evaluation is used, the arms come from the
           interval alone. The bound is of resources; a record that one arm writes counts as
           written after the `case`, as in the program whose constants have every bit set.
           FORMALRV_VM_NO_ABSTRACT_CASE=1: refused as before. *)
        table_blocked:=None;
        let sel_e=expression line (if record_sel then "0" else sel_text) in
        let abstract_selector () = abstract_case_on &&
          (let symbols=List.concat_map (fun v -> match lookup_var env v with
               | Some (a:affine) -> List.map fst a.terms | None -> []) (expr_free [] [] sel_e) in
           (* an argument handed over by its interval only. Not the symbol of a lifted formal (an
              affine form in loop indices; the summary may name it) and not Rule E's symbol of a
              table argument (when its call is declined the loop is cut to exact values): there
              the refusal stands as before *)
           let plain v = starts abstract_prefix v && find v ".lift."=None && find v ".table."=None in
           symbols<>[] && List.for_all plain symbols) in
        let sel_opt=if record_sel then None else try Some (seval line env bounds sel_e)
          with Error("NONUNIFORM_LOOP",_,_) when (match !table_blocked with Some (_,true) -> true | _ -> false)
                                                 || (abstract_selector ()
                                                     && (diag_bump diag_partitions (Printf.sprintf "abstract-case line %d" line); true)) -> None in
        let always=ref false in
        (* whether a run may select no arm at all, so that nothing of the case runs *)
        let may_miss=ref true in
        let labels=List.map fst arms in
        let arms=match sel_opt with
          | None ->
            (* an interval the evaluator cannot give (it refuses, or has no rule for the form: a sum)
               charges every arm *)
            (match (if record_sel then Some (Z.zero, Z.pred (Z.shift_left Z.one record_bits))
                    else try Some (range_eval_z line env bounds (expression line sel_text))
                    with Error _ | Match_failure _ -> None) with
             | Some (lo,hi) ->
               always:=Z.equal lo hi;
               may_miss:=Z.gt (Z.sub hi lo) (Z.of_int 4096)
                 || (let rec gap x=Z.leq x hi && (not (List.exists (Z.equal x) labels) || gap (Z.succ x)) in gap lo);
               List.filter (fun (l,_) -> Z.leq lo l && Z.leq l hi) arms
             | None -> arms)
          | Some sel ->
        (* Only arms whose label the selector takes somewhere in the region are charged. *)
          let taken=ref [] in
          match (try for_all_points line bounds [sel] (fun point ->
                   let x=Symsum.eval (fun v -> List.assoc v point) sel in
                   if not (List.exists (Q.equal x) !taken) then taken:=x :: !taken; true)
                 with Symsum.Unsupported _ | Not_found -> None) with
          | Some true ->
            may_miss:=List.exists (fun x -> not (List.exists (fun l -> Q.equal (Q.of_bigint l) x) labels)) !taken;
            List.filter (fun (l,_) -> List.exists (Q.equal (Q.of_bigint l)) !taken) arms
          | _ -> arms in
        (* An arm walked in place below must close its own storage, as alternatives and guards must
           (CASE_RETURNS_STORAGE, GUARD_RETURNS_STORAGE): when the arm may not run, an arm that
           releases or consumes the enclosing frame's storage, or keeps storage of its own, is not
           bounded by the alternative that runs nothing. The arm is walked once as a closed frame for
           this check only. *)
        let closes_own_storage (arm:node) =
          let s=(frame_base_in:=current_base (); walk stack env bounds arm.children) in
          if s.retained<>0 || s.ports.returned<>[] || s.ports.consumed<>[] then
            fail line "CASE_RETURNS_STORAGE" "a case arm transfers storage; arms must close their own allocations" in
        (match sel_opt, arms with
         | None, [(_,(arm:node))] when not record_sel ->
           (* Bounded case with one reachable arm: the arm is walked as taken, like a guard. The
              alternative runs nothing, which adds no use, so this is the sound upper bound and keeps
              the arm's exact timing. *)
           if not !always then closes_own_storage arm;
           if not !always then (incr optional; incr arm_serial; arms_in:= !arm_serial:: !arms_in);
           Fun.protect ~finally:(fun () -> if not !always then (decr optional; arms_in:=List.tl !arms_in))
             (fun () -> walk_nodes env bounds arm.children)
         | _ when not record_sel && (sel_opt=None || List.length nodes>1)
                  && (match List.partition (fun (_,(a:node)) -> is_skip_arm a) arms with
                      | _::_, [_] -> true | _ -> false) ->
           (* Skip-arm case (owner decision 2026-10-09): every reachable arm but one is a bare `skip`.
              A `skip` runs nothing, so the one arm with a body, walked as taken and in place, bounds
              every alternative at every instant, as in the one-arm case above. Closing it into a frame
              instead reserves its peak over its whole span (Gidney2025's guarded fan-out blocks).
              Not for a case that is its frame's only statement and whose selector has an exact value
              per point: an enclosing step loop then checks each trip against the arm it selects
              (`select`, below), which an arm walked in place would lose. *)
           let (_,(arm:node))=List.find (fun (_,(a:node)) -> not (is_skip_arm a)) arms in
           closes_own_storage arm;
           incr optional; incr arm_serial; arms_in:= !arm_serial:: !arms_in;
           Fun.protect ~finally:(fun () -> decr optional; arms_in:=List.tl !arms_in) (fun () -> walk_nodes env bounds arm.children)
         | _ ->
        if arms<>[] then begin
        (* An arm's memo key, without walking it: nothing when the arm is not kept (see the arm memo).
           The keys of all the arms are taken before any arm is walked; an arm's walk is a closed
           frame and leaves this frame's bindings, base, pins and modes as they were. *)
        let base=current_base () in
        let arm_key (arm:node) =
          if not arm_memo_on || base<>None || !cm_root_next || stack=[] || !pins<>[] then None else
          match names_of_arm arm with
          | None -> None
          | Some names ->
            (* The walk's own lookup: a binding of this frame (a loop binder, a class symbol, a
               single trip's number, a shared expression) comes before a formal or a global of the
               same name, so it is the binding's value that the key holds. *)
            let values=List.filter_map (fun n -> Option.map (fun v -> n,v) (lookup_var env n)) names in
            if List.exists (fun (_,(a:affine)) -> List.exists (fun (v,_) -> not (is_param v)) a.terms) values then None else
            Some (arm.line,values,
              (List.length stack, !speculation>0, !validate_resources, !collect_violations, !exact_footprints)) in
        let keyed=List.map (fun (label,(arm:node)) -> label,arm,arm_key arm) arms in
        let arm_walk (arm:node) key =
          let plain () = frame_base_in:=base; walk stack env bounds arm.children in
          match key with
          | None -> plain ()
          | Some key ->
            (match gen_find arm_memo arm_memo_old key with
             | Some s ->
               (* as a walk does on entering the frame: the inherited base is read and cleared *)
               frame_base_in:=None;
               if arm_memo_check && not (memo_same (plain ()) s) then
                 memo_check_failed arm.line "the kept summary of this arm differs from its walk";
               diag_bump diag_walks "arm reused"; s
             | None -> let s=plain () in gen_add arm_memo arm_memo_old key s; s) in
        let walk_arms () =
          let arms=List.map (fun (label,(arm:node),key) -> label, arm_walk arm key) keyed in
          List.iter (fun (_,s) -> if s.retained<>0 || s.ports.returned<>[] || s.ports.consumed<>[] then
            fail line "CASE_RETURNS_STORAGE" "a case arm transfers storage; arms must close their own allocations") arms;
          arms in
        let joined arms =
        let ss=List.map snd arms in
        (* rule U1: an arm whose exact selector reads one loop index runs on the trips where it takes
           the arm's label: its write pieces are tagged with them. An arm whose selector varies
           otherwise (more symbols, no bounds, 4,096 values or more, a form not evaluated or not
           exact) runs on trips not listed: its pieces are tagged with the symbols the selector
           reads, and a loop over one of them takes their meets as not exact. *)
        (* the selector's value on each trip, once for all arms: the trips of each label *)
        let by_label=lazy (match sel_opt with
          | Some sel -> (match poly_symbols [] sel with
            | [] -> `Constant
            | [v] -> (match List.assoc_opt v bounds with
              | Some (lo,hi) when hi>=lo && hi-lo<4096 ->
                (try
                  let t=Hashtbl.create 16 in
                  for x=hi downto lo do
                    let q=Symsum.eval (fun u->if u=v then Z.of_int x else raise Not_found) sel in
                    Hashtbl.replace t q (x::Option.value ~default:[] (Hashtbl.find_opt t q))
                  done;
                  `Trips (v,t)
                 with Symsum.Unsupported _ | Not_found -> `Unknown (Some [v]))
              | _ -> `Unknown (Some [v]))
            | l -> `Unknown (Some l)
            | exception (Time_limit _ as e) -> raise e
            | exception _ -> `Unknown None)
          | None -> `Unknown None) in
        let arm_trips label (p:pf_ports)=if p.gw=[] then p else
          match Lazy.force by_label with
          | `Constant -> p
          | `Trips (v,t) -> {p with gw=List.map (pf_retag (Trips (v,Option.value ~default:[] (Hashtbl.find_opt t (Q.of_bigint label)),0))) p.gw}
          | `Unknown syms -> {p with gw=List.map (pf_retag (Unknown syms)) p.gw} in
        (* The join's span is that of the arms that do something.  An arm with no operation,
           call or loop holds nothing and takes no time; a `skip` arm walks to a summary at the
           frame's time 0, and taken with the others it put the join's start there, so a loop
           whose body is such a case was charged from its frame's base and abutting trips were
           counted as overlapping (Jacinto2026's flat phase lookup: trips exactly one period
           long, charged as two at once).  When every arm is empty the span is theirs, as
           before; an empty arm's own span is 0. *)
        let idle (s:summary)=Z.equal s.start s.finish && s.peak=0 && Z.equal s.ops Z.zero
          && Z.equal s.calls Z.zero && Z.equal s.loops Z.zero in
        let spanning=match List.filter (fun s -> not (idle s)) ss with [] -> ss | l -> l in
        let start=List.fold_left (fun a s -> Z.min a s.start) (List.hd spanning).start spanning
        and finish=List.fold_left (fun a s -> Z.max a s.finish) (List.hd spanning).finish spanning in
        let zmax f=List.fold_left (fun a s -> Z.max a (f s)) Z.zero ss in
        (* Review fix B: the arms' port times are on the frame clock; [absorb] adds [start]. *)
        let rel x=Z.sub x start in
        let merge f=List.concat_map f ss in
        let ports={borrowed=merge_sites line (merge (fun s->s.ports.borrowed));returned=[];consumed=[];
          private_names=merge_sites line (merge (fun s->s.ports.private_names));
          windows=same_windows_once (merge (fun s->List.map (fun (x,f,l)->(x,rel f,rel l)) s.ports.windows));unwindowed=merge_sites line (merge (fun s->s.ports.unwindowed));
          rreads=merge (fun s->List.map (fun (x,(a,b))->(x,(rel a,rel b))) s.ports.rreads);rraw=merge (fun s->List.map (fun (x,(a,b))->(x,(rel a,rel b))) s.ports.rraw);
          rwrites=merge (fun s->List.map (fun (x,a)->(x,rel a)) s.ports.rwrites);rdecodes=merge (fun s->List.map (fun (x,a)->(x,rel a)) s.ports.rdecodes);
          fw=fw_compact (merge (fun s->List.map (fun (a,b)->(rel a,rel b)) s.ports.fw));
          pf=pf_join ~case:true (List.map (fun (label,(s:summary))->(arm_trips label (pf_map Fun.id rel s.ports.pf),List.map (fun (x,a)->(x,rel a)) s.ports.rwrites)) arms)} in
        let spans=List.map (fun (label,s) -> label,
          (if idle s && spanning!=ss then Symsum.of_z Z.zero else
           match s.exact with Some w->Symsum.add (Symsum.of_z (Z.sub s.start start)) w
           | None->Symsum.of_z (Z.sub s.finish start))) arms in
        let combined=cm_alternatives line ss {(List.hd ss) with start;finish;
          (* the latest of the arms' first operations; an arm with none may run nothing first *)
          first_off=if !may_miss then None else List.fold_left (fun acc (s:summary)->match acc,s.first_off with
              | Some a,Some o -> Some (Z.max a (Z.add (Z.sub s.start start) o))
              | _ -> None) (Some Z.zero) ss;
          (* design T: one arm runs; the join holds at most the largest of the arms' tails at each
             age, read from the join's start (never the first arm's field) *)
          tail=tail_join start (List.map (fun (s:summary)->s.tail) ss);
          peak=List.fold_left (fun a s -> max a s.peak) 0 ss;
          minimum=List.fold_left (fun a s -> min a s.minimum) 0 ss;retained=0;
          services=Array.init (Array.length (List.hd ss).services) (fun i -> List.fold_left (fun a s -> max a s.services.(i)) 0 ss);
          ops=zmax (fun s->s.ops);bvol=zmax (fun s->s.bvol);qvol=zmax (fun s->s.qvol);qbvol=zmax (fun s->s.qbvol);opc=Array.init nopc (fun i->zmax (fun s->s.opc.(i)));calls=zmax (fun s->s.calls);loops=zmax (fun s->s.loops);compressed=true;
          ports;obligations=merge (fun s->s.obligations);
          reach=List.fold_left (fun a (s:summary) -> reach_union a s.reach) 0 ss;exact=None;select=None;
          envelope=envelope_max (List.map (fun s->s.envelope) ss);
          (* absorbed at [start]: the arms' windows relative to it *)
          busy=busy_rel start (busy_hull (List.map (fun s->s.busy) ss))} in
        start,finish,spans,combined in
        (* The joined summary is a function of the arms' summaries alone. When every arm has a memo
           key, the keys name those summaries, and the join is kept under them: it is looked up
           before any arm is touched, so a kept join costs no arm walk even when the arm memo has
           let the arms themselves go. A `case` one of whose arms transfers storage is refused
           before its join is kept. The join also tags the arms' writes with the trips of the
           selector's symbol (rule U1), which its bounds give: they are in the key. *)
        let start,finish,spans,combined =
          if not case_join_on || List.exists (fun (_,_,k) -> k=None) keyed then joined (walk_arms ()) else (
            let sel_bounds=match sel_opt with
              | Some sel -> (try List.map (fun v->(v,List.assoc_opt v bounds)) (poly_symbols [] sel) with _ -> [])
              | None -> [] in
            let keys=List.map (fun (_,_,k) -> Option.get k) keyed in
            let keys=(keys,sel_bounds) in
            let key=List.fold_left (fun h k -> h*31+Hashtbl.hash k) (line*2+(if !may_miss then 1 else 0)+Hashtbl.hash (snd keys)) (fst keys),keys in
            match case_find key with
            | Some ((start,finish,spans,combined) as r) ->
              frame_base_in:=None;
              if arm_memo_check then (
                let start',finish',spans',combined'=joined (walk_arms ()) in
                if not (Z.equal start start' && Z.equal finish finish' && memo_same combined combined'
                        && (try compare spans spans'=0 with Invalid_argument _ -> false)) then
                  memo_check_failed line "the kept join of these arms differs from their join");
              diag_bump diag_walks "case join reused"; r
            | None -> let r=joined (walk_arms ()) in case_add key r; r) in
        only_case:=(match sel_opt with Some sel -> Some (sel, spans) | None -> None);
        (* the selector's bits stay live until the arms decide, as a guard's do (classical memory) *)
        if record_sel && !cm_on then (
          let decided=match combined.first_off with Some off->Z.add start off | None->finish in
          List.iter (fun s->cacc:=(decided,4,s,decided):: !cacc) record_sites);
        if record_sel && !validate_resources then (
          (* the selector's bands, read as a guard's: the arms' frame is the next owner *)
          incr absorb_owner;let o= !absorb_owner in
          if !arms_in<>[] then (Hashtbl.replace pfctx o !arms_in; Hashtbl.replace pfctx (o+1) !arms_in);
          Hashtbl.replace pfstmt o (true,record_text);
          let decided=match combined.first_off with Some off->Z.add start off | None->finish in
          List.iter(fun s->recs:={rtime=start;rlast=decided;rissue=start;rowner=o;rrank=o;rkind=0;rsite=s;rline=line;rslack=slack_now ()}::!recs)record_sites;
          if !frame_table_on then
            recs:={rtime=start;rlast=decided;rissue=start;rowner=o+1;rrank=o+1;rkind=0;rsite=frame_cell;rline=line;rslack=slack_now ()}::!recs);
        absorb line start (Z.sub finish start) combined;
        (match combined.first_off with Some off -> note_first (Z.add start off) | None -> ())
        end))
    else if starts "when " text && ends ":" text then (
      structured:=true;
      (* `when ¬b, ...:` runs its body when every band's parity is 0. It reads the same records
         and is reserved all-taken like `when b, ...:`; no record value is evaluated, so only
         the spelling is checked: every band negated, or none. *)
      let guard_text=
        let t=trim (sub text 5 (String.length text-1)) and neg="\xc2\xac" in
        let parts=operand_list t in
        if not (List.exists (starts neg) parts) then t
        else if List.for_all (starts neg) parts then
          String.concat ", " (List.map (fun p->trim (sub p (String.length neg) (String.length p))) parts)
        else fail line "GUARD" "a negated guard negates every band" in
      let guard_sites=sites line ~records:true guard_text in
      if node.children=[] then fail line "GUARD" "guard requires a body";
      let child=(frame_base_in:=current_base (); walk stack env bounds node.children) in
      (* A body that runs nothing (`skip`) has no time on this frame's clock: its summary starts and ends
         at 0, the empty frame's default. Nothing depends on the choice, so the guard reads nothing and
         is not absorbed (a read laid at 0 would be checked against every earlier write). *)
      if Z.equal child.start child.finish && Z.sign child.ops=0 && child.peak=0 && child.retained=0
         && child.ports.windows=[] && child.ports.unwindowed=[] && child.ports.borrowed=[] && child.ports.rwrites=[]
         && child.ports.rreads=[] && child.ports.rraw=[] && child.ports.rdecodes=[] && child.ports.fw=[]
         && Array.for_all ((=) 0) child.services then () else (
      if !cm_on then List.iter (fun s->cacc:=(child.start,4,s,child.start):: !cacc) guard_sites;
      if !validate_resources then (incr absorb_owner;let o= !absorb_owner in
        if !arms_in<>[] then (Hashtbl.replace pfctx o !arms_in; Hashtbl.replace pfctx (o+1) !arms_in);
        if guard_sites<>[] then Hashtbl.replace pfstmt o (true,guard_text);
        (* The guard is decided by the first operation its body runs.  A body that starts with a choice runs
           that operation as late as the latest of its choices. *)
        let decided=match child.first_off with Some off->Z.add child.start off | None->child.finish in
        List.iter(fun s->recs:={rtime=child.start;rlast=decided;rissue=child.start;rowner=o;rrank=o;rkind=0;rsite=s;rline=line;rslack=slack_now ()}::!recs)guard_sites;
        (* Rule 1: a guard reads the table.  With the owner [absorb_timed] gives its body just below: an
           update in the guard's own body comes after the choice to run it. *)
        if !frame_table_on then
          recs:={rtime=child.start;rlast=decided;rissue=child.start;rowner=o+1;rrank=o+1;rkind=0;rsite=frame_cell;rline=line;rslack=slack_now ()}::!recs);
      if child.retained<>0 || child.ports.returned<>[] || child.ports.consumed<>[] then
        fail line "GUARD_RETURNS_STORAGE" "a conditional storage transfer needs an explicit branch contract, even when net storage is zero";
      (* Either execute this closed region or skip it. Reserve its entire envelope
         for the all-taken upper bound; no record value is guessed. Rule 4: a guard on one band, the
         parity of its bits, is skipped with probability 1/2 when every bit lies in a uniform band (the
         parity of independent fair coins is one), which saves its span where it is a cut. *)
      (* a guard's bits are a coin only where they are surely written before it reads them: by a statement
         of this frame that no skippable arm encloses, complete by the guard's start, and by no child of
         the frame (a guarded or called writer may not run, or may write again) *)
      let written (g:site)=List.exists (fun (w,t) -> Z.leq t child.start && (try contains_site line bounds w g with _ -> false)) !stmt_writes
        && List.for_all (fun (w:site) -> w.reg<>g.reg || (try disjoint_sites_refined line bounds w g with _ -> false)) !child_writes in
      let credit=if !reactive_uniform=[] || !reactive_off then [] else
        match guard_sites with
        | [g] when Z.sign g.count>0 && g.top=None && child.exact=None && written g -> [g,Z.sub child.finish child.start,Z.one,Z.zero]
        | _ -> [] in
      absorb_timed ~credit line child.start (Z.sub child.finish child.start)
        {child with cexp=List.map (fun (x,k)->(x,k land 4)) child.cexp;ctail=Z.sub child.ctail child.start;busy=busy_rel child.start child.busy;tail=Option.map (tail_shift child.start) child.tail;ports={child.ports with windows=List.map(fun (s,f,l)->(s,Z.sub f child.start,Z.sub l child.start))child.ports.windows;
          rreads=List.map(fun (s,(x,y))->(s,(Z.sub x child.start,Z.sub y child.start)))child.ports.rreads;rraw=List.map(fun (s,(x,y))->(s,(Z.sub x child.start,Z.sub y child.start)))child.ports.rraw;
          rwrites=List.map(fun (s,x)->(s,Z.sub x child.start))child.ports.rwrites;rdecodes=List.map(fun (s,x)->(s,Z.sub x child.start))child.ports.rdecodes;
          fw=List.map(fun (a,b)->(Z.sub a child.start,Z.sub b child.start))child.ports.fw;
          pf=pf_conditional (pf_map Fun.id (fun x->Z.sub x child.start) child.ports.pf)
               (List.map(fun (s,x)->(s,Z.sub x child.start))child.ports.rwrites)}}))
    else if starts "for " text && ends ":" text && find text " every "<>None && find text " step "=None
         && (if !every_read_plain=line then (every_read_plain:=0; false) else every_as_step line env bounds text) then (
      (* An `every` loop whose trip count moves with an enclosing step loop cannot be split:
         it is summed as `step P`, whose horizon bounds the `every` horizon from above. *)
      decr statements;
      let restore=snapshot () and saved_actions= !actions in
      (try walk_nodes env bounds [{node with text=replace " every " " step " text}]
       with Error("STEP_FIT",_,at) when at=line && not every_step_only ->
         (* This loop's own trips do not fit one after another (an `every 0 ns` loop, whose trips
            all start together; the step handler reports its own misfit at the loop's line, and a
            misfit of a loop inside the body is not answered here), so the step form says nothing
            about this loop and it is read as the `every` loop it is, by the rules every `every`
            loop goes through: a trip count that is a number over the region (the affine
            evaluator finds one where a quotient is constant on the region, which the polynomial
            form that decided "moves with a step loop" keeps symbolic); a count that is 0 or 1
            over the region, charged as one trip that may run (an upper bound: the region is not
            cut); a bounded table's charge; and otherwise a request to the loops whose indices
            the count reads to partition. Nothing of the abandoned attempt is kept; a refusal of
            the plain reading stands. Before this, the STEP_FIT was the verdict.
            FORMALRV_VM_EVERY_STEP_ONLY=1: as before. *)
         restore (); actions:=saved_actions;
         diag_bump diag_partitions (Printf.sprintf "every-read-plain line %d" line);
         every_read_plain:=line;
         Fun.protect ~finally:(fun () -> if !every_read_plain=line then every_read_plain:=0)
           (fun () -> walk_nodes env bounds [node])))
    else if starts "for " text && ends ":" text && find text " step "<>None && find text " every "=None
         && (match step_header line text with
             | Some (_,_,_,_,lo_e,hi_e,step_e) ->
               bounded_reads [] lo_e=[] && (bounded_reads [] hi_e<>[] || bounded_reads [] step_e<>[])
             | None -> false) then (
      (* A step loop that reads a universally bounded table in its trip count or its step
         (docs/design/VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md). The step is charged at the upper end of
         its interval, and only after every trip is shown to fit its own step: the smallest parts of
         the step that read the table and take at most 64 values are pinned in turn, and the body is
         walked under each value, so the arms a value selects are checked against the step it gives.
         The loop is then an `every` loop with that period, where a table trip count is charged. *)
      decr statements;
      let lo_text,binder,hi_text,step_text,lo_e,hi_e,step_e=Option.get (step_header line text) in
      let trip_reads=bounded_reads [] hi_e and step_reads=bounded_reads [] step_e in
      let range e=try
          if bounded_reads [] e<>[] then range_eval_z line env bounds e
          else let l,h=sinterval line bounds (seval line env bounds e) in q_ceil l,q_floor h
        with Match_failure _ -> fail line "NONUNIFORM_LOOP" "no interval rule for a loop bound" in
      let lmin,lmax=range lo_e and hlo,hmax=range hi_e in
      let step_range=if step_reads=[] || Z.leq hmax lmin then None else (
        incr serial;
        let symbol="loop#"^string_of_int !serial in
        let inner=(symbol,(zint line "loop bound" lmin,zint line "loop bound" (Z.pred hmax)))::bounds in
        let index={c=Z.zero;terms=[symbol,Z.one]} in
        (* [symbol] exists only while the step is examined: the loop itself is walked afterwards
           under its own symbol. An obligation deferred meanwhile (a bounded-table read of the
           step at an index that holds a parameter) may mention [symbol], which no loop would
           ever take the hull over; the summary would then carry an index nobody binds. Such
           obligations are collected apart and joined to the frame's at the hull over the
           symbol's whole range [lmin, hmax - 1], the rule every loop applies to its body's
           obligations ([hull_obligations]) and the range the non-parametric read checks at once. *)
        let examined : obligation_table=Hashtbl.create 8 and frame_sink= !obligation_sink in
        obligation_sink:=examined;
        let examined_range=Fun.protect ~finally:(fun () -> obligation_sink:=frame_sink) (fun () ->
        (* Parts of [e] that read the table, each taking at most 64 values, chosen for the fewest
           combinations (a whole part over its pieces on a tie); None when a table value with a
           wider interval reaches [e] through no such part. *)
        let rec parts e =
          if bounded_reads [] e=[] then Some ([],1) else
          let own=match (try Some (range_eval_z line env inner e)
                         with Error("NONUNIFORM_LOOP",_,_) | Match_failure _ -> None) with
            | Some (l,h) when Z.leq (Z.sub h l) (Z.of_int 63) -> Some ([e,(l,h)],Z.to_int (Z.sub h l)+1)
            | _ -> None in
          let below=match e with
            | Bin (_,a,b) -> (match parts a,parts b with Some (x,n),Some (y,m) -> Some (x @ y,min 65 (n*m)) | _ -> None)
            | _ -> None in
          match own,below with
          | Some (_,n),Some (_,m) when m<n -> below
          | None,_ -> below
          | _ -> own in
        let selected=match with_binding binder index (fun () -> parts step_e) with
          | Some (l,_) -> List.fold_left (fun acc (e,r) -> if List.mem_assoc e acc then acc else (e,r)::acc) [] l
          | None -> fail line "NONUNIFORM_LOOP" ("a loop step reads universally bounded table "^String.concat ", " step_reads
              ^" through a quantity with more than 64 values; no trip's fit to its own step can be checked") in
        let choices=List.fold_left (fun acc (e,(l,h)) ->
            if List.length acc*(Z.to_int (Z.sub h l)+1)>64 then fail line "NONUNIFORM_LOOP"
              "a bounded-table step takes more than 64 combinations of values; no trip's fit to its own step can be checked";
            List.concat_map (fun a -> List.init (Z.to_int (Z.sub h l)+1) (fun k -> (e,Z.add l (Z.of_int k))::a)) acc)
          [[]] selected in
        let smin=ref None and smax=ref Z.zero in
        (* The events of every trip, from its origin: a trip ends before the next trip's first event whatever
           the table's values, when the widest extent fits the shortest step. A choice whose trip runs no
           operation (a count read from the same pinned value is 0) has no events and needs no room: it
           is left out of the extent and of the shortest step it is compared with ([sfit]). Between two
           trips that run something lies at least the earlier one's own step, which is at least [sfit],
           since steps are naturals. [smin] stays the shortest of all: it bounds how early a later trip
           really starts. *)
        let ext_lo=ref None and ext_hi=ref Z.zero and sfit=ref None in
        let no_events (c:summary)=Z.sign c.ops=0 && c.peak=0 && c.retained=0 && Array.for_all ((=) 0) c.services
          && c.ports.borrowed=[] && c.ports.windows=[] && c.ports.unwindowed=[] && c.ports.private_names=[]
          && c.ports.rreads=[] && c.ports.rraw=[] && c.ports.rwrites=[] && c.ports.rdecodes=[] && c.ports.fw=[] in
        (* One trip at one choice of values: its body must end within the step those values give. *)
        let fit bounds' values =
          let saved= !pins in
          pins:=values @ saved;
          Fun.protect ~finally:(fun () -> pins:=saved) (fun () ->
            let child=(frame_base_in:=current_base (); walk stack env bounds' node.children) in
            let runs=not (no_events child) in
            if runs then (
              let lo=Z.sub child.start (slack_now ()) in
              ext_lo:=Some (match !ext_lo with Some x -> Z.min x lo | None -> lo);
              ext_hi:=Z.max !ext_hi child.finish);
            let s_p=seval line env bounds' step_e in
            let shown ()=String.concat ", " (List.map (fun (_,z)->Z.to_string z) values) in
            (match child.exact, child.select with
             | None, Some (sel, spans) ->
               if not (case_fit line bounds' sel spans s_p) then fail line "STEP_FIT"
                 ("a trip's own step may be shorter than the case arm it selects (table-derived step parts "^shown ()^")")
             | _ ->
               let width_p=match child.exact with Some w->w | None->Symsum.of_z (Z.sub child.finish child.start) in
               let slack=Symsum.sub s_p width_p in
               let slack_lo,_=sinterval line bounds' slack in
               if Q.sign slack_lo<0 && not (domain_nonnegative line bounds' slack) then fail line "STEP_FIT"
                 (Printf.sprintf "a trip may run longer than its own step (slack down to %s ns; table-derived step parts %s)"
                   (Q.to_string slack_lo) (shown ())));
            let l,h=sinterval line bounds' s_p in
            smin:=Some (match !smin with Some x -> Z.min x (q_ceil l) | None -> q_ceil l);
            if runs then sfit:=Some (match !sfit with Some x -> Z.min x (q_ceil l) | None -> q_ceil l);
            smax:=Z.max !smax (q_ceil h)) in
        (try with_binding binder index (fun () -> List.iter (fit inner) choices) with
         | (Error("NONUNIFORM_LOOP",_,_) | Split_loop _) as original ->
           (match original with Split_loop (v,_) when v<>symbol -> raise original | _ -> ());
           (* Trip by trip, at each index's exact value (the address fallback). *)
           if Z.gt (Z.sub hmax lmin) (Z.of_int 4096) then raise original;
           diag_bump diag_partitions (Printf.sprintf "bounded-step-trips line %d" line);
           smin:=None; smax:=Z.zero;
           let v=ref lmin in
           while Z.lt !v hmax do
             with_binding binder (scalar_z !v) (fun () -> List.iter (fit bounds) choices); v:=Z.succ !v
           done);
        let shortest=Option.value ~default:Z.zero !smin in
        (match !ext_lo,!sfit with
         | Some lo,Some fit when Z.gt (Z.sub !ext_hi lo) fit -> fail line "STEP_FIT"
             (Printf.sprintf "a trip's events span %s ns, more than the shortest step %s ns the table allows a trip that runs: trips may overlap"
                (Z.to_string (Z.sub !ext_hi lo)) (Z.to_string fit))
         | _ -> ());
        Some (shortest, !smax)) in
        let last=Z.pred hmax in
        List.iter (fun ((reg,(base:affine),n) as o) ->
          obligation_add frame_sink (match List.assoc_opt symbol base.terms with
            | None -> o
            | Some k ->
              (reg,{c=Z.add base.c (Z.mul k (if Z.sign k>=0 then lmin else last));terms=List.remove_assoc symbol base.terms},
               Z.add n (Z.mul (Z.abs k) (Z.sub last lmin))))) (obligation_list examined);
        examined_range) in
      let step_text=match step_range with Some (_,h) -> Z.to_string h | None when step_reads<>[] -> "0" | None -> step_text in
      if not (expr_mentions binder (expression line step_text)) then (
        (match step_range with Some (l,_) -> Hashtbl.replace charged_period_lines line l | None -> ());
        walk_nodes env bounds [{node with text=Printf.sprintf "for %s <= %s < %s every %s ns:" lo_text binder hi_text step_text}])
      else (
        (* The step still reads the index, not the table: the trip count is charged here. *)
        Hashtbl.replace envelope_trip_lines line ();
        (match step_range with Some (l,_) -> Hashtbl.replace charged_period_lines line l | None -> ());
        walk_nodes env bounds [{node with text=Printf.sprintf "for %s <= %s < %s step %s ns:" lo_text binder (Z.to_string hmax) step_text}];
        if Z.gt hmax lmin then charge line "loop trip count" trip_reads (Z.max Z.zero (Z.sub hlo lmax)) (Z.sub hmax lmin));
      (match step_range with Some (l,h) -> charge line "loop step ns" step_reads l h | None -> ()))
    else if starts "for " text && ends ":" text && find text " step "<>None && find text " every "=None
         && (let t=replace "≤" "<=" text in
             try
               let _,rest=split_at line (sub t 4 (String.length t)) "<=" in
               let binder,rest=split_at line rest "<" in
               let _,step=split_at line rest " step " in
               let step=trim(sub step 0 (String.length step-1)) in
               ends " ns" step
               && not (expr_mentions (trim binder) (expression line (trim(sub step 0 (String.length step-3)))))
               && not (every_as_step line env bounds (replace " step " " every " text))
               (* A sum is exact where a step is read, not as a period: a step that holds a sum which
                  varies over the region (a word's length read at an index of enclosing loops) stays
                  a declared step. *)
               && not (let e=expression line (trim(sub step 0 (String.length step-3))) in
                       let rec has_sum = function
                         | Sum _ -> true | Bin (_,a,b) -> has_sum a || has_sum b
                         | Table (_,i) | TableMax (_,i) -> has_sum i | N _ | Large _ | V _ -> false in
                       has_sum e && (match (try Some (seval line env bounds e)
                                          with Error _ | Split_loop _ | Symsum.Unsupported _ | Not_found | Param_refusal _ -> None) with
                                    | Some p -> not (Symsum.is_const p) | None -> false))
             with Error _ | Not_found -> false) then (
      (* Step SE: a declared step that does not read its own index is `every` with that period. *)
      decr statements;
      walk_nodes env bounds [{node with text=replace " step " " every " text}])
    else if starts "for " text && find text " step "<>None && find text " every "=None then (
      (* A loop with a declared step (docs/design/DECLARED_TRIP_CLOCKS.md): trip v+1 starts
         S(v) after trip v. The body is walked once with a symbolic index; each trip must fit
         its step; the horizon is the closed-form sum of the steps. *)
      structured:=true;
      let text=replace "≤" "<=" text in
      let lo_text,rest=split_at line (sub text 4 (String.length text)) "<=" in
      let binder,rest=split_at line rest "<" in
      let hi_text,step=split_at line rest " step " in
      if not(ends ":" step) || node.children=[] then fail line "LOOP" "malformed loop";
      let step=trim(sub step 0 (String.length step-1)) in
      if not(ends " ns" step) then fail line "LOOP" "a declared step is written in ns";
      let step_expr=expression line (trim(sub step 0 (String.length step-3))) in
      let lo_p=seval line env bounds (expression line lo_text)
      and hi_p=seval line env bounds (expression line hi_text) in
      let count_p=Symsum.sub hi_p lo_p in
      let count_lo,count_hi=sinterval line bounds count_p in
      if Q.sign count_lo<0 then fail line "NONUNIFORM_LOOP"
        ("a step loop's trip count varies with a loop index and may be negative in this region ["
         ^String.concat "," (poly_symbols [] count_p)^"]");
      let count=zint line "loop trip count" (q_floor count_hi) in
      (* Trips one by one at their numeric step offsets (the address fallback). *)
      let per_trip original =
        match sconstant line "loop lower bound" lo_p, sconstant line "loop upper bound" hi_p with
        | Some lo_v, Some hi_v when Z.leq (Z.sub hi_v lo_v) (Z.of_int 4096) ->
          diag_bump diag_partitions (Printf.sprintf "step-trips line %d (%s)" line (match original with
            | Error(c,r,_) -> c^": "^(if String.length r>80 then String.sub r 0 80 else r)
            | Split_loop(v,pv) -> Printf.sprintf "split %s at %d" v pv | _ -> "?"));
          let offset=ref Z.zero and v=ref lo_v and first_start=ref Z.zero in
          while Z.lt !v hi_v do
            let child,s_v=with_binding binder (scalar_z !v) (fun () ->
              let child=(frame_base_in:=current_base (); walk stack env bounds node.children) in
              child,seval line env bounds step_expr) in
            let s_v=match sconstant line "trip step" s_v with Some s->s | None->raise original in
            if Hashtbl.mem envelope_trip_lines line && (child.retained<>0 || child.ports.returned<>[] || child.ports.consumed<>[]) then
              fail line "GUARD_RETURNS_STORAGE" "a trip count charged at a bounded table's upper end needs an identity-closed storage boundary";
            let width=Z.sub child.finish child.start in
            if Z.gt width s_v && child.exact=None then fail line "STEP_FIT"
              (Printf.sprintf "trip %s runs %s ns, longer than its declared step %s ns" (Z.to_string !v) (Z.to_string width) (Z.to_string s_v));
            let rel x=Z.sub x child.start in
            absorb_timed ~credit:child.credit line (Z.add child.start !offset) width
              {child with ctail=Z.sub child.ctail child.start;busy=busy_rel child.start child.busy;tail=Option.map (tail_shift child.start) child.tail;ports={child.ports with windows=List.map(fun (s,f,l)->(s,rel f,rel l))child.ports.windows;
                rreads=List.map(fun (s,(x,y))->(s,(rel x,rel y)))child.ports.rreads;rraw=List.map(fun (s,(x,y))->(s,(rel x,rel y)))child.ports.rraw;
                rwrites=List.map(fun (s,x)->(s,rel x))child.ports.rwrites;rdecodes=List.map(fun (s,x)->(s,rel x))child.ports.rdecodes;
                fw=List.map(fun (a,b)->(rel a,rel b))child.ports.fw;
                pf=pf_map Fun.id rel child.ports.pf}};
            (match child.first_off with Some off -> note_first (Z.add (Z.add child.start !offset) off) | None -> ());
            if Z.equal !v lo_v then first_start:=child.start;
            offset:=Z.add !offset s_v; v:=Z.succ !v
          done;
          (* The loop holds its declared horizon, the sum of its steps, as the symbolic form does. *)
          interval line (Z.add !first_start !offset) Z.zero 0 (zero ())
        | _ -> raise original in
      let saved_actions= !actions in
      let restore_frame=snapshot () in
      let split_used=ref (fun () -> false) in
      (* Step IQ2: the body of the only trip of a one-trip loop raised (index bound to its number). *)
      let only_trip_raised=ref false in
      try
      if count>0 then (
        incr serial;
        let symbol=loop_symbol bounds (Printf.sprintf "s%d.%d.%s" line (List.length stack)
          (Digest.to_hex (Digest.string (Symsum.to_string lo_p^" .. "^Symsum.to_string hi_p)))) in
        pf_bind symbol binder;
        let l,_=sinterval line bounds lo_p and _,h=sinterval line bounds hi_p in
        let first=zint line "loop bound" (q_ceil l) and last=zint line "loop bound" (Z.pred (q_floor h)) in
        if last<first then () else begin
        Hashtbl.replace loop_ranges symbol (first,last);
        Hashtbl.replace relational symbol (lo_p,hi_p);
        (* Step X: regions [a, b) of a loop with numeric bounds, the next starting after the sum of
           the steps before it; the unsplit loop is the region (first, last + 1) at offset 0. *)
        let numeric=sconstant line "loop lower bound" lo_p<>None && sconstant line "loop upper bound" hi_p<>None in
        let region_count=ref 0 and last_all=last and first_all=first in
        Hashtbl.replace residue_capable symbol ();
        let rec region ?(modulus=1) a b lo_p hi_p offset =
          cache_scoped (b-a=1) (fun () -> region_body ~modulus a b lo_p hi_p offset)
        and region_body ?(modulus=1) a b lo_p hi_p offset =
        Vm_progress.region ~before:(a-first_all) ~width:(b-a);
        let saved_actions= !actions in
        try
        let first=a and last=b-1 and count=b-a in
        let inner=(symbol,(first,last))::bounds in
        (* Step IQ3: the number only where the one trip exists at every point of the region. *)
        let loopvalue=if b-a=1 && (numeric || Q.geq count_lo Q.one) then scalar a else {c=Z.zero;terms=[symbol,Z.one]} in
        let child,s_p=if modulus>1 && b-a>1 then (
            (* Step U3: one walk per residue class of the index present in the region. *)
            let present=List.sort_uniq compare (List.init (min modulus (b-a)) (fun i -> (a+i) mod modulus)) in
            let arms=List.map (fun rho ->
              let s=Printf.sprintf "%s%%%d=%d" symbol modulus rho in
              Hashtbl.replace residue_info s (Z.of_int modulus,Z.of_int rho,symbol);
              Hashtbl.replace loop_ranges s (Hashtbl.find loop_ranges symbol);
              (match Hashtbl.find_opt relational symbol with Some r -> Hashtbl.replace relational s r | None -> ());
              rename_summary s symbol (with_binding binder {c=Z.zero;terms=[s,Z.one]} (fun () ->
                frame_base_in:=current_base (); walk stack env ((s,(first,last))::bounds) node.children))) present in
            merge_exclusive line arms,
            with_binding binder loopvalue (fun () -> seval line env inner step_expr))
          else with_binding binder loopvalue (fun () ->
          let child=(frame_base_in:=current_base ();
            try walk stack env inner node.children with
            | (Error("NONUNIFORM_LOOP",_,_) | Split_loop _) as e when numeric && first_all=last_all ->
              only_trip_raised:=true; raise e) in
          child,seval line env inner step_expr) in
        (match child.exact, child.select with
         | None, Some (sel, spans) ->
           (* Each trip runs the arm its selector picks: the step must cover that arm's span.
              Evaluated as a formula at the region's integer points (never re-walking a trip). *)
           if not (case_fit line inner sel spans s_p) then fail line "STEP_FIT"
             "a trip's declared step may be shorter than the case arm it selects"
         | _ ->
           let width_p=match child.exact with Some w->w | None->Symsum.of_z (Z.sub child.finish child.start) in
           let slack_lo,_=sinterval line inner (Symsum.sub s_p width_p) in
           if Sys.getenv_opt "V44_TRACE"=Some "1" && Q.sign slack_lo<0 then Printf.eprintf "FIT line %d
  step  %s
  width %s (exact %b)
%!" line (Symsum.to_string s_p) (Symsum.to_string width_p) (child.exact<>None);
           if Q.sign slack_lo<0 && not (domain_nonnegative line inner (Symsum.sub s_p width_p)) then fail line "STEP_FIT"
             (Printf.sprintf "a trip may run longer than its declared step (slack down to %s ns)" (Q.to_string slack_lo)));
        (* Proto F7's prefix sum tables only where the trips are not walked one by one anyway: a
           loop of at most [step_walk_trips] trips with numeric bounds keeps the exact walk of
           each trip when its step sum has no other closed form *)
        let walks_trips=match sconstant line "region lower bound" lo_p, sconstant line "region upper bound" hi_p with
          | Some lv, Some hv -> Z.sign offset=0 && b>last_all && Z.leq (Z.sub hv lv) (Z.of_int step_walk_trips)
          | _ -> false in
        let range=if walks_trips then None else Some (sum_range line bounds) in
        let horizon_p=try Symsum.sum ?range symbol lo_p hi_p s_p with Symsum.Unsupported m->
          (* Proto F4: no closed form (a table read at a table-valued index); with numeric region
             bounds and a step that mentions no other symbol, the exact sum of the steps, trip by
             trip (at most 10^6 trips). *)
          (match sconstant line "region lower bound" lo_p, sconstant line "region upper bound" hi_p with
           | Some lv, Some hv when Z.leq (Z.sub hv lv) (Z.of_int 1_000_000)
               && (Z.sign offset<>0 || b<=last_all || Z.gt (Z.sub hv lv) (Z.of_int step_walk_trips)) ->
             (* for a region of a split loop, or a loop of more than [step_walk_trips] trips: the body
                walked once, the steps summed trip by trip.  Otherwise per_trip, which walks each trip
                exactly, is kept. *)
             (try
               let total=ref Q.zero and v=ref lv in
               while Z.lt !v hv do
                 time_probe "step sum terms";
                 total:=Q.add !total (Symsum.eval (fun x -> if x=symbol then !v else raise Not_found) s_p);
                 v:=Z.succ !v
               done;
               diag_bump diag_partitions (Printf.sprintf "step-sum-terms line %d" line);
               Symsum.const !total
             with Symsum.Unsupported _ | Not_found as e ->
               if probe_on then probe_bump (Printf.sprintf "step-sum-terms refused line %d: %s (step mentions %s)" line
                 (match e with Symsum.Unsupported u -> u | _ -> "another symbol")
                 (String.concat "," (List.filter (fun x -> x<>symbol) (poly_symbols [] s_p))));
               fail line "NONUNIFORM_LOOP" ("step sum: "^m))
           | l, h ->
             if probe_on then probe_bump (Printf.sprintf "step-sum-terms not taken line %d: bounds %s..%s offset %s b %d last %d"
               line (match l with Some z -> Z.to_string z | None -> "?") (match h with Some z -> Z.to_string z | None -> "?")
               (Z.to_string offset) b last_all);
             (* X9: bounds that are not numbers because they move with an enclosing loop's index
                (a trip count min(x, 31) of a window index, for example): the refusal names that
                index, so its loop partitions its region (the halving rule for a refusal that
                varies with its index) down to regions where these bounds are numbers, instead of
                walking all its trips one by one. *)
             let moving=List.sort_uniq compare (List.filter (fun x -> Hashtbl.mem loop_ranges x)
               (poly_symbols (poly_symbols [] lo_p) hi_p)) in
             if (l=None || h=None) && moving<>[] then
               fail line "NONUNIFORM_LOOP" (Printf.sprintf "step sum: %s; a bound of this loop varies with a loop index [%s]"
                 m (String.concat "," moving))
             else fail line "NONUNIFORM_LOOP" ("step sum: "^m)) in
        let _,horizon_hi=sinterval line bounds horizon_p in
        let horizon=q_ceil horizon_hi in
        if Z.sign offset<>0 || b<=last_all then (
          (* A region of a split loop: the next region starts after exactly this sum. *)
          if sconstant line "region horizon" horizon_p=None then (
            if probe_on then probe_bump (Printf.sprintf "region horizon line %d [%d,%d) mentions %s; step mentions %s" line a b
              (String.concat "," (poly_symbols [] horizon_p)) (String.concat "," (poly_symbols [] s_p)));
            (* X9: a horizon that moves with an enclosing loop's index names it, so that loop
               partitions its region down to where this region's horizon is a number *)
            let moving=List.sort_uniq compare (List.filter (fun x -> x<>symbol && Hashtbl.mem loop_ranges x)
              (poly_symbols [] horizon_p)) in
            if moving<>[] then fail line "NONUNIFORM_LOOP" (Printf.sprintf
              "a step loop region's horizon is not a number; it varies with a loop index [%s]" (String.concat "," moving))
            else fail line "NONUNIFORM_LOOP" "a step loop region's horizon is not a number"));
        if child.retained<>0 && not (Symsum.is_const count_p) then
          fail line "LOOP" "a step loop whose trip count varies cannot retain storage";
        if Hashtbl.mem envelope_trip_lines line && (child.retained<>0 || child.ports.returned<>[] || child.ports.consumed<>[]) then
          fail line "GUARD_RETURNS_STORAGE" "a trip count charged at a bounded table's upper end needs an identity-closed storage boundary";
        let trips=last-first+1 in
        let retained=signed_mul line count child.retained in
        let peak=max (add line (mul line (count-1) (max 0 child.retained)) child.peak) (max 0 retained) in
        let width=Z.sub child.finish child.start in
        (* The last trip starts where the steps before it end: the horizon less its own step, so by the
           horizon less the shortest step, whatever its [width] (a step may be shorter than it). Its events
           lie at that start plus their times in the trip, as a trip walked alone places them. A bound by
           [width] placed the last trip later by the difference: a region of one trip whose first event lies
           after the trip's start (#34: a leading loop of guards that runs no trip) exported its writes after
           the next trip had read them. *)
        let shortest=(try q_floor (fst (sinterval line inner s_p))
                      with Error _ | Symsum.Unsupported _ | Not_found -> Z.zero) in
        let ports=if !validate_resources then
            repeat_ports ~span:(Z.max Z.zero (Z.sub horizon (Z.max Z.zero shortest))) ~horizon
              ~every_trip:(numeric || Q.equal count_lo count_hi) line inner symbol first trips width width child.start child.finish child.ports
          else no_ports in
        let cm_er,cm_es,cm_exp,cm_imp=cm_loop ~may:(not numeric) ~seq:true bounds symbol first trips child in
        let s={child with finish=horizon;peak;retained;ports;tail=None;obligations=hull_obligations symbol first trips child.obligations;
          cpk=cm_repeat count 1 retained child cm_er cm_es;cexp=cm_exp;cimp=cm_imp;ctail=Z.zero;
          ops=Z.mul (Z.of_int count) child.ops;bvol=Z.mul (Z.of_int count) child.bvol;qvol=Z.add (Z.mul (Z.of_int count) child.qvol) (Z.mul (Z.of_int (count*max 0 child.retained)) horizon);qbvol=Z.add (Z.mul (Z.of_int count) child.qbvol) (Z.mul (Z.of_int (count*max 0 child.retained)) horizon);opc=pf_repeat_opc line symbol count child;calls=Z.mul (Z.of_int count) child.calls;
          loops=Z.succ (Z.mul (Z.of_int count) child.loops);compressed=true;envelope=envelope_scale (Z.of_int count) child.envelope;
          exact=(if Symsum.is_const horizon_p then None else Some horizon_p);
          (* trips run one after another, each within its step: from the first trip's busy start
             to the horizon, by which every trip has ended *)
          busy=Option.map (fun (b0,_) -> b0,horizon) (busy_rel child.start child.busy)} in
        (* A region before the loop's last trip is laid from its first event, and the next region from its
           own: when the first lies later in its trip than the next region's (#34: a leading loop of guards
           that runs no trip), the two would overlap by the difference, and their services and peaks add.
           Every trip of the region has ended by the last one's start (above) plus [width], so such a
           region, of a horizon that is a number, is laid that long. The last region keeps the horizon:
           the loop lasts the sum of its steps. *)
        let laid=if b<=last_all && Symsum.is_const horizon_p
          then Z.min horizon (Z.add (Z.sub horizon (Z.max Z.zero shortest)) width) else horizon in
        absorb_timed line (Z.add child.start offset) laid s;
        (* a loop that may run no trip binds nothing *)
        (match child.first_off with
         | Some off when Q.geq count_lo Q.one -> note_first (Z.add (Z.add child.start offset) off)
         | _ -> ());
        horizon
        with
        | Residue_split(v,m) when v=symbol && b-a>1 && m<>modulus ->
          actions:=saved_actions;
          let m=Z.to_int (Z.lcm (Z.of_int modulus) (Z.of_int m)) in
          diag_bump diag_partitions (Printf.sprintf "step-residue-%d line %d" m line);
          let restore=snapshot () in
          (try region ~modulus:m a b lo_p hi_p offset with
           | Error(code,reason,_) when code<>"TIME_LIMIT" && code<>"STRUCTURE_LIMIT" &&
               not (starts nonaffine_prefix reason && List.exists is_param (String.split_on_char ','
                 (sub reason (String.length nonaffine_prefix) (String.length reason)))) ->
             actions:=saved_actions;restore ();
             Hashtbl.replace no_residue symbol ();
             diag_bump diag_partitions (Printf.sprintf "step-residue-fallback line %d %s: %s" line code
               (if String.length reason>90 then String.sub reason 0 90 else reason));
             region a b lo_p hi_p offset
           | Split_loop(v,pivot) when v<>symbol && residue_owner v=symbol && numeric && a<pivot && pivot<b
               && !region_count<256 ->
             (* A range split asked of one residue class, as for the `every` loop: a class symbol
                stands for the index itself, so the pivot is a trip of this loop. The region is cut
                there for every class and each part is walked again from the plain index (where it
                asks for its classes again), the second placed after exactly the sum of the steps
                of the first. An exact partition of the trips; nothing of the abandoned class walk
                is kept. *)
             actions:=saved_actions;restore ();
             incr region_count;
             diag_bump diag_partitions (Printf.sprintf "step-residue-range-split line %d" line);
             let h1=region a pivot (Symsum.of_int a) (Symsum.of_int pivot) offset in
             let h2=region pivot b (Symsum.of_int pivot) (Symsum.of_int b) (Z.add offset h1) in
             Z.add h1 h2)
        | Split_loop(v,pivot) when v=symbol && numeric && a<pivot && pivot<b && !region_count<256 ->
          actions:=saved_actions;
          incr region_count;
          diag_bump diag_partitions (Printf.sprintf "step-split line %d" line);
          let h1=region a pivot (Symsum.of_int a) (Symsum.of_int pivot) offset in
          let h2=region pivot b (Symsum.of_int pivot) (Symsum.of_int b) (Z.add offset h1) in
          Z.add h1 h2
        | Error(code,_,_) when numeric && b-a>1 && !region_count<256 && List.mem code
            ["SSA_REALLOCATION";"DOUBLE_ALLOCATION";"USE_AFTER_RELEASE";"SYMBOLIC_OWNERSHIP";"STEP_FIT"] ->
          (* Proto F6: an ownership refusal of a region walked symbolically in this index (a count
             read from a table at the index, for example, is taken at its maximum over the region):
             halve the region, as for a partition request. Each half is walked again with every
             check and placed after exactly the sum of the steps before it; single trips are walked
             with the index's number, where a real conflict is refused again. Past the region
             budget the refusal reaches the per-trip fallback below.  X10: the same for a step
             fit, of this loop or of a loop inside it, decided over the region (a trip width that
             is not exact is taken at its maximum over the region, its step at its minimum). *)
          actions:=saved_actions;
          incr region_count;
          diag_bump diag_partitions (Printf.sprintf "step-halve-ownership line %d %s" line code);
          let middle=a+(b-a)/2 in
          let h1=region a middle (Symsum.of_int a) (Symsum.of_int middle) offset in
          let h2=region middle b (Symsum.of_int middle) (Symsum.of_int b) (Z.add offset h1) in
          Z.add h1 h2
        | Error("NONUNIFORM_LOOP",reason,_) when numeric && b-a>1 && !region_count<256 &&
            ((starts nonaffine_prefix reason && List.mem symbol (String.split_on_char ','
                (sub reason (String.length nonaffine_prefix) (String.length reason))))
             || (find reason "varies with a loop index" <> None &&
                 (try ignore (Str.search_forward (pattern_re (Str.quote symbol ^ "\\([^0-9]\\|$\\)")) reason 0); true
                  with Not_found -> false))
             || (b-a<=32 && (reason="nonlinear loop-dependent resource expression" ||
                 starts "loop upper bound varies with a loop index;" reason ||
                 starts "loop lower bound varies with a loop index;" reason))) ->
          (* The `every` loop's rules (exact per-trip values in this index; small cross-products). *)
          actions:=saved_actions;
          incr region_count;
          diag_bump diag_partitions (Printf.sprintf "step-halve line %d" line);
          let middle=a+(b-a)/2 in
          let h1=region a middle (Symsum.of_int a) (Symsum.of_int middle) offset in
          let h2=region middle b (Symsum.of_int middle) (Symsum.of_int b) (Z.add offset h1) in
          Z.add h1 h2 in
        split_used:=(fun () -> !region_count>0);
        ignore (Vm_progress.range ("for "^symbol) (last+1-first) (fun () -> region first (last+1) lo_p hi_p Z.zero)) end)
      with
      | Error("NONUNIFORM_LOOP",reason,_) as request when starts nonaffine_prefix reason &&
          List.exists is_param (String.split_on_char ','
            (sub reason (String.length nonaffine_prefix) (String.length reason))) ->
        (* The parametric walk that owns the parameter keeps it concrete (step O2). *)
        actions:=saved_actions;restore_frame ();
        raise request
      | (Error("NONUNIFORM_LOOP",_,_) | Split_loop _) as original when !only_trip_raised ->
        (* Step IQ2: step L would walk the same trip under the same binding; pass it on. *)
        actions:=saved_actions;restore_frame ();
        diag_bump diag_partitions (Printf.sprintf "step-single-trip line %d" line);
        raise original
      | (Error("NONUNIFORM_LOOP",_,_) | Split_loop _) as original ->
        actions:=saved_actions;restore_frame ();
        per_trip original
      | Error(code,_,_) as original when (!split_used () || count>1) && List.mem code
          ["SSA_REALLOCATION";"DOUBLE_ALLOCATION";"USE_AFTER_RELEASE";"SYMBOLIC_OWNERSHIP";"QUBIT_BUSY";
           "RECORD_NOT_READY";"RECORD_UNDECODED";"LOOP_RECORD_NOT_READY";"LOOP_BORROW_OVERLAP";"DUPLICATE_OPERAND"] ->
        (* Regions of a split loop compare bands by interval; trip by trip they are exact.
           Proto F5b: the same holds for the unsplit loop of more than one trip, whose walk is
           symbolic in its index (a table-valued count, for example, is taken at its maximum over
           the region): per_trip re-walks every trip with its number, with every check, so a
           refusal that is real is raised again there. *)
        diag_bump diag_partitions (Printf.sprintf "step-regions-refused line %d %s%s" line code (if !split_used () then "" else " (unsplit)"));
        actions:=saved_actions;restore_frame ();
        per_trip original)
    else if starts "for " text && (
        (* Rule 4: under --reactive-uniform an `every` loop of numeric bounds, at most 4096 trips, at fixed
           times, is walked trip by trip with its index bound to each number, each trip one span of this
           frame that carries its guards (the step loop's address fallback, [per_trip]); a trip longer
           than the period, or any refusal, restores the frame and the loop is read as below. *)
        !reactive_uniform<>[] && not !reactive_off && bounds=[] && not (has_base ()) && !extra_slack=Z.zero
        (* a period charged at its upper end: trips may start earlier than every period apart *)
        && not (Hashtbl.mem charged_period_lines line)
        && (let restore=snapshot () and saved= !actions in
            try
              let t=replace "≤" "<=" text in
              let lo_t,rest=split_at line (sub t 4 (String.length t)) "<=" in
              let binder,rest=split_at line rest "<" in let hi_t,period=split_at line rest " every " in
              if not (ends ":" period) || node.children=[] then raise Exit;
              let p=qvalue_z line env bounds "ns" (sub period 0 (String.length period-1)) in
              let lo_v=scalar_value (value line env bounds lo_t) and hi_v=scalar_value (value line env bounds hi_t) in
              if Z.sign p<=0 || Z.gt (Z.sub hi_v lo_v) (Z.of_int 4096) then raise Exit;
              let v=ref lo_v in
              while Z.lt !v hi_v do
                let child=with_binding (trim binder) (scalar_z !v) (fun () ->
                  frame_base_in:=current_base (); walk stack env bounds node.children) in
                if child.retained<>0 || child.ports.returned<>[] || child.ports.consumed<>[] then raise Exit;
                let width=Z.sub child.finish child.start in
                if Z.gt width p || child.exact<>None then raise Exit;
                let offset=Z.mul (Z.sub !v lo_v) p in
                let rel x=Z.sub x child.start in
                absorb_timed ~credit:child.credit line (Z.add child.start offset) width
                  {child with ctail=Z.sub child.ctail child.start;busy=busy_rel child.start child.busy;tail=Option.map (tail_shift child.start) child.tail;ports={child.ports with windows=List.map(fun (s,f,l)->(s,rel f,rel l))child.ports.windows;
                    rreads=List.map(fun (s,(x,y))->(s,(rel x,rel y)))child.ports.rreads;rraw=List.map(fun (s,(x,y))->(s,(rel x,rel y)))child.ports.rraw;
                    rwrites=List.map(fun (s,x)->(s,rel x))child.ports.rwrites;rdecodes=List.map(fun (s,x)->(s,rel x))child.ports.rdecodes;
                    fw=List.map(fun (a,b)->(rel a,rel b))child.ports.fw;
                    pf=pf_map Fun.id rel child.ports.pf}};
                (match child.first_off with Some off -> note_first (Z.add (Z.add child.start offset) off) | None -> ());
                v:=Z.succ !v
              done;
              loops:=Z.succ !loops; true
            with Exit | Error _ | Split_loop _ | Not_found | Invalid_argument _ | Failure _ | Param_refusal _ | Symsum.Unsupported _ ->
              restore (); actions:=saved; false)) then ()
    else if starts "for " text then (
      let text=replace "≤" "<=" text in
      let lo,rest=split_at line (sub text 4 (String.length text)) "<=" in
      let binder,rest=split_at line rest "<" in let hi,period=split_at line rest " every " in
      if not(ends ":" period) || node.children=[] then fail line "LOOP" "malformed loop";
      let period_text=sub period 0 (String.length period-1) in
      let period=qvalue_z line env bounds "ns" period_text in
      (* trip j of a charged period starts at least j*(period - shortest) before it is laid *)
      let period_short=Hashtbl.find_opt charged_period_lines line in
      let period_charged=Hashtbl.mem charged_period_lines line
        || (try bounded_reads [] (expression line (trim (sub period_text 0 (String.length period_text-3))))<>[] with Error _ | Invalid_argument _ -> true) in
      (* the regions of such a loop are one statement's trips, which never overlap (STEP_FIT): one owner, so
         they are not compared with each other at their lowered starts *)
      let region_owner=if period_short<>None && !validate_resources then (incr absorb_owner; Some !absorb_owner) else None in
      (* a loop that may run no trip binds nothing *)
      let surely_runs=(try
          let w=combine line (-1) (value line env bounds hi) (value line env bounds lo) in
          let l,_=interval_affine line bounds w in Z.sign l>0
        with Error _ | Split_loop _ | Not_found -> false) in
      (* Existing singleton loops can bind a shared expression, including an
         affine value of an enclosing loop index. Inline the body into this
         frame: introducing a summary envelope here would lose flat lifetime
         checks and could change service/ownership bounds. *)
      let singleton=if Z.sign period<>0 then None else
        try
          let lower=value line env bounds lo and upper=value line env bounds hi in
          let single=if lower.terms=[] && upper.terms=[] then
              Z.equal (Z.sub(scalar_value upper)(scalar_value lower)) Z.one
            else let width=combine line (-1) upper lower in
              width.terms=[] && Z.equal width.c Z.one in
          if single
          then Some lower else None
        with Error("NONUNIFORM_LOOP",_,_) | Split_loop _ -> None in
      match singleton with
      | Some lower -> loops:=Z.succ !loops;
          with_binding binder lower (fun () -> walk_nodes env bounds node.children)
      | None ->
      structured:=true;
      (* A loop whose upper bound never exceeds its lower bound anywhere in the
         current region runs no trip, even when both bounds vary with an
         enclosing index: hi - lo <= 0 over the whole region box is exact. *)
      let never_runs=try
          let d=combine line (-1) (value line env bounds hi) (value line env bounds lo) in
          let _,h=interval_affine line bounds d in Z.sign h<=0
        with Error _ | Split_loop _ | Not_found -> false in
      (* A lower bound affine in an enclosing loop index (for example a window
         start k*w) is re-indexed exactly: v = lo + u with u in [0, hi - lo).
         The trip count must still be constant per region; truncated
         subtraction in it partitions the enclosing loop as usual. *)
      let lo_affine=value line env bounds lo in
      let shift=if lo_affine.terms<>[] then Some lo_affine else None in
      let hi=match shift with
        | None->hi
        | Some _->"("^hi^") - ("^lo^")" in
      let lo=match shift with None->natural line env bounds "loop lower bound" lo | Some _->0 in
      (* Grounded selectors are exact. Interval widening of, for example,
         2 mod 2 to [0,1] would execute a skipped region at a timestamp whose
         following operation correctly assumes that region took zero time. *)
      let fixed_hi=try Some(natural line env bounds "loop upper bound" hi) with
        | Error("NONUNIFORM_LOOP",_,_) | Split_loop _ -> None in
      let optional=if fixed_hi=None && lo=0 then (
        try let l,h=range_eval line env bounds (expression line hi) in if l=0 && h=1 then Some h else None
        with Error("NONUNIFORM_LOOP",_,_) | Match_failure _ ->None) else None in
      (* A trip count read from a universally bounded table is charged at the upper end of its
         interval (docs/design/VM_BOUNDED_TABLE_TRIPS_PROPOSAL.md): the trips that run are a prefix of
         those charged, at the same times, so a body that closes its storage bounds them all. *)
      let charged=if fixed_hi<>None then [] else bounded_reads [] (expression line hi) in
      let trip_range=if charged=[] then None else
        (try Some (range_eval line env bounds (expression line hi)) with Error("NONUNIFORM_LOOP",_,_) | Match_failure _ -> None) in
      let charged=if trip_range=None then [] else charged in
      let hi=if never_runs then lo else match fixed_hi,optional,trip_range with Some n,_,_ | _,Some n,_ | _,_,Some (_,n)->n
        | _->natural line env bounds "loop upper bound" hi in
      let count=max 0 (hi-lo) in
      if count>0 then (
        incr serial;
        let symbol=loop_symbol bounds (Printf.sprintf "e%d.%d.%d.%d" line (List.length stack) lo hi) and partitions=ref 0 in
        pf_bind symbol binder;
        Hashtbl.replace loop_ranges symbol (lo,hi-1);
        Hashtbl.replace residue_capable symbol ();
        let parts=ref [] and before= !finish in
        (* Gap bases are offered to this loop's regions until one of them is refused. *)
        let gap_allowed=ref true in
        (* Step U: one walk of the body per residue class of the index present in the region. *)
        let residue_ends=ref [] and residue_classes=ref [] in
        (* The first and the last trip of class rho in [first, last). *)
        let class_trips modulus first last rho =
          first+(((rho-first) mod modulus)+modulus) mod modulus,
          last-1-(((last-1-rho) mod modulus)+modulus) mod modulus in
        let residue_arms modulus first last =
          let present=List.sort_uniq compare (List.init (min modulus (last-first)) (fun i -> (first+i) mod modulus)) in
          let arms=List.map (fun rho ->
            let s=Printf.sprintf "%s%%%d=%d" symbol modulus rho in
            Hashtbl.replace residue_info s (Z.of_int modulus,Z.of_int rho,symbol);
            Hashtbl.replace loop_ranges s (lo,hi-1);
            let value={c=Z.zero;terms=[s,Z.one]} in
            let value=match shift with None->value | Some base->combine line 1 base value in
            (* the class symbol ranges over the class's own trips *)
            rho,rename_summary s symbol (with_binding binder value (fun () ->
              frame_base_in:=current_base (); walk stack env ((s,class_trips modulus first last rho)::bounds) node.children))) present in
          residue_ends:=List.map (fun (rho,(s:summary)) -> rho,s.finish) arms;
          residue_classes:=arms;
          merge_exclusive line (List.map snd arms) in
        let rec region ?(modulus=1) first last =
          Vm_progress.region ~before:(first-lo) ~width:(last-first);
          time_check line "loop region";
          incr partitions; if !partitions>max 256 (partition_factor*(hi-lo)+1) then (try fail line "PARTITION_LIMIT" "more symbolic loop regions than an exact partition of this loop"
            with Error _ as e -> local_limit_raise "PARTITION_LIMIT" line e);
          let count=last-first in
          let loopvalue=if count=1 then scalar first else {c=Z.zero;terms=[symbol,Z.one]} in
          let loopvalue=match shift with None->loopvalue | Some base->combine line 1 base loopvalue in
          let saved_actions= !actions in
          let saved_parts= !parts in
          let offer= !gap_allowed && count>1 && modulus=1 in
          let saved_gap_ok= !gap_ok and saved_hits= !gap_hits and saved_violations= !violations in
          let restore_gap=if offer then snapshot () else (fun () -> ()) in
          let gap_taken () =
            let rec scan l = l != saved_hits && (match l with x :: t -> x=symbol || scan t | [] -> false) in
            offer && scan !gap_hits in
          try
            residue_ends:=[];residue_classes:=[];
            let child=if modulus>1 && count>1 then residue_arms modulus first last else
              with_binding binder loopvalue (fun () ->
              if offer then gap_ok:=(symbol,List.length stack) :: saved_gap_ok;
              Fun.protect ~finally:(fun () -> gap_ok:=saved_gap_ok) (fun () ->
              frame_base_in:=current_base (); walk stack env ((symbol,(first,last-1))::bounds) node.children)) in
            (* Trips laid with a gap base must not overlap: only then is every trip, which ends
               no later than laid, over before the next begins. *)
            if gap_taken () && Z.gt (Z.sub child.finish child.start) period then
              fail line "CHAIN" "trips laid from a gap base overlap";
            if (optional<>None || charged<>[]) && (child.retained<>0 || child.ports.returned<>[] || child.ports.consumed<>[]) then
              fail line "GUARD_RETURNS_STORAGE" "optional loop needs an identity-closed storage boundary";
            let width=Z.sub child.finish child.start in
            let horizon=Z.add width (Z.mul (Z.of_int (count-1)) period) in
            (* Trips that all fit the period cannot overlap, so the loop ends exactly when its
               last trip does: (count-1)*period plus that trip's exact span. *)
            if Sys.getenv_opt "V44_TRACE"=Some "1" then Printf.eprintf "EVERY line %d count %d width %s period %s exact %s
%!" line count (Z.to_string width) (Z.to_string period) (match child.exact with Some w->Symsum.to_string w | None->"none");
            let exact_horizon=match child.exact with
              | Some w when Z.leq width period ->
                let w_last=if count=1 then w else Symsum.subst symbol (Symsum.of_int (last-1)) w in
                Some (Symsum.add (Symsum.of_z (Z.mul (Z.of_int (count-1)) period)) w_last)
              | _ -> None in
            let horizon=match exact_horizon with
              | Some h->let _,hi=sinterval line bounds h in Z.min horizon (q_ceil hi)
              | None->horizon in
            (* Residue classes: the latest end of each class's last trip in [first, last). *)
            let horizon=if !residue_ends=[] then horizon else
              List.fold_left (fun h (rho,fin) ->
                let t=last-1-(((last-1-rho) mod modulus)+modulus) mod modulus in
                Z.max h (Z.add (Z.mul (Z.of_int (t-first)) period) (Z.sub fin child.start))) Z.zero !residue_ends in
            let overlap=if Z.sign width=0 then 0 else if Z.sign period=0 then count else
              (let o=Z.cdiv width period in if Z.lt o (Z.of_int count) then Z.to_int o else count) in
            (* Services count only the trips whose busy windows are open together. Trip k is the
               body shifted by k*period, and outside its busy window [b0, b1) (relative to its
               start) it reserves no service, so at any instant at most ceil((b1-b0)/period) trips
               reserve one: 1 when b1-b0 <= period, every trip when period = 0. Never more than
               [overlap], the trips open together at all. Without a window: [overlap]. *)
            let busy_c=busy_rel child.start child.busy in
            let service_overlap=match busy_c with
              | None -> overlap
              | Some (b0,b1) ->
                let o=if Z.sign period=0 then count else
                  (let o=Z.cdiv (Z.max Z.one (Z.sub b1 b0)) period in if Z.lt o (Z.of_int count) then Z.to_int o else count) in
                min o overlap in
            (* Completed repetitions retain their storage. Negative net effects
               are delayed to the region's end, a conservative memory bound.
               No virtual-address width is charged as physical residency. *)
            let retained=signed_mul line count child.retained in
            let peak=add line (mul line (count-1) (max 0 child.retained)) (mul line overlap child.peak) in
            let peak=max peak (max 0 retained) in
            let ports=if !validate_resources then repeat_ports ~exact_trips:(not period_charged)
                ~every_trip:(optional=None && charged=[]) line bounds symbol first count period width child.start child.finish child.ports else no_ports in
            (* Residue classes: a class's borrowed sites hold on its own trips (a quotient of the
               index read on the class: 338*(m/2) is 169*m + 338*(rho/2) - 169*rho there), so their
               hull is taken from its first to its last trip. Each trip's sites lie in its class's
               hull, which lies in the hull over every trip of the region. *)
            let ports=if !residue_classes=[] || not !validate_resources then ports else
              let class_hull t0 t1 (x:site) =
                let k=Option.value ~default:Z.zero (List.assoc_opt symbol x.base.terms) in
                {x with base={c=Z.add x.base.c (Z.mul k (Z.of_int (if Z.sign k>=0 then t0 else t1)));terms=List.remove_assoc symbol x.base.terms};
                  count=Z.add x.count (Z.mul (Z.abs k) (Z.of_int (t1-t0)));
                  top=(match x.top with Some tp when List.mem_assoc symbol tp.terms -> None | tp -> tp)} in
              let per_class f=List.concat_map (fun (rho,(c:summary)) ->
                let t0,t1=class_trips modulus first last rho in f (class_hull t0 t1) c) !residue_classes in
              (* the windows as [repeat_ports] lays them: times from the body's start, to the last trip's *)
              let span=Z.mul (Z.of_int (max 0 (count-1))) period in
              {ports with borrowed=merge_sites line (per_class (fun h c -> List.map h c.ports.borrowed));
                 windows=per_class (fun h c -> List.map (fun (x,f,l) -> (h x,Z.sub f child.start,Z.add (Z.sub l child.start) span))
                   (c.ports.windows @ List.map (fun x -> (x,child.start,child.finish)) c.ports.unwindowed))} in
            (* Counts of trips: count times the body's, or, by residue classes, each class's times
               its own trips (merged classes keep the largest class's count for every trip). *)
            let trips f=if !residue_classes=[] then Z.mul (Z.of_int count) (f child) else
              List.fold_left (fun a (rho,(c:summary)) -> let t0,t1=class_trips modulus first last rho in
                Z.add a (Z.mul (Z.of_int ((t1-t0)/modulus+1)) (f c))) Z.zero !residue_classes in
            let cm_er,cm_es,cm_exp,cm_imp=cm_loop ~may:(optional<>None) ~seq:(overlap<=1) bounds symbol first count child in
            let s={child with finish=horizon;peak;retained;ports;tail=None;obligations=hull_obligations symbol first count child.obligations;
              cpk=cm_repeat count (max 1 overlap) retained child cm_er cm_es;cexp=cm_exp;cimp=cm_imp;ctail=Z.max Z.zero (Z.sub child.ctail child.start);
              exact=(match exact_horizon with Some h when not (Symsum.is_const h)->Some h | _->None);
              (* from the first trip's busy start to the last trip's busy end, within the horizon *)
              busy=Option.map (fun (b0,b1) -> b0,Z.min horizon (Z.add (Z.mul (Z.of_int (count-1)) period) b1)) busy_c;
              services=Array.map(mul line service_overlap)child.services;ops=trips (fun c->c.ops);bvol=trips (fun c->c.bvol);qvol=Z.add (trips (fun c->c.qvol)) (Z.mul (Z.of_int (count*max 0 child.retained)) horizon);qbvol=Z.add (trips (fun c->c.qbvol)) (Z.mul (Z.of_int (count*max 0 child.retained)) horizon);
              opc=(let a=pf_repeat_opc ~every:(first,period,modulus) line symbol count child in
                   if !residue_classes=[] then a else Array.init nopc (fun i->Z.add (Z.sub a.(i) (Z.mul (Z.of_int count) child.opc.(i))) (trips (fun c->c.opc.(i)))));
              calls=trips (fun c->c.calls);loops=Z.succ (trips (fun c->c.loops));compressed=true;
              envelope=envelope_scale (Z.of_int count) child.envelope} in
            let s={s with cpt=s.cpk} in
            let at=Z.add child.start (Z.mul (Z.of_int (first-lo)) period) in
            parts:=(at,horizon,s.exact) :: !parts;
            (* the staircase service charge of this region (F1, see [staircase]) *)
            (* not for a period charged at its upper end, whose trips may start earlier than laid *)
            let ramp=match busy_c with
              | Some w when Z.sign period>0 && service_overlap>1 && not period_charged -> Some (period,count,service_overlap,w,child.services)
              | _ -> None in
            (* the memory staircase of this region (H, see [memory_staircase]); not for trips laid
               from a gap base, whose starts are upper bounds *)
            let mramp=if gap_taken () || period_charged || overlap<1 || child.peak<max 0 child.retained then None
              else Some (period,count,overlap,child.peak,max 0 child.retained,width,
                         (* design T: the body's tail in the trip's own time (0 at the trip's start) *)
                         (if !memory_tails then Option.map (tail_shift child.start) child.tail else None)) in
            let early=match period_short with
              | Some l -> Z.mul (Z.of_int (first-lo)) (Z.max Z.zero (Z.sub period l)) | None -> Z.zero in
            (* Rule 4: trips that fit the period never overlap, so a guard that is a cut of its trip is a cut
               of the loop; one claim per guard covers the bits of every trip (its site's hull over the
               index), [count] times. Not for residue classes, a gap base or a period charged at its end. *)
            let credit=if child.credit=[] || modulus>1 || !residue_classes<>[] || gap_taken () || period_charged
                          || Z.sign period<=0 || Z.gt width period || Z.sign early>0 then [] else
              List.map (fun ((g:site),w,n,o) ->
                let k=Option.value ~default:Z.zero (List.assoc_opt symbol g.base.terms) in
                ({g with base={c=Z.add g.base.c (Z.mul k (Z.of_int (if Z.sign k>=0 then first else last-1)));
                               terms=List.remove_assoc symbol g.base.terms};
                         count=Z.add g.count (Z.mul (Z.abs k) (Z.of_int (last-1-first)))},w,Z.mul n (Z.of_int count),o)) child.credit in
            (* Rule 3b: at the program frame, trips that start exactly every [period] give each affine data
               window one window per trip, for the idle cadence alone *)
            let trips=if not (cm_root && !idle_trips_on && !validate_resources) || modulus>1 || !residue_classes<>[]
                         || gap_taken () || period_charged || Z.sign early>0 || Z.sign period<0 then []
              else idle_trip_windows symbol first count period child.start child.finish child.ports in
            extra_slack:=Z.add !extra_slack early;
            Fun.protect ~finally:(fun () -> extra_slack:=Z.sub !extra_slack early)
              (fun () -> absorb ?ramp ?mramp ?owner:region_owner ~credit ~trips line at horizon s);
            (match child.first_off with
             | Some off when surely_runs -> note_first (Z.add at off)
             | _ -> ())
          with
          | (Error(code,_,_)) when code<>"TIME_LIMIT" && code<>"STRUCTURE_LIMIT" && gap_taken () ->
            (* A region walked with a gap base was refused: this loop is walked from here on
               exactly as without the rule, which then decides. No partial walk is committed. *)
            actions:=saved_actions;parts:=saved_parts;restore_gap ();
            violations:=saved_violations;
            gap_allowed:=false;
            diag_bump diag_partitions (Printf.sprintf "gap-base-fallback line %d %s" line code);
            region ~modulus first last
          | Residue_split(v,m) when v=symbol && count>1 && m<>modulus ->
            actions:=saved_actions;parts:=saved_parts;
            let m=Z.to_int (Z.lcm (Z.of_int modulus) (Z.of_int m)) in
            diag_bump diag_partitions (Printf.sprintf "residue-%d line %d" m line);
            let restore=snapshot () in
            (try region ~modulus:m first last with
             | Error(code,reason,_) when code<>"TIME_LIMIT" && code<>"STRUCTURE_LIMIT" &&
                 (* a parameter's refusal belongs to its parametric walk (step O2) *)
                 not (starts nonaffine_prefix reason && List.exists is_param (String.split_on_char ','
                   (sub reason (String.length nonaffine_prefix) (String.length reason)))) ->
               (* The classes cannot be merged (for example a trip transfers storage): blocks. *)
               actions:=saved_actions;parts:=saved_parts;restore ();
               Hashtbl.replace no_residue symbol ();
               diag_bump diag_partitions (Printf.sprintf "residue-fallback line %d %s: %s" line code
                 (if String.length reason>90 then String.sub reason 0 90 else reason));
               region first last
             | Split_loop(v,pivot) when v<>symbol && residue_owner v=symbol && first<pivot && pivot<last ->
               (* A range split asked of one residue class of this loop: a quantity of the body
                  (for example a quotient of the index) is uniform in the class below [pivot] and
                  from it on. A class symbol stands for the index itself, so the pivot is a trip
                  of this loop: the region is cut there for every class, and each part is walked
                  again from the plain index, where it asks for its classes again. An exact
                  partition of the trips, as for a split of the plain index: nothing is merged,
                  widened or sampled, and nothing of the abandoned class walk is kept. *)
               actions:=saved_actions;parts:=saved_parts;restore ();
               diag_bump diag_partitions (Printf.sprintf "residue-range-split line %d" line);
               region first pivot;region pivot last)
          | Split_loop(v,pivot) when v=symbol && first<pivot && pivot<last ->
            diag_bump diag_partitions (Printf.sprintf "monus-split line %d" line);
            actions:=saved_actions;
            region first pivot;region pivot last
          | Error("NONUNIFORM_LOOP",reason,_)
              when count>1 && starts nonaffine_prefix reason &&
                List.mem symbol (String.split_on_char ','
                  (sub reason (String.length nonaffine_prefix) (String.length reason))) ->
            (* Exact per-trip values: split this loop only, down to single trips if
               needed. Each region is walked with exact big-integer arguments. *)
            diag_bump diag_partitions (Printf.sprintf "nonaffine line %d" line);
            actions:=saved_actions;
            let middle=first+count/2 in region first middle;region middle last
          | Error("NONUNIFORM_LOOP",reason,_)
              when count>1 && find reason "varies with a loop index" <> None &&
                (try ignore (Str.search_forward (pattern_re (Str.quote symbol ^ "\([^0-9]\|$\)")) reason 0); true
                 with Not_found -> false) ->
            (* A quantity that must be constant (count, span, bound, ...) depends
               on this loop's own index: partition this loop exactly, down to
               single trips if needed, within the partition budget. *)
            diag_bump diag_partitions (Printf.sprintf "varies-split line %d" line);
            actions:=saved_actions;
            let middle=first+count/2 in region first middle;region middle last
          | Error("NONUNIFORM_LOOP",reason,_)
              when count>1 && count<=32 &&
                (reason="nonlinear loop-dependent resource expression" ||
                 starts "loop upper bound varies with a loop index;" reason ||
                 starts "loop lower bound varies with a loop index;" reason) ->
            (* Exact bounded partitioning supports small nested cross-products
               and dependent inner bounds without widening addresses or dropping
               ownership checks. Large
               unsupported loops still refuse, and all retries count toward the
               global structural-work limit. No partial walk is committed. *)
            diag_bump diag_partitions (Printf.sprintf "small-split line %d" line);
            actions:=saved_actions;
            let middle=first+count/2 in region first middle;region middle last
        in Vm_progress.range ("for "^symbol) (hi-lo) (fun () -> region lo hi);
        (* A [0,1] count (the `optional` rule) was charged at its maximum before this rule, unreported. *)
        (match trip_range with
         | Some (l,h) when optional=None -> charge line "loop trip count" charged (Z.of_int (max 0 (l-lo))) (Z.of_int (h-lo))
         | _ -> ());
        (* The loop ends with its last region: that end becomes the base when every earlier
           statement and region has ended by then. *)
        (match !parts with
         | (at,horizon,exact) :: earlier ->
           let before=List.fold_left (fun a (s,h,_) -> Z.max a (Z.add s h)) before earlier in
           advance line ~before at (exact_at at) (match exact with Some w->w | None->Symsum.of_z horizon) horizon
         | [] -> ())))
    else (
      if node.children<>[] || not(starts "@" text) then fail line "STATEMENT" ("unsupported statement: "^sub text 0 (min 100 (String.length text)));
      let (time,exact_start,deadline),tail=
        let re=pattern_re "[ \t]+\\(ns\\|us\\|µs\\|ms\\|s\\)[ \t]+" in
        (* The time's unit is the first unit word after a complete expression. A name of the
           expression can be spelt like a unit (a loop index `s`: `@(... T[i - s + 2] ...) ns`);
           the first unit word was taken wherever it stood, the expression was cut there and
           refused as incomplete. A cut whose expression parses is the one taken before, so a
           statement that was read is read the same way; where no cut parses, the first one
           stands with its refusal. At most one cut parses (formalrv-53's review): a word inside
           an expression follows an operator, an opening bracket, `<`, `.`, `,` or `(Σ`, so the
           text before it is not an expression. That rests on the grammar having no juxtaposition
           (`2 s` is not a product) and must be looked at again if it ever gets one. *)
        let unit_word from = match (try Some (Str.search_forward re text from) with Not_found -> None) with
          | Some at -> Some (at,Str.matched_group 1 text,Str.match_end ())
          | None -> None in
        let first=match unit_word 1 with Some c -> c | None -> fail line "TIMESTAMP" "expected @expression ns instruction" in
        let rec complete = function
          | None -> first
          | Some ((at,_,_) as c) ->
            if (try ignore (expression line (trim (sub text 1 at))); true with Error _ -> false) then c
            else complete (unit_word (at+1)) in
        let at,unit,after=complete (Some first) in
        let stamp=sub text 1 at^" "^unit in
        let start=try `Fixed (qvalue_z line env bounds "ns" stamp) with
          | (Error("NONUNIFORM_LOOP",_,_) | Split_loop _) as original when has_base () ->
            (* A start that varies with a loop symbol after a base: base + c, exact. Without a
               base the existing rules apply unchanged. *)
            (try `Sym (seval line env bounds (quantity line "ns" stamp)) with Error _ -> raise original)
          | (Error("NONUNIFORM_LOOP",_,_) | Split_loop _) as original ->
            (* One value over the whole region is a fixed time. *)
            (match (try let lo,hi=sinterval line bounds (seval line env bounds (quantity line "ns" stamp)) in
                        if Q.equal lo hi && Z.equal (Q.den lo) Z.one then Some (Q.num lo) else None
                    with Error _ | Symsum.Unsupported _ -> None) with
             | Some t -> `Fixed t
             | None ->
               (* Gap base. The start is affine in the index of an enclosing `every` loop whose
                  region is being walked with that index symbolic, and no statement of this frame
                  has moved a base. If the frame already has work laid at fixed (exact) times, and
                  that work, with every record write and decode it completes, has ended by this
                  start at every point of the region, then the start is the end of an idle
                  interval of varying length that begins at the frame's clock: by the timing-base
                  rule its end becomes the base, laid at its upper bound over the region, and
                  this statement is declared from it with offset 0. Later statements are placed
                  by the existing base rules. In every other case the loop is partitioned as
                  before. *)
               (match original with
                | Split_loop (v,_) when List.mem (v,List.length stack) !gap_ok && !events<>[] ->
                  (match (try
                      let a=eval line env bounds (quantity line "ns" stamp) in
                      if not (match a.terms with [v',_] -> v'=v | _ -> false) then None else
                      let tp=poly_of_affine a in
                      let lo,hi=sinterval line bounds tp in
                      let lo=q_floor lo and hi=q_ceil hi in
                      if Z.geq lo !finish && Z.sign !finish>=0
                         && List.for_all (fun r -> r.rkind<2 || Z.leq r.rtime lo) !recs
                      then Some (tp,lo,hi) else None
                    with Error _ | Split_loop _ | Residue_split _ | Symsum.Unsupported _ | Not_found -> None) with
                   | Some (tp,lo,hi) ->
                     bases:=(tp,hi) :: !bases; inexact:=false;
                     first_moved:=Some (match !first_moved with Some t -> Z.min t lo | None -> lo);
                     gap_hits:=v :: !gap_hits;
                     diag_bump diag_partitions (Printf.sprintf "gap-base line %d" line);
                     `Sym tp
                   | None -> raise original)
                | _ -> raise original)) in
        place line start,trim(sub text after (String.length text)) in
      if starts "call " tail then (
        structured:=true;
        let name,args=split_at line (sub tail 5 (String.length tail)) "(" in
        (* The compiler keeps the direction visible: `call uncompute g(...)`
           runs the generated inverse gadget, which the listing declares as !rev!g. *)
        let name=if starts "uncompute " name then "!rev!"^trim(sub name 10 (String.length name)) else name in
        if not(ends ")" args) then fail line "CALL" "missing )";
        let g=match List.assoc_opt name source.gadgets with Some g->g|None->fail line "UNKNOWN_GADGET" name in
        let abstracted=ref [] in
        let table_args=ref [] in
        let plain_args=ref [] in
        let args=List.mapi(fun index text->
          try (table_blocked:=None; value line env bounds text) with
          | Error("NONUNIFORM_LOOP",reason,_) when starts nonaffine_prefix reason &&
              not (List.exists is_param (String.split_on_char ','
                (sub reason (String.length nonaffine_prefix) (String.length reason)))) ->
            if Hashtbl.mem exact_call_lines (line,reason) then raise (Error("NONUNIFORM_LOOP",reason,line));
            let lo,hi=range_eval_z line env bounds (expression line text) in
            let symbol=Printf.sprintf "%s%d.%d.%s" abstract_prefix line index
              (Digest.to_hex (Digest.string (Z.to_string lo^","^Z.to_string hi))) in
            Hashtbl.replace abstract_bounds symbol (lo,hi);
            abstracted:=reason:: !abstracted;
            plain_args:=(symbol,reason):: !plain_args;
            {c=Z.zero;terms=[symbol,Z.one]}
          | (Split_loop _ | Error("NONUNIFORM_LOOP",_,_)) as original when abstract_tables && !table_blocked<>None ->
            (* Rule E. The argument reads a table at an index that varies over the region (or a
               universally bounded table): it is bound to a symbol ranging over the interval of the
               argument's values, as the nonaffine arguments above. Declined (the failure stands,
               as without the rule) unless every read's index is affine in plain loop symbols of the
               region, and the interval of the whole argument can be taken. *)
            let e=expression line text in
            let rec reads acc = function
              | Table (n,i) -> reads ((n,i)::acc) i
              | Bin (_,a,b) -> reads (reads acc a) b
              | TableMax _ | Sum _ -> raise Exit
              | N _ | Large _ | V _ -> acc in
            let plain v = String.length v>5 && String.sub v 0 5="loop#" && not (String.contains v '%')
              && List.mem_assoc v bounds in
            let described=(try
                let rs=reads [] e in
                if rs=[] then raise Exit;
                let rs=List.map (fun (n,i) ->
                  let a=eval line env bounds i in
                  if not (List.for_all (fun (v,_) -> plain v) a.terms) then raise Exit;
                  let l,h=interval_affine line bounds a in
                  let l,h=match !relational_range line bounds a with Some (rl,rh)->Z.max l rl,Z.min h rh | None->l,h in
                  (n,Hashtbl.mem bounded_tables n,a,l,h)) rs in
                let lo,hi=range_eval_z line env bounds e in
                Some (rs,lo,hi)
              with Exit | Error _ | Split_loop _ | Residue_split _ | Not_found | Match_failure _ -> None) in
            (match described with
             | None -> raise original
             | Some (rs,lo,hi) ->
               let symbols=List.sort_uniq compare (List.concat_map (fun (_,_,(a:affine),_,_) -> List.map fst a.terms) rs) in
               let reason=nonaffine_prefix^String.concat "," symbols in
               (* an explicit table that does not vary is read exactly; a declined line stays declined *)
               if (symbols=[] && not (List.exists (fun (_,b,_,_,_) -> b) rs)) || Hashtbl.mem exact_call_lines (line,reason) then raise original;
               let symbol=Printf.sprintf "%s%d.%d.table.%s" abstract_prefix line index
                 (Digest.to_hex (Digest.string (Z.to_string lo^","^Z.to_string hi))) in
               Hashtbl.replace abstract_bounds symbol (lo,hi);
               abstracted:=reason:: !abstracted;
               table_args:=(index,symbol,reason,symbols<>[],original,rs,lo,hi):: !table_args;
               {c=Z.zero;terms=[symbol,Z.one]}))(split(sub args 0 (String.length args-1))) in
        if List.length args<>List.length g.formals then fail line "ARITY" ("wrong argument count for "^name);
        let lifted=ref [] in
        let args=let symbolic=symbolic_formals (fun n -> List.assoc_opt n source.gadgets) g in List.mapi (fun index (a:affine) ->
          let f=List.nth g.formals index in
          if a.terms<>[] && List.mem f symbolic && mentions_name f g.span_text
             && not (List.exists (fun (v,_) -> starts abstract_prefix v || is_param v) a.terms) then (
            let lo,hi=interval_affine line bounds a in
            let lo,hi=match !relational_range line bounds a with
              | Some (l,h)->Z.max lo l,Z.min hi h | None->lo,hi in
            let symbol=Printf.sprintf "%s%d.%d.lift.%s" abstract_prefix line index
              (Digest.to_hex (Digest.string (Z.to_string lo^","^Z.to_string hi))) in
            Hashtbl.replace abstract_bounds symbol (lo,hi);
            lifted:=(symbol,poly_of_affine a) :: !lifted;
            {c=Z.zero;terms=[symbol,Z.one]})
          else a) args in
        (* Retained self calls terminate only when one fixed scalar position
           decreases strictly along the whole active chain. Never switch rank
           coordinates between edges, and never infer decrease from samples of
           an abstract loop index. Cached summaries still pass this entry check. *)
        let ranks=match stack with
          | (parent,previous,candidates)::_ when parent=name ->
              let smaller i = let before=List.nth previous i and after=List.nth args i in
                before.terms=[] && after.terms=[] &&
                Z.sign after.c>=0 && Z.lt after.c before.c in
              let remaining=List.filter smaller candidates in
              if remaining=[] then fail line "RECURSION"
                ("recursive gadget "^name^" lacks a consistently decreasing concrete natural parameter");
              remaining
          | _ when List.exists(fun(parent,_,_)->parent=name) stack ->
              fail line "RECURSION" ("mutual recursion is unsupported: "^name)
          | _ -> List.init (List.length args) Fun.id in
        if List.length stack>=256 then (try fail line "RECURSION_LIMIT" "more than 256 active gadget calls"
          with Error _ as e -> local_limit_raise "RECURSION_LIMIT" line e);
        let local=List.combine g.formals args @ source.env in
        let bounds=relevant_bounds bounds (List.map snd source.env @ args) in
        (* Rule E: the call is kept only if it was admitted whole and its summary is free of the
           interval symbols (no address, record cell, obligation or span depends on the table
           value: above this call the symbol would stand for one value across the trips of the loop
           that owns the index, where each trip has its own). Otherwise it is declined: the loop
           that owns the index receives the request the read made without the rule (its partition,
           down to single trips where the read is exact and every check is made again; the former
           refusal for a universally bounded read), and the line is not tried again. A request
           addressed to an enclosing parametric walk or loop passes unchanged. *)
        (* Fix F. An interval symbol of a non-affine argument stands for one value inside the
           call, but for a different value on each trip of the loop that owns the operand. A
           summary that still mentions it (an address, a record cell, an obligation, a span)
           would be repeated by that loop as if the value were the same on every trip: its
           cross-trip checks translate a site by the loop coefficient only. Such a call is not
           kept: the existing exact fallback partitions the owning loop to single trips, where the
           argument is a number. *)
        let symbol_guard run = match !plain_args with
          | [] -> run ()
          | pargs ->
            let ((_,(child:summary)) as r)=run () in
            let leaked=List.filter (fun (sym,_) ->
              let aff (a:affine) = List.mem_assoc sym a.terms in
              let site (x:site) = aff x.base || (match x.top with Some t -> aff t | None -> false) in
              let poly q = List.mem sym (poly_symbols [] q) in
              let p=child.ports in
              List.exists site (p.borrowed @ p.returned @ p.consumed @ p.private_names @ p.unwindowed @ child.cimp)
              || List.exists (fun (x,_,_) -> site x) p.windows
              || List.exists (fun (x,_) -> site x) (p.rreads @ p.rraw) || List.exists (fun (x,_) -> site x) (p.rwrites @ p.rdecodes)
              || List.exists (fun (x,_) -> site x) child.cexp
              || List.exists (fun (_,b,_) -> aff b) child.obligations
              || (match child.exact with Some q -> poly q | None -> false)
              || (match child.select with Some (q,arms) -> poly q || List.exists (fun (_,w) -> poly w) arms | None -> false)) pargs in
            (match leaked with
             | [] -> r
             | (_,reason)::_ ->
               Hashtbl.replace exact_call_lines (line,reason) ();
               diag_bump diag_partitions ("abstract-summary-fallback "^name);
               raise (Error("NONUNIFORM_LOOP",reason,line))) in
        let table_guard run = match !table_args with
          | [] -> run ()
          | targs ->
            (* what a refused attempt taught the walk heuristics is forgotten with it *)
            let keep t = let c=Hashtbl.copy t in fun () -> Hashtbl.reset t; Hashtbl.iter (Hashtbl.replace t) c in
            let forget=[keep param_failures; keep param_successes; keep param_excluded] and forget_wide=keep wide_failed
            and forget_profile=keep profile_failed in
            let mine v = List.exists (fun (_,s,_,_,_,_,_,_) -> s=v) targs in
            let decline cls why =
              diag_bump diag_partitions (Printf.sprintf "table-argument-declined line %d %s: %s" line name why);
              List.iter (fun (index,_,_,_,_,rs,_,_) -> List.iter (fun (n,_,_,_,_) ->
                let key=(line,name,index,n,cls) in
                Hashtbl.replace table_argument_declined key (1+Option.value ~default:0 (Hashtbl.find_opt table_argument_declined key))) rs) targs;
              List.iter (fun (_,_,reason,_,_,_,_,_) -> Hashtbl.replace exact_call_lines (line,reason) ()) targs;
              List.iter (fun f -> f ()) forget; forget_wide (); forget_profile ();
              (* the failure the first such argument met without the rule: the same partition follows *)
              let (_,_,_,_,original,_,_,_)=List.nth targs (List.length targs-1) in raise original in
            let others reason = starts nonaffine_prefix reason &&
              (let names=String.split_on_char ',' (sub reason (String.length nonaffine_prefix) (String.length reason)) in
               names<>[""] && List.for_all (fun v -> is_param v || List.mem_assoc v bounds) names) in
            (match run () with
             | ((_,(child:summary)) as r) ->
               let aff (a:affine) = List.exists (fun (v,_) -> mine v) a.terms in
               let site (x:site) = aff x.base || (match x.top with Some t -> aff t | None -> false) in
               let poly q = List.exists mine (poly_symbols [] q) in
               let p=child.ports in
               if List.exists site (p.borrowed @ p.returned @ p.consumed @ p.private_names @ p.unwindowed @ child.cimp)
                  || List.exists (fun (x,_,_) -> site x) p.windows
                  || List.exists (fun (x,_) -> site x) (p.rreads @ p.rraw) || List.exists (fun (x,_) -> site x) (p.rwrites @ p.rdecodes)
                  || List.exists (fun (x,_) -> site x) child.cexp
                  || List.exists (fun (_,b,_) -> aff b) child.obligations
                  || (match child.exact with Some q -> poly q | None -> false)
                  || (match child.select with Some (q,arms) -> poly q || List.exists (fun (_,w) -> poly w) arms | None -> false)
               then decline "summary depends on the table value" "the summary depends on the table value";
               List.iter (fun (index,_,_,_,_,rs,lo,hi) ->
                 List.iter (fun (n,_,_,il,ih) ->
                   let use=Printf.sprintf "call argument %d (%s of %s)" index (List.nth g.formals index) name in
                   charge line use [n] lo hi;
                   Hashtbl.replace table_argument_index (n,line,use) (match Hashtbl.find_opt table_argument_index (n,line,use) with
                     | Some (a,b) -> Z.min a il,Z.max b ih | None -> il,ih)) rs) targs;
               diag_bump diag_partitions (Printf.sprintf "table-argument line %d %s" line name);
               r
             | exception (Split_loop (v,_)) when mine v -> decline "sign depends on the table value" "a sign depends on the table value"
             | exception (Error(code,reason,_) as e) when code<>"TIME_LIMIT" && code<>"STRUCTURE_LIMIT" ->
               if code="NONUNIFORM_LOOP" && others reason then raise e else decline ("refused under the abstraction: "^code) (code^": "^(if String.length reason>70 then String.sub reason 0 70 else reason))) in
        let duration,child=table_guard (fun () -> symbol_guard (fun () -> with_fresh_frame (fun () ->
        let duration,span_p=try let d=constant_z line "gadget span" (eval line local bounds g.span) in d,Symsum.of_z d with
          | Error("NONUNIFORM_LOOP",_,_) | Split_loop _ ->
            let sp=seval line local bounds g.span in
            (* A span is natural by the language; the interval's lower end is not a verdict (N2). *)
            let _,hi=sinterval line bounds sp in
            let d=q_ceil hi in
            (* F5: where the interval's upper end exceeds the gadget's runtime contract, take the
               span's largest value over the region's points instead (an interval of a table read
               at a table-valued index covers the whole table). It is still an upper bound of the
               span at every point, so every use of [duration] (budget, layout, base, clipping)
               stays an upper bound; it is computed only where the interval would refuse. *)
            let d=match List.assoc_opt name source.specs with
              | Some spec when List.mem_assoc "runtime" spec ->
                (match (try Some (spec_runtime line local bounds spec) with Error _ -> None) with
                 | Some limit when Z.gt d limit ->
                   (match domain_max line bounds sp with
                    | Some m when Z.lt (q_ceil m) d -> diag_bump diag_partitions (Printf.sprintf "span-pointwise line %d" line); q_ceil m
                    | _ -> d)
                 | _ -> d)
              | _ -> d in
            d,sp in
        (* The full abstract environment is the cache key. Address-dependent
           expressions are not erased speculatively. One symbolic loop invokes
           this once regardless of its trip count. *)
        let compute bounds =
        (* The key holds whether the walk is speculative (parametric or whole-range), as the arm
           memo's does: the contract step checks and measures otherwise there. *)
        let key=(if !speculation>0 then name^"\000speculative" else name),local,bounds in
        match gen_find summaries summaries_old_t key with
          | Some s->incr cache_hits;s
          | None->match (if Sys.getenv_opt "FORMALRV_VM_NO_REUSE"=Some "1" then None
                         else translate_template line bounds g args) with
          | Some s->
            (* A reused template is the measurement of the same body at another placement: its
               contract is evaluated at these arguments, as for a walked body. *)
            let s=apply_contract name line local bounds duration s in
            incr cache_hits;incr cache_adds;gen_add summaries summaries_old_t key s;s
          | None->
            let s=match diag_timed ("param "^name) (fun () -> param_walk line stack bounds g name args ranks !abstracted) with
              | Some s->s
              | None->
              diag_bump diag_walks name;
              (try diag_timed ("exact "^name) (fun () -> walk ((name,args,ranks)::stack) local bounds g.body) with
              | Error(("NONUNIFORM_LOOP"|"REGISTER_BOUNDS"),_,_) as e when !abstracted<>[] && !table_args<>[] -> raise e
              | Split_loop(v,_) as e when !table_args<>[] && starts abstract_prefix v -> raise e
              | Error(("NONUNIFORM_LOOP"|"REGISTER_BOUNDS"),_,_) when !abstracted<>[] ->
                Hashtbl.replace exact_call_lines (line,List.hd !abstracted) ();
                (* The callee needs an exact value: fall back to exact per-trip
                   partitioning of the loop that owns the original operand.
                   A register bound refuted only by the abstracted argument's
                   interval is checked again with the exact per-trip values. *)
                diag_bump diag_partitions ("abstract-fallback "^name);
                raise (Error("NONUNIFORM_LOOP",List.hd !abstracted,line))
              | Split_loop(v,_) when !abstracted<>[] && starts abstract_prefix v ->
                Hashtbl.replace exact_call_lines (line,List.hd !abstracted) ();
                (* A split on an abstracted argument has no owning loop inside the
                   callee; route it to the same exact fallback. *)
                diag_bump diag_partitions ("abstract-split-fallback "^name);
                raise (Error("NONUNIFORM_LOOP",List.hd !abstracted,line))) in
            if s.minimum<0 && not !validate_resources then fail line "UNBALANCED_RELEASE" (name^": releases borrowed/unallocated storage; call needs a closed allocation boundary");
            (* Fixed spans compare as numbers; a span that varies is compared exactly, point by
               point, below (the numeric upper bounds of two varying spans are not comparable). *)
            if Symsum.is_const span_p && s.exact=None && Z.gt s.finish duration then fail line "CALL_SPAN"
              (Printf.sprintf "%s: reservation %s exceeds limit %s" name (Z.to_string s.finish) (Z.to_string duration));
            (* The callee must end within its declared span at every point of the region, not only
               at the extremes: compare the exact spans where either varies. *)
            if not (Symsum.is_const span_p) || s.exact<>None then (
              let used=match s.exact with Some w->Symsum.add (Symsum.of_z s.start) w | None->Symsum.of_z s.finish in
              let lo,_=sinterval line bounds (Symsum.sub span_p used) in
              if Q.sign lo<0 && not (domain_nonnegative line bounds (Symsum.sub span_p used)) then fail line "CALL_SPAN"
                (Printf.sprintf "%s: may run past its declared span (by up to %s ns)" name (Q.to_string (Q.neg lo))));
            let measured=s in
            let s=apply_contract name line local bounds duration measured in
            incr cache_adds;gen_add summaries summaries_old_t key s;
            (* The template keeps the measurement, not the charged contract. *)
            if offset_shape g g.span_text<>None && not(Hashtbl.mem templates name) then
              Hashtbl.replace templates name {targs=List.combine g.formals args;tbounds=bounds;tsummary=measured};
            s in
        let wide=List.map (fun ((v,r) as b)->match Hashtbl.find_opt loop_ranges v with
          | Some f when f<>r->(v,f) | _->b) bounds in
        (* A wide walk refused by a partition request of an index at a pivot (a wire's block
           changes there) is tried again on the side of the pivot that holds this call's range:
           a region still wider than the call's, and the same for every call on that side, so its
           summary is found again where the narrow one would be walked anew. Speed only: a region
           that contains the call's is what a wide walk is. *)
        let clip wide (v,pivot) =
          match List.assoc_opt v bounds, List.assoc_opt v wide with
          | Some (nl,nh), Some (wl,wh) ->
            let side=if nh<pivot && wl<pivot then Some (wl,min wh (pivot-1))
              else if nl>=pivot && pivot<=wh then Some (max wl pivot,wh) else None in
            (match side with
             | Some r when r<>(wl,wh) -> Some (List.map (fun ((x,_) as b) -> if x=v then (x,r) else b) wide)
             | _ -> None)
          | _ -> None in
        let rec attempt wide tries =
          if wide=bounds then compute bounds else
          match Hashtbl.find_opt wide_failed (name,local,wide) with
          | Some (Some split) -> (match clip wide split with
              | Some w when tries>0 -> attempt w (tries-1)
              | _ -> compute bounds)
          | Some None -> compute bounds
          | None ->
            (try (incr speculation; match compute wide with v -> decr speculation; v | exception e -> decr speculation; raise e)
             with
             | Split_loop (v,pivot) when tries>0 && clip wide (v,pivot)<>None ->
               Hashtbl.replace wide_failed (name,local,wide) (Some (v,pivot));
               diag_bump diag_partitions ("wide-clip "^name);
               attempt (Option.get (clip wide (v,pivot))) (tries-1)
             | Error _ | Split_loop _ | Not_found | Exit ->
               Hashtbl.replace wide_failed (name,local,wide) None;
               diag_bump diag_partitions ("wide-fallback "^name);
               compute bounds) in
        let child=attempt wide 1 in
        (duration,span_p),child))) in
        let duration,span_p=duration in
        let span_p=List.fold_left (fun p (s,a) -> Symsum.subst s a p) span_p !lifted in
        within line deadline span_p;
        let before= !finish in
        (* Within the declared span, which CALL_SPAN checked at every point. *)
        let clip x=Z.min x duration in
        let child={child with ports=strip_cuts child.ports} in
        let ports={child.ports with windows=List.map (fun (s,f,l)->(s,clip f,clip l)) child.ports.windows;
          rreads=List.map (fun (s,(x,y))->(s,(clip x,clip y))) child.ports.rreads;rraw=List.map (fun (s,(x,y))->(s,(clip x,clip y))) child.ports.rraw;
          rwrites=List.map (fun (s,x)->(s,clip x)) child.ports.rwrites;rdecodes=List.map (fun (s,x)->(s,clip x)) child.ports.rdecodes;
          fw=List.map (fun (a,b)->(clip a,clip b)) child.ports.fw;
          pf=pf_map Fun.id clip child.ports.pf} in
        absorb ~credit:child.credit line time duration {child with calls=Z.succ child.calls;exact=None;ports};
        (* Rule 4b: a call of the round body over the whole data block j measures every check of block j,
           so over the call's window on the block's first qubit block j's background round is not needed:
           its load in the rates of a round is taken off this frame's profile there. That qubit is the
           call's alone over the window (the qubit checker), so a block is credited at most once at any
           instant. Not for a block named symbolically, unaligned or outside the data register, and not
           where this frame's times may run earlier than laid (a moved base or a charged period). *)
        (match !round_credit,args with
         | Some (rb,bq,blocks,load),[a] when name=rb && a.terms=[] && Z.sign a.c>=0 && Z.sign (slack_now ())=0
             && Z.equal (Z.rem a.c (Z.of_int bq)) Z.zero && Z.lt (Z.div a.c (Z.of_int bq)) (Z.of_int blocks) ->
           let holds ((x:site),f,l)=x.reg="data" && x.base.terms=[] && Z.leq x.base.c a.c
             && Z.lt a.c (Z.add x.base.c x.count) && Z.lt f l in
           (* the call's data sites, merged, are the block exactly: [j bq, (j+1) bq) *)
           let data=List.filter (fun (x:site) -> x.reg="data")
               (List.map (fun (x,_,_)->x) ports.windows @ ports.unwindowed @ ports.borrowed) in
           let exact=data<>[] && List.for_all (fun (x:site) -> x.base.terms=[]) data
             && (match merge_sites line data with
                 | [m] -> Z.equal m.base.c a.c && Z.equal m.count (Z.of_int bq) | _ -> false) in
           (match (if exact then List.filter holds ports.windows else []) with
            | [] -> ()
            | w::ws ->
              let _,f,l=List.fold_left (fun ((_,f,l) as best) ((_,f',l') as w) ->
                  if Z.gt (Z.sub l' f') (Z.sub l f) then w else best) w ws in
              (* only where the call's services are held: [absorb] charges them over the callee's busy
                 window, so outside it nothing of the call's covers the block *)
              let b0,b1=match child.busy with
                | Some (b0,b1) -> let c x=Z.max Z.zero (Z.min x duration) in
                  let b0=c b0 and b1=c b1 in if Z.lt b0 b1 then b0,b1 else Z.zero,duration
                | None -> Z.zero,duration in
              (* Premise of `round_credit` (the machine's, not checked: background maintenance is charged
                 as a rate, not a schedule): the controller runs no background round of a block while a
                 program round holds the block's first qubit, a background round in flight when that
                 window opens being stopped or done by then. *)
              let f=Z.max f b0 and l=Z.min l b1 in
              if Z.lt f l then (
              (* at most the call's own charge, which this frame holds flat over the call's span: the
                 frame's demand never falls below what it was without the call, and the run is charged
                 at least max(load, call) for the block, its real use being the call alone *)
              let off=Array.make (Array.length load) 0 and on=Array.make (Array.length load) 0 in
              List.iter (fun i -> let c=min load.(i) child.services.(i) in off.(i)<- -c; on.(i)<-c) round_credit_services;
              event (Z.add time f) 0 off line; event (Z.add time l) 0 on line))
         | _ -> ());
        (match child.first_off with Some off -> note_first (Z.add time (Z.add child.start off)) | None -> ());
        if List.length stack<=(match Sys.getenv_opt "V44_TRACE_DEPTH" with Some d->int_of_string d | None->1) && Sys.getenv_opt "V44_TRACE"=Some "4" then
          Printf.eprintf "CALL depth %d line %d %s at %s span %s body %s
%!" (List.length stack) line name
            (Z.to_string time) (Z.to_string duration) (Z.to_string (Z.sub child.finish child.start));
        if deadline=None then advance line ~before time exact_start span_p duration)
      else (
        let reads,tail=if (starts "c[" tail || starts "syndrome[" tail || starts "s[" tail || starts "source " tail) && find tail "->"<>None then split_at line tail "->" else "",tail in
        let tail,writes=if find tail "->"<>None then split_at line tail "->" else tail,"" in
        let tail,work=if find tail " with "<>None then split_at line tail " with " else tail,"" in
        let pre,tail=if not(starts "request_magic" tail) && find tail "request_magic"<>None then
          let a,b=split_at line tail "request_magic" in a,"request_magic "^b else "",tail in
        let opcode,rest=match String.index_opt tail ' ' with Some i->let a,b=cut tail i in a,trim b|None->tail,"" in
        if opcode="idle_extract" || opcode="ppm_rotate" then fail line "IMPLEMENTATION_REQUIRED" (opcode^" has no physical implementation/resource contract; cannot assign zero cost");
        let key=match opcode with
          | "H"|"S"|"X"|"Z"|"Sdg"->"gate1q_ns" | "CNOT"|"CZ"|"CY"->"gate2q_ns"
          | "measure"->"measure_ns" | "request_ancilla"->"reset_ns" | "route"->"route_latency_ns"
          | "decode_syndrome"->"decoder_latency_ns" | "request_magic"->"magic_state_latency_ns"
          | "pauli_frame_update"->"pauli_frame_update_ns" | "release_ancilla"->""
          | "parity"->"pauli_frame_update_ns" | "premise"->""
          | _->fail line "OPCODE" ("unsupported opcode "^opcode) in
        let duration=if key="" then 0 else machine key in
        let rest,patch=if (opcode="request_ancilla" || opcode="release_ancilla") && find rest " patch "<>None then
          let a,b=split_at line rest " patch " in a^" "^b,true else rest,false in
        let rest,window=if opcode="decode_syndrome" && find rest " window_ns="<>None then
          let prefix,a=split_at line rest " window_ns=" in
          trim prefix,Some (qvalue line env bounds "ns" a) else rest,None in
        let rest,streamed=if opcode="decode_syndrome" && find rest " streamed"<>None then
          let prefix,after=split_at line rest " streamed" in
          if trim after<>"" then fail line "DECODE_INPUT" "streamed must end the decode";
          if find prefix " input_ns="<>None then fail line "DECODE_INPUT" "a streamed decode has no separate input transfer";
          trim prefix,true else rest,false in
        let rest,stream_bits=if opcode="decode_syndrome" && find rest " bits="<>None then (
          if not streamed then fail line "DECODE_INPUT" "bits= belongs to a streamed decode";
          let prefix,a=split_at line rest " bits=" in
          let n=natural line env bounds "decode bits" (trim a) in
          if n=0 then fail line "DECODE_INPUT" "a streamed decode reads at least one bit";
          trim prefix,Some n) else rest,None in
        let rest,input=if opcode="decode_syndrome" && find rest " input_ns="<>None then
          let prefix,a=split_at line rest " input_ns=" in
          let n=qvalue line env bounds "ns" a in if n=0 then fail line "DURATION" "zero decoder input interval";prefix,Some n else rest,None in
        let duration=add line duration (Option.value ~default:0 input) in
        if window<>None && not streamed then fail line "DECODE_INPUT" "window_ns belongs to a streamed decode";
        (* Rule 1: `pauli_frame_update table <targets>` *)
        let table_update,rest=if opcode="pauli_frame_update" && (rest="table" || starts "table " rest)
          then true,trim (sub rest 5 (String.length rest)) else false,rest in
        if table_update && rest="" then fail line "FRAME_TABLE" "a table update names its targets";
        if table_update && not !frame_table_on then fail line "INTERNAL" "a table update in a listing not read as using the table";
        let parity_bits=ref 0 and magic_state=ref "" and premise_op=ref "" in
        (* the contract serving this request: |CCZ> by factory_ccz and |Y+> by factory_y when declared,
           |AutoCCZ> by factory_autoccz only, otherwise factory *)
        let chosen_factory ()=if !magic_state="state=|CCZ>" && factory_ccz<>None then factory_ccz
          else if !magic_state="state=|AutoCCZ>" then factory_autoccz
          else if !magic_state="state=|Y+>" && factory_y<>None then factory_y else factory in
        let count,operands=if opcode="request_ancilla" || opcode="release_ancilla" then (
          let _,r=split_at line rest "count=" in
          let i=try Str.search_forward(pattern_re "[ \t]+\\(ancilla\\|a\\)\\[")r 0 with Not_found->fail line "ALLOCATION_SHAPE" "ancilla range required" in
          let n=natural line env bounds "allocation count" (sub r 0 i) in
          if n=0 then fail line "COUNT" "allocation/release must have positive count";n,trim(sub r i (String.length r)))
        else if opcode="measure" then (
          if not(starts "basis=X " rest || starts "basis=Z " rest) then fail line "MEASUREMENT_BASIS" "expected basis=X or basis=Z";
          1,trim(sub rest 8 (String.length rest)))
        else if opcode="decode_syndrome" then (
          if not(starts "rounds=" rest) then fail line "COUNT" "decode requires rounds";
          let n=natural line env bounds "decode rounds" (sub rest 7 (String.length rest)) in
          if n=0 then fail line "COUNT" "decode rounds must be positive";decode_rounds:=n;1,"")
        else if opcode="request_magic" then (
          let state,operands=match String.index_opt rest ' ' with Some i->let a,b=cut rest i in a,trim b | None->rest,"" in
          magic_state:=state;
          if not(List.mem state ["state=|T>";"state=|CCZ>";"state=|AutoCCZ>";"state=|Y+>"]) then fail line "MAGIC_STATE" "expected state=|T>, state=|CCZ>, state=|AutoCCZ> or state=|Y+>";
          if pre<>"" && operands<>"" then fail line "OPERAND" "magic output specified twice";
          1,(if pre="" then operands else pre))
        else if opcode="premise" then (
          (* the premise rule: `premise name=NAME <the blocks it acts on> -> <the records it writes>` *)
          if not (starts "name=" rest) then fail line "PREMISE" "premise requires name=NAME";
          let after=sub rest 5 (String.length rest) in
          let nm,ops=match String.index_opt after ' ' with Some i->let a,b=cut after i in a,trim b | None->after,"" in
          if not (premise_name_ok nm) then fail line "PREMISE" "a premise's name is letters, digits and _";
          premise_op:=nm;
          if ops="" then fail line "PREMISE" "a premise names the blocks it acts on";
          1,ops)
        else if opcode="parity" then (
          if not(starts "bits=" rest) then fail line "PARITY" "parity requires bits=N";
          (* N is the text after `bits=` up to the first space. (Until 2026-10-11 the last five
             characters of the statement were dropped first: with a family after N that changes
             nothing, and a bare `parity bits=N` was never read: N of up to four digits raised
             Invalid_argument, five digits were refused EXPRESSION, six or more were read as their
             leading digits.) A bare `parity bits=N` names no family and is refused. *)
          let after=sub rest 5 (String.length rest) in
          let n_text=match String.index_opt after ' ' with Some i->sub after 0 i | None->after in
          if n_text=after then fail line "PARITY" "parity requires its family after bits=N: \xe2\x8a\x95 v < n . (bands \xe2\x88\xa7 mask)";
          parity_bits:=natural line env bounds "parity bits" n_text;
          if !parity_bits=0 then fail line "PARITY" "parity must read at least one record bit";
          1,"")
        else 1,rest in
        let quantum=sites line ~records:false ~fallback:count operands and workspace_sites=sites line ~records:false work in
        if table_update && List.exists (fun (s:site)->Z.sign s.count=0) quantum then fail line "FRAME_TABLE" "a table update target is empty";
        let table_targets=if table_update then quantum else [] in
        let quantum=if table_update then [] else quantum in
        let qubits=site_count_int line quantum and workspace=site_count_int line workspace_sites in
        if (opcode="request_ancilla" || opcode="release_ancilla") && List.exists(fun s->s.reg<>"ancilla")quantum then fail line "ALLOCATION_SHAPE" "allocation/release requires ancilla";
        if (opcode="request_ancilla" || opcode="release_ancilla") && qubits<>count then fail line "ALLOCATION_SHAPE" "count differs from physical range width";
        if List.mem opcode ["H";"S";"X";"Z";"Sdg";"measure"] && qubits<>1 then fail line "ARITY" "one physical qubit required";
        if List.mem opcode ["CNOT";"CZ";"CY"] && qubits<>2 then fail line "ARITY" "two physical qubits required";
        if opcode="route" && qubits<2 then fail line "ARITY" "route requires at least two physical qubits";
        if workspace<>0 && opcode<>"request_magic" then fail line "WORKSPACE" "only request_magic acquires workspace";
        (* Rule 2: the contract of this request declares its supply *)
        let supply_period=if opcode<>"request_magic" then None else (match chosen_factory () with
          | Some spec when List.mem_assoc "output_period" spec -> Some (factory_value line spec "output_period")
          | _ -> None) in
        if List.exists(fun s->s.reg<>"ancilla")workspace_sites then fail line "FACTORY_WORKSPACE" "factory workspace must use ancilla storage";
        let read_sites=sites line ~records:true reads and write_sites=sites line ~records:true writes in
        let nr=site_count_int line read_sites and nw=site_count_int line write_sites in
        if opcode="parity" && (nr=0 || nw<>1) then fail line "PARITY" "parity needs a nonempty read hull and one record output";
        if opcode="parity" && !parity_bits>nr then fail line "PARITY" "parity reads more bits than its read hull holds";
        let nr=if opcode="parity" then !parity_bits else nr in
        let traffic=add line nr nw in
        (* decoder_latency_model: a batch decode lasts F(its input bits) after its input phase *)
        let duration=if opcode<>"decode_syndrome" || streamed then duration else
          (match !decoder_model with
           | None -> duration
           | Some (_,f) -> add line (decoder_model_latency line f traffic) (Option.value ~default:0 input)) in
        if opcode="measure" && nw<>1 then fail line "MEASUREMENT_OUTPUT" "one explicit record output required";
        if opcode<>"measure" && opcode<>"parity" && opcode<>"premise" && nw<>0 then fail line "RECORD_WRITER" "only measurement, record parity and a premise produce records";
        if opcode="decode_syndrome" && (traffic=0 || writes<>"") then fail line "DECODE_INPUT" "decoder requires nonempty record input and no writes";
        if duration=0 && traffic<>0 && opcode<>"premise" then fail line "ZERO_DURATION_TRAFFIC" "release cannot transfer records";
        (* Stage SD: a streamed decode consumes its input while the rounds run: it needs its
           window, and k decoders keep up with N bits over it (docs/design/STREAMED_DECODE.md). *)
        let stream_window=if not streamed then 0 else (match window with
          | Some w -> if w<=0 then fail line "DECODE_INPUT" "a streamed decode's window must be positive"; w
          | None -> (match maintenance_round with
            | Some r when r>0 -> mul line !decode_rounds r
            | _ -> fail line "DECODE_INPUT"
                "a streamed decode needs its input window: window_ns=, or a machine maintenance_round")) in
        let stream_decoders=ref 1 in
        (* decoder_latency_model and a streamed decode: the stream is decoded in jobs of the machine's
           decoder_window_rounds rounds (every round of the decode without it), arriving every
           window x w / rounds ns; the last job's latency F(its bits) follows the last round, and at
           least ceil(F / arrival) decoders run so the jobs keep pace *)
        let stream_latency,stream_jobs=if not streamed then duration,1 else (match !decoder_model with
          | None -> duration,1
          | Some (_,f) ->
            let nbits=Option.value ~default:traffic stream_bits and r=max 1 !decode_rounds in
            let w=match decoder_window_rounds with Some w when w>0 -> min w r | _ -> r in
            let lat=decoder_model_latency line f ((mul line nbits w + r - 1)/r) in
            let arrival=max 1 (mul line stream_window w / r) in
            lat,max 1 ((lat + arrival - 1)/arrival)) in
        let duration=if streamed then stream_latency else duration in
        let duration=match decoder_bandwidth with
          | Some bw when opcode="decode_syndrome" ->
            if bw<=0 then fail line "DECODER_THROUGHPUT" "decoder_bandwidth must be positive";
            let need=(traffic*1000+bw-1)/bw in
            if streamed then (
              let nbits=Option.value ~default:traffic stream_bits in
              let per_window=mul line stream_window bw in
              let k=max stream_jobs ((mul line nbits 1000 + per_window - 1)/per_window) in
              stream_decoders:=k;
              let per=(mul line nbits 1000 + mul line k bw - 1)/(mul line k bw) in
              add line duration (max 0 (per - stream_window)))
            else (let span=Option.value ~default:duration input in
              if need>span then fail line "DECODER_THROUGHPUT" (Printf.sprintf "decode reads %d bits in %d ns, faster than decoder_bandwidth %d bits/us" traffic span bw);
              duration)
          | _ -> (if streamed then stream_decoders:=stream_jobs); duration in
        (* Factory holds (owner decision 2026-10-07): a magic request is held for its own factory's
           latency, not the machine-wide magic_state_latency_ns, which is used only for a contract
           without a latency. *)
        let duration=if opcode<>"request_magic" then duration else (
          let chosen=chosen_factory () in
          match chosen with
          | Some spec when supply_period<>None -> factory_value line spec "delivery"
          | Some spec when List.mem_assoc "latency" spec ->
            let l=factory_value line spec "latency" in if l>0 then l else duration
          | _ -> duration) in
        (* the premise rule: the premise the machine file declares, charged exactly *)
        let premise_spec=if opcode<>"premise" then None else (match List.assoc_opt ("premise."^ !premise_op) source.specs with
          | Some spec -> Some spec
          | None -> fail line "PREMISE_UNDECLARED" ("premise "^ !premise_op^": the listing declares no spec premise."^ !premise_op)) in
        let premise_workspace=match premise_spec with Some spec -> factory_value line spec "workspace_qubits" | None -> 0 in
        let duration=match premise_spec with
          | Some spec -> let l=factory_value line spec "latency" in
            if l<=0 then fail line "PREMISE" "a premise's latency is positive"; l
          | None -> duration in
        let demand=zero() in
        demand.(3)<-(if traffic=0 || streamed then 0 else rate line traffic (Option.value ~default:duration input));
        demand.(5)<-(if opcode="request_ancilla" then rate line qubits duration else if workspace=0 then 0 else rate line workspace duration);
        if key="gate1q_ns" || key="gate2q_ns" then demand.(0)<-1;
        if opcode="decode_syndrome" then demand.(2)<-(if streamed then 0 else 1);
        if opcode="route" then demand.(4)<-rate line qubits duration;
        (match premise_spec with
         | Some spec ->
           if qubits=0 then fail line "PREMISE" "a premise acts on at least one qubit";
           List.iter(fun(i,k)->demand.(i)<-add line demand.(i) (factory_value line spec k))
             [0,"gates";2,"decoders";3,"classical_data_bandwidth";4,"qubit_routing_bandwidth";5,"ancilla_bandwidth"]
         | None -> ());
        if opcode="request_magic" then (
          let chosen=chosen_factory () in
          let spec=match chosen with Some f->f|None->fail line "FACTORY_SPEC" "request_magic needs spec factory" in
          let f=factory_value line spec in
          if qubits=0 || qubits<>f "output_qubits" then fail line "FACTORY_OUTPUT" "output width differs from factory spec";
          (* A supply request names no factory work of its own: the factories' load is carried for the
             whole run ([supply_load]). Workspace a listing does name is charged as written. *)
          if supply_period=None then (
            if workspace=0 || workspace<f "workspace_qubits" then fail line "FACTORY_WORKSPACE" "explicit workspace is below factory spec";
            let latency=f "latency" in if latency=0 || latency>duration then fail line "FACTORY_LATENCY" "factory latency does not fit";
            demand.(1)<-1;
            List.iter(fun(i,k)->demand.(i)<-add line demand.(i) (f k))[0,"gates";2,"decoders";3,"classical_data_bandwidth";4,"qubit_routing_bandwidth"]));
        within line deadline (Symsum.of_int (match supply_period with Some p -> max p duration | None -> duration));
        if streamed then (
          let w=Z.of_int stream_window in
          (* The window reaches back before the decode, past a base that moved: from a lower bound of the
             real start, since earlier statements of this frame are on the clock of the real one *)
          let lower=Z.max Z.zero (Z.sub time (slack_now ())) in
          if Z.lt lower w then fail line "DECODE_WINDOW"
            "a streamed decode's input window may start before its frame";
          let d=zero() in d.(2)<- !stream_decoders;
          interval line (Z.sub lower w) (Z.add (Z.sub time lower) (Z.add w (Z.of_int duration))) 0 d);
        interval line time (Z.of_int duration) 0 demand;
        (* One factory slot over [t, t + P): it extends this frame's finish, so a caller's box over the
           frame's span holds the whole window. *)
        (match supply_period with
         | Some p -> let d=zero() in d.(1)<-1; interval line time (Z.of_int p) 0 d
         | None -> ());
        if duration>0 then note_first time;
        let delta=if opcode="request_ancilla" then qubits else if opcode="release_ancilla" then -qubits else workspace in
        if patch then (
          let bq,mq,load=block_load line in
          if bq<=0 || qubits mod bq<>0 then fail line "MAINTENANCE" "a patch allocation must be whole maintained blocks";
          let blocks=qubits/bq in
          let sign=if opcode="request_ancilla" then 1 else -1 in
          event ~blocks:(sign*blocks) ~q:delta ~qb:delta time (signed_add line delta (sign*blocks*mq)) (Array.map (fun n->sign*blocks*n) load) line)
        else if delta<>0 then event ~q:delta ~qb:(if abs delta>=loc_block then delta else 0) time delta (zero()) line;
        (* the premise rule: a premise's workspace is held over its latency *)
        if premise_workspace>0 then (
          let w=premise_workspace in
          event ~q:w ~qb:(if w>=loc_block then w else 0) time w (zero()) line;
          event ~q:(-w) ~qb:(if w>=loc_block then -w else 0) (Z.add time (Z.of_int duration)) (-w) (zero()) line);
        if !validate_resources then frames:={at_time=time;until=Z.add time (Z.of_int duration);rank=line;at_line=line;owner=0;
          akind=(if opcode="route" then 1 else if key="gate2q_ns" then 2 else 0);
          allocate=(if opcode="request_ancilla" then quantum else workspace_sites);
          borrow=(if opcode="request_ancilla" || opcode="release_ancilla" then [] else quantum);
          release=(if opcode="release_ancilla" then quantum else []);private_frame=[];give=[];take=[];aslack=slack_now ()}::!frames;
        let plain_update= !frame_table_on && opcode="pauli_frame_update" && not table_update && quantum<>[] in
        (* a zero-target update is how a guard's selection is printed: it reads the whole table *)
        let table_read= !frame_table_on && opcode="pauli_frame_update" && not table_update && quantum=[] in
        if !validate_resources && (read_sites<>[] || write_sites<>[] || table_update || plain_update || table_read) then (
          let mask_open=ref false in
          let family ()=Option.map (fun terms->List.concat (List.concat terms))
            (parity_family line ~count:(natural line env bounds "parity terms")
               ~mask:(fun m->try Z.sign (constant_z line "parity mask" (value line env bounds m))<>0
                 with Error _ -> mask_open:=true; true)
               ~band:(sites line ~records:true) rest) in
          (* A parity reads its family member by member (a member whose mask is not a constant is
             taken as read), its members' cells united where they touch: the cells read, at one
             time, with no wider hull (issue #37: a hull read as a need covers cells no member reads). *)
          let members=if opcode="parity" then family () else None in
          let reads_at=if opcode="parity" then Option.value ~default:read_sites (Option.map (merge_sites line) members)
            else read_sites in
          incr absorb_owner;let owner= !absorb_owner in
          if !arms_in<>[] then Hashtbl.replace pfctx owner !arms_in;
          let decode=opcode="decode_syndrome" and stop=Z.add time (Z.of_int duration) in
          if reads_at<>[] then Hashtbl.replace pfstmt owner (not decode,trim reads);
          (* a member taken as read, or the printed hull, may hold cells it does not read (rule U1) *)
          if opcode="parity" && (members=None || !mask_open) then Hashtbl.replace pfloose owner ();
          if opcode="parity" then List.iter (fun s->pfdq:=(s,stop,time,owner):: !pfdq) write_sites;
          List.iter(fun s->recs:={rtime=time;rlast=time;rissue=time;rowner=owner;rrank=owner;rkind=(if decode then 1 else 0);rsite=s;rline=line;rslack=slack_now ()}::!recs;
            if decode then recs:={rtime=stop;rlast=stop;rissue=time;rowner=owner;rrank=owner;rkind=3;rsite=s;rline=line;rslack=slack_now ()}::!recs)reads_at;
          if write_sites<>[] then Hashtbl.replace pfwr owner (trim writes);
          List.iter(fun s->recs:={rtime=stop;rlast=stop;rissue=time;rowner=owner;rrank=owner;rkind=2;rsite=s;rline=line;rslack=slack_now ()}::!recs)write_sites;
          if !reactive_uniform<>[] && !optional=0 then stmt_writes:=List.map (fun s->(s,stop)) write_sites @ !stmt_writes;
          if table_read then
            recs:={rtime=time;rlast=time;rissue=time;rowner=owner;rrank=owner;rkind=0;rsite=frame_cell;rline=line;rslack=slack_now ()}::!recs;
          (* In a listing that uses the table, an update that names targets the old way writes it too. *)
          if table_update || plain_update then (
            recs:={rtime=stop;rlast=stop;rissue=time;rowner=owner;rrank=owner;rkind=2;rsite=frame_cell;rline=line;rslack=slack_now ()}::!recs;
            List.iter (fun (s:site)->if s.reg="ancilla" then
                recs:={rtime=time;rlast=Z.max time (Z.pred stop);rissue=time;rowner=owner;rrank=owner;rkind=1;rsite={s with reg=frame_live_reg};rline=line;rslack=slack_now ()}::!recs) table_targets));
        if !cm_on then (let stop=Z.add time (Z.of_int duration) in
          let reads=if opcode<>"parity" then read_sites else
            match cm_parity_family line env bounds rest with
            | None -> fail line "PARITY_FAMILY" "classical memory: the cells this parity's family reads cannot be bounded"
            | Some family ->
              if not (List.for_all (cm_inside read_sites) family) then incr cm_family_outside;
              List.rev_append (List.rev read_sites) family in
          List.iter (fun s->cacc:=(stop,0,s,stop):: !cacc) reads;
          List.iter (fun s->cacc:=(stop,2,s,stop):: !cacc) write_sites);
        if stack=[] && bounds=[] then actions:={time;stop=Z.add time (Z.of_int duration);order= !seen_nodes;line;kind=opcode;qubits=quantum;work=workspace_sites}::!actions;
        opc:=(let a=Array.copy !opc in
          let bump name=let i=opc_index name in if i>=0 then a.(i)<-Z.succ a.(i) in
          bump opcode;
          if opcode="premise" then (let i=premise_slot !premise_op in if i>=0 then a.(i)<-Z.succ a.(i));
          if opcode="request_magic" then (let s= !magic_state in
            bump ("magic "^(if String.length s>6 then String.sub s 6 (String.length s-6) else s));
            match chosen_factory () with
            | Some spec when List.mem_assoc "error_rate" spec ->
              let i=opc_index "magic error ppq" in
              a.(i)<-Z.add a.(i) (Z.of_int (factory_value line spec "error_rate"))
            | _ -> ());
          if opcode="decode_syndrome" then (let i=opc_index "decoded rounds" in a.(i)<-Z.add a.(i) (Z.of_int !decode_rounds));
          let syndrome_bits l=site_count line (List.filter (fun (x:site)->x.reg="syndrome") l) in
          if write_sites<>[] then a.(pf_syndrome_written)<-Z.add a.(pf_syndrome_written) (syndrome_bits write_sites);
          if opcode="decode_syndrome" then a.(pf_syndrome_decoded)<-Z.add a.(pf_syndrome_decoded) (syndrome_bits read_sites);
          a);
        ops:=Z.succ !ops))) nodes in
  walk_nodes env bounds nodes;
  let summary={(sweep ~bvol:(!bvol) ~qvol:(!qvol) ~qbvol:(!qbvol) ~opc:(!opc) ~profile:(!memory_tails && not (has_base ())) ?lower:!first_moved !events !finish !ops !calls !loops !compressed) with obligations=merge_disjointness (obligation_list pending);
    reach= !reached;envelope= !envelope} in
  let summary=if not !cm_on then summary else (
    (* a program output is read at the program's end *)
    if cm_root then List.iter (fun s->cacc:=(!finish,4,s,!finish):: !cacc) !cm_output_sites;
    let cm_ev,cexp,cimp,ctail=try record_liveness ~root:cm_root bounds !cacc !finish
      with Error _ | Not_found | Invalid_argument _ | Failure _ | Division_by_zero -> cm_fallback ~root:cm_root !cacc !finish in
    let cpk,cpt=classical_sweep ~from:ctail (List.rev_append (List.rev cm_ev) !cevents) in
    if Sys.getenv_opt "FORMALRV_VM_CM_TRACE"=Some "1" then Printf.eprintf "CM frame line %d root=%b finish=%s peaks=%s tail=%s from %s accesses=%d exports=%d imports=%d\n%!"
      (match nodes with n::_->n.line | []->0) cm_root (Z.to_string !finish)
      (String.concat "/" (Array.to_list (Array.map Z.to_string cpk))) (String.concat "/" (Array.to_list (Array.map Z.to_string cpt)))
      (Z.to_string ctail) (List.length !cacc) (List.length cexp) (List.length cimp);
    {summary with cpk;cpt;ctail;cexp=cm_hull_exports cexp;cimp}) in
  let summary=match !only_case with
    | Some c when !statements=1 -> {summary with select=Some c}
    | _ -> summary in
  (* Rule 4: the credit of this frame, the sum over the spans that are cuts (every other span ends
     by its start or starts at its end) of their credit; only for a frame with no inexact end and no
     slack.  Statements laid from a moved or inherited base keep their order, overlaps and gaps exact
     (CHAIN refuses one declared from an older base that could run past a newer one), so the laid
     relations of two spans are their relations at every point of the region; a guard of varying
     span claims nothing (its real span may be shorter than laid). *)
  let credit=
    if !reactive_uniform=[] || !reactive_off || not !spans_exact || !inexact then [] else
    let sp=Array.of_list !spans in
    let base=match !events with [] -> Z.zero | _ -> List.fold_left (fun m (e:event) -> Z.min m e.at) (List.hd !events).at !events in
    (* spans with claims, in order of start; a span overlapping one taken already is passed over, so the
       ones taken are disjoint and a skipped one's moves compose *)
    let cands=List.sort (fun (_,(l1,_,_,_)) (_,(l2,_,_,_)) -> Z.compare l1 l2)
        (List.filter (fun (_,(_,_,c,_)) -> c<>[]) (List.mapi (fun i x -> i,x) (Array.to_list sp))) in
    let acc=ref [] and last=ref None in
    List.iter (fun (i,(lo,hi,c,own)) ->
      if (match !last with Some h -> Z.geq lo h | None -> true) then (
        last:=Some hi;
        (* what a skip can free at this level: the span's end less the latest end of another span that
           starts before it (that one is not moved); everything starting at the end or later moves *)
        let latest=ref None in
        Array.iteri (fun j (lo',hi',_,_) -> if j<>i && Z.lt lo' hi then
          latest:=Some (match !latest with Some m -> Z.max m hi' | None -> hi')) sp;
        let room=ref (match !latest with Some m -> Z.max Z.zero (Z.sub hi m) | None -> hi) in
        List.iter (fun ((g:site),w,n,o) ->
          (* the freed region starts at lo + o inside the span: what moves there must meet nothing of
             another span or another owner's record that is still open then. Every other span that
             starts before this one ends has ended by lo + o, and every record event of another owner
             issued before the end is complete by lo + o (writes, decodes and reads alike) *)
          let free=Z.add lo o in
          let clear=Array.for_all (fun x -> x)
              (Array.mapi (fun j (lo',hi',_,_) -> j=i || Z.geq lo' hi || Z.leq hi' free) sp)
            && List.for_all (fun (r:rec_event) -> r.rowner=own || Z.geq r.rissue hi || Z.leq (Z.max r.rtime r.rlast) free) !recs in
          let w'=if clear then Z.min w (Z.fdiv !room n) else Z.zero in
          if Z.sign w'>0 then (acc:=(g,w',n,Z.sub free base):: !acc; room:=Z.sub !room (Z.mul n w'))) c)) cands;
    !acc in
  let summary={summary with credit;first_off=Option.map (fun t->Z.max Z.zero (Z.sub t summary.start)) !first_bound} in
  (* The frame ends at base + (latest laid end - its laid position); it starts at its earliest
     event, exact through the inherited base. *)
  let summary=match newest () with
    | (b,lb) when not !inexact ->
      let start_p=match inherited with
        | Some (ib,ilb) -> Symsum.add ib (Symsum.of_z (Z.sub summary.start ilb))
        | None -> Symsum.of_z summary.start in
      let span=Symsum.sub (Symsum.add b (Symsum.of_z (Z.sub (Z.max !finish lb) lb))) start_p in
      {summary with exact=(if Symsum.is_const span then None else Some span)}
    | _ -> summary in
  if not !validate_resources then summary else
  (* A read and a later write that overlap only through a parametric base alias: assumed
     disjoint here, checked at instantiation. *)
  (* Kept merged as they arrive: per kind and per symbolic part X of (write base - read base), the
     union of the forbidden intervals of X, which is all [merge_disjointness] keeps of them (a
     pair forbids [1 - write width - c, read width - 1 - c], c the constant of the difference).
     One entry per pair of sites, merged only at the end of the frame, held gigabytes on a
     gadget of a million statements. *)
  let disjoint : (string * (string * Z.t) list, Z.t ZMap.t ref) Hashtbl.t=Hashtbl.create 4 in
  let forbid lo hi m =
    (* [m]: disjoint intervals lo -> hi, no two touching; the result has [lo, hi] as well *)
    let lo,hi,m=match ZMap.find_last_opt (fun k -> Z.leq k lo) m with
      | Some (k,h) when Z.geq h (Z.pred lo) -> k,Z.max h hi,ZMap.remove k m
      | _ -> lo,hi,m in
    let rec absorb hi m=match ZMap.find_first_opt (fun k -> Z.geq k lo) m with
      | Some (k,h) when Z.leq k (Z.succ hi) -> absorb (Z.max hi h) (ZMap.remove k m)
      | _ -> hi,m in
    let hi,m=absorb hi m in
    ZMap.add lo hi m in
  let defer_kind kind (r:site) (w:site) =
    if r.reg=w.reg && (has_param r.base || has_param w.base) && r.base.terms<>w.base.terms then (
      let d=combine 0 (-1) w.base r.base in
      let lo=Z.sub (Z.sub Z.one w.count) d.c and hi=Z.sub (Z.pred r.count) d.c in
      if Z.leq lo hi then (
        let cell=match Hashtbl.find_opt disjoint (kind,d.terms) with
          | Some cell -> cell
          | None -> let cell=ref ZMap.empty in Hashtbl.replace disjoint (kind,d.terms) cell; cell in
        (* most pairs repeat an interval already covered *)
        (match ZMap.find_last_opt (fun k -> Z.leq k lo) !cell with
         | Some (_,h) when Z.geq h hi -> ()
         | _ -> cell:=forbid lo hi !cell));
      true)
    else false in
  if cm_root && idle_period<>None then root_frame_actions:=Some !frames;
  let ports=check_records ~defer_overlap:(defer_kind "D")
      ~pf:{pf_root=cm_root;pf_stmt=pfstmt;pf_loose=pfloose;pf_wr=pfwr;pf_whole=pfwhole;pf_needs= !pfneeds;pf_dq= !pfdq;pf_gw= !pfgw;pf_ctx=pfctx} bounds !recs
      (check_frame ~defer_overlap:(defer_kind "E") bounds !frames) in
  (* Rule 1: an ancilla target's read port.  Inside a block this frame holds at that time, it is
     answered here.  Apart from everything this frame allocates or frees, it goes on to the caller.
     Anything else is refused: the check an ordinary operand gets from its borrow. *)
  let ports=if not !frame_table_on then ports else (
    let live,others=List.partition (fun ((s:site),_)->s.reg=frame_live_reg) ports.rraw in
    if live=[] then ports else (
      let line_of=match nodes with (n:node)::_->n.line | []->0 in
      (* an allocation holds from the end of its reset, as a plain update would be held busy; a child gives
         storage at its end and may take it at any time from its start *)
      let held=List.concat_map (fun a->List.map (fun s->s,a.until) a.allocate @ List.map (fun s->s,a.until) a.give) !frames
      and freed=List.concat_map (fun a->List.map (fun s->s,Z.sub a.at_time a.aslack) a.release @ List.map (fun s->s,Z.sub a.at_time a.aslack) a.take
          @ List.map (fun s->s,Z.sub a.at_time a.aslack) a.private_frame) !frames in
      let apart (x:site) (t:site)=disjoint_sites_refined line_of bounds x t || defer_kind "E" x t in
      let left=List.filter (fun ((s:site),(first,last))->
          let t={s with reg="ancilla"} in
          let meets=List.exists (fun (x,_)->not (apart x t)) in
          let within=List.exists (fun (x,at)->Z.leq at first && contains_site_refined line_of bounds x t) held in
          if within then (
            if List.exists (fun (x,at)->Z.leq at last && not (apart x t)) freed then
              fail line_of "USE_AFTER_RELEASE" "a table update names an ancilla already released";
            false)
          else if meets held || meets freed then
            fail line_of "USE_BEFORE_ALLOCATION" "a table update names an ancilla this frame does not hold at that time"
          else true) live in
      {ports with rraw=left @ others})) in
  (* this frame's own findings, beside the counts its children brought *)
  let opc=if Z.sign pf_frame.(0)=0 && Z.sign pf_frame.(1)=0 && Z.sign pf_frame.(2)=0 then summary.opc else (
    let a=Array.copy summary.opc in
    Array.iteri (fun i n->a.(pf_opc+i)<-Z.add a.(pf_opc+i) n) pf_frame; a) in
  let summary={summary with obligations=merge_disjointness (summary.obligations @
    Hashtbl.fold (fun (kind,terms) cell acc ->
      ZMap.fold (fun lo hi acc ->
        incr disjoint_serial;
        (Printf.sprintf "%s:%s:%s:%d" kind (Z.to_string (Z.succ hi)) (Z.to_string (Z.sub Z.one lo)) !disjoint_serial,
         {c=Z.zero;terms}, Z.one) :: acc) !cell acc) disjoint [])} in
  let consumed=site_count_int 0 ports.consumed in
  if site_count_int 0 ports.returned-consumed<>summary.retained then fail 0 "ALLOCATION_ACCOUNTING" "transferred physical identities differ from quantitative retained storage";
  (* A consumed caller allocation stays reserved until the frame returns. Adding
     its complete size prevents its early release from hiding private peaks. *)
  let extra=if ports.private_names=[] then 0 else consumed in
  let pauli pk=Array.mapi (fun i x->if i=0 then Z.add x (Z.of_int (2*extra)) else x) pk in
  {summary with ports;peak=add 0 summary.peak extra;cpk=pauli summary.cpk;cpt=pauli summary.cpt;opc;
    tail=Option.map (List.map (fun (t,u) -> t,add 0 u extra)) summary.tail}
 and param_walk line stack bounds (g:gadget) name args ranks abstracted =
  try param_walk_once line stack bounds g name args ranks abstracted
  with Retry_param d when d=List.length stack+1 -> param_walk line stack bounds g name args ranks abstracted
 and param_walk_once line stack bounds (g:gadget) name args ranks abstracted =
  time_check line ("param walk "^name);
  if param_disabled || abstracted<>[] then None else
  if Hashtbl.mem profile_failed name then (diag_bump diag_partitions ("param-skipped-profile "^name); None) else
  let fails=Option.value ~default:0 (Hashtbl.find_opt param_failures name)
  and wins=Option.value ~default:0 (Hashtbl.find_opt param_successes name) in
  if fails>=3 && wins=0 then None else
  let eligible=param_formals source.gadgets g in
  let excluded=Option.value ~default:[] (Hashtbl.find_opt param_excluded name) in
  let excluded=if not (List.exists (fun f -> Hashtbl.mem param_joint (name,f)) excluded) then excluded else (
    List.iter (fun (f,(a:affine)) -> if Hashtbl.mem param_joint (name,f) && a.terms=[] then
      match Hashtbl.find_opt param_seen (name,f) with
      | None -> Hashtbl.replace param_seen (name,f) (a.c,false)
      | Some (z,false) when not (Z.equal z a.c) -> Hashtbl.replace param_seen (name,f) (z,true)
      | _ -> ()) (List.combine g.formals args);
    let varied f = Hashtbl.mem param_joint (name,f)
                   && (match Hashtbl.find_opt param_seen (name,f) with Some (_,v) -> v | None -> false) in
    if List.exists varied excluded then (
      let back=List.filter varied excluded in
      List.iter (fun f -> Hashtbl.remove param_joint (name,f); Hashtbl.remove param_seen (name,f);
        Hashtbl.replace param_reinstated (name,f) ()) back;
      let kept=List.filter (fun f -> not (List.mem f back)) excluded in
      diag_bump diag_partitions (Printf.sprintf "param-reinstate %s %s" name (String.concat "," back));
      Hashtbl.replace param_excluded name kept; kept)
    else excluded) in
  let eligible=List.filter (fun f -> not (List.mem f excluded)) eligible in
  let chosen=List.filter (fun (f,a) -> List.mem f eligible &&
      not (List.exists (fun (v,_) -> starts abstract_prefix v) a.terms) &&
      (has_param a || let lo,hi=interval line bounds a in Z.sign lo>=0 && Z.leq hi param_big))
    (List.combine g.formals args) in
  if Sys.getenv_opt "V44_TRACE"=Some "5" then Printf.eprintf "PARAM %s eligible [%s] chosen [%s]
%!" name
    (String.concat "," eligible) (String.concat "," (List.map fst chosen));
  if chosen=[] then None else
  let depth=List.length stack+1 in
  let subst=List.map (fun (f,a)->param_symbol depth f,a) chosen in
  let pargs=List.map2 (fun f a->if List.mem_assoc f chosen then {c=Z.zero;terms=[param_symbol depth f,Z.one]} else a) g.formals args in
  let plocal=List.combine g.formals pargs @ source.env in
  let pbounds=relevant_bounds bounds (List.map snd source.env @ pargs) in
  let pkey=name,plocal,pbounds in
  let raw=match gen_find param_summaries param_summaries_old pkey with
    | Some s->Some s
    | None->
      let refuse reason =
        Hashtbl.replace param_failures name (fails+1);
        diag_bump diag_partitions ("param-fallback "^name^" "^reason);
        None in
      (try
        diag_bump diag_walks ("param "^name);
        if Sys.getenv_opt "V44_TRACE"=Some "9" then (
          let show (a:affine)=String.concat "+" (Z.to_string a.c :: List.map (fun (v,k)->Z.to_string k^"*"^v) a.terms) in
          Printf.eprintf "PMISS %s depth %d args [%s] bounds [%s]\n%!" name depth
            (String.concat "; " (List.map2 (fun f a->f^"="^show a) g.formals pargs))
            (String.concat "; " (List.map (fun (v,(l,h))->Printf.sprintf "%s:%d..%d" v l h) pbounds)));
        let strict=match Hashtbl.find_opt param_strict_cache name with
          | Some l -> List.filter_map (fun (f,_) -> if List.mem f l then Some (param_symbol depth f) else None) chosen
          | None -> List.map (fun (f,_) -> param_symbol depth f) chosen in
        let leave () = decr speculation; List.iter (Hashtbl.remove strict_params) strict in
        let s=(incr speculation; List.iter (fun v -> Hashtbl.replace strict_params v ()) strict;
          match walk ((name,pargs,ranks)::stack) plocal pbounds g.body with
          | v -> leave (); v
          (* A strict parameter's refusal. Where it names a formal of this walk it becomes the
             ordinary refusal on a parameter, which the handler below takes: the formal is kept at
             the caller's values and the walk is made again. Where it names only parameters of
             enclosing walks it goes on as it is, to the walk that owns one: as an ordinary
             refusal it would pass handlers that take a refusal for their own matter (the exact
             walk under an abstracted argument marks its call line and asks for a partition). *)
          | exception Param_refusal (reason,at) ->
            leave ();
            let own=param_prefix^string_of_int depth^"#" in
            if List.exists (starts own) (String.split_on_char ',' (sub reason (String.length nonaffine_prefix) (String.length reason)))
            then raise (Error("NONUNIFORM_LOOP",reason,at))
            else raise (Param_refusal (reason,at))
          | exception e -> leave (); raise e) in
        gen_add ~param:true param_summaries param_summaries_old pkey s;
        Hashtbl.replace param_successes name (wins+1); Some s
      with
      | Error("NONUNIFORM_LOOP",reason,at) when starts nonaffine_prefix reason
          && List.exists (fun v -> starts param_prefix v)
               (String.split_on_char ',' (sub reason (String.length nonaffine_prefix) (String.length reason))) ->
        (* Keep those formals concrete for this gadget and try again with the rest. *)
        (* The retry belongs to the walk whose parameter it is (its depth), not to an enclosing one. *)
        let owned=List.filter_map (fun v ->
            if starts param_prefix v then (match String.index_from_opt v (String.length param_prefix) '#' with
              | Some i -> Some (int_of_string (sub v (String.length param_prefix) i), sub v (i+1) (String.length v))
              | None -> None) else None)
          (String.split_on_char ',' (sub reason (String.length nonaffine_prefix) (String.length reason))) in
        let mine=List.filter_map (fun (d,f) -> if d=depth then Some f else None) owned in
        (* Another level's parameter: its walk handles it; this level has not failed. *)
        if mine=[] then (raise (Error("NONUNIFORM_LOOP",reason,at))) else (
        (* A formal whose argument here is a number costs no reuse when kept concrete (the
           summary's key holds the number either way): such formals go first, and the rest only
           if the refusal comes again (m*n*t with t = 1024 at every call: keep t, walk m). *)
        let numeric=List.filter (fun f -> match List.assoc_opt f chosen with
          | Some (a:affine) -> a.terms=[] | None -> false) mine in
        let mine=if numeric<>[] && List.length numeric<List.length mine then numeric else mine in
        if List.length mine>=2 then List.iter (fun f ->
          if not (Hashtbl.mem param_reinstated (name,f)) then Hashtbl.replace param_joint (name,f) ()) mine;
        Hashtbl.replace param_excluded name (List.sort_uniq compare (mine @ excluded));
        diag_bump diag_partitions (Printf.sprintf "param-exclude %s %s @%d" name (String.concat "," mine) at);
        raise (Retry_param depth))
      | Error("GADGET_PROFILE_NOT_ADMITTED",reason,_) as failure ->
        Hashtbl.replace profile_failed name ();
        ignore (refuse ("GADGET_PROFILE_NOT_ADMITTED: "^(if String.length reason>60 then String.sub reason 0 60 else reason)));
        (* Every parameter is already a parameter of an enclosing walk: the exact walk would repeat
           this walk with the same abstract state and refuse the same way. *)
        if List.for_all (fun (_,a)->has_param a) chosen then raise failure else None
      | Error("NONUNIFORM_LOOP",reason,_) when starts "symbolic bound: table " reason
          && (let index_formals=List.sort_uniq compare (List.concat_map table_index_identifiers
                (g.span_text :: List.concat_map (fun n -> let rec all (n:node)=n.text :: List.concat_map all n.children in all n) g.body)) in
              List.exists (fun (f,_) -> List.mem f index_formals) chosen) ->
        (* Proto F6: a table read at a parameter's whole range. Keep the formals this gadget reads
           as table indices concrete and try again with the rest; the choice affects speed only. *)
        let index_formals=List.sort_uniq compare (List.concat_map table_index_identifiers
          (g.span_text :: List.concat_map (fun n -> let rec all (n:node)=n.text :: List.concat_map all n.children in all n) g.body)) in
        let mine=List.filter_map (fun (f,_) -> if List.mem f index_formals then Some f else None) chosen in
        Hashtbl.replace param_excluded name (List.sort_uniq compare (mine @ excluded));
        diag_bump diag_partitions (Printf.sprintf "param-exclude-table %s %s" name (String.concat "," mine));
        raise (Retry_param depth)
      | Error("NONUNIFORM_LOOP",reason,_) when not param_counts_loop_refusals && starts nonaffine_prefix reason
          && (match String.split_on_char ',' (sub reason (String.length nonaffine_prefix) (String.length reason)) with
              | [] | [""] -> false
              | names -> List.for_all (fun v -> List.exists (fun (b,_) -> b=v || residue_owner b=v) bounds) names) ->
        (* An operand that is not affine in indices of enclosing loops (a wire's block and place in
           it, where the range of the index crosses a block). It is the loops' matter, not the
           gadget's: the exact walk below meets the same operand, the loop that owns the index is
           cut, and in the parts this call can be walked with parameters. So the refusal is not
           counted among the three after which a gadget is no longer tried (a gadget whose first
           calls all stood under an uncut loop was otherwise walked exactly, at every placement,
           for the rest of the run). The choice affects speed only. *)
        diag_bump diag_partitions ("param-fallback-loop "^name);
        None
      | Error(code,reason,_) -> refuse (code^": "^(if String.length reason>60 then String.sub reason 0 60 else reason))
      | Residue_split (v,_) as request
          when List.exists (fun (b,_) -> b=v || residue_owner b=v) bounds ->
        diag_bump diag_partitions ("param-residue-request "^name);
        raise request
      | Residue_split _ -> refuse "residue"
      | Split_loop (v,_) as request when List.mem_assoc v bounds ->
        (* An enclosing loop's partition request: its owner partitions and calls again. *)
        diag_bump diag_partitions ("param-split-request "^name);
        raise request
      | Split_loop (v,_) -> refuse ("split "^(if starts "loop#" v then "loop#" else v))
      | Not_found -> refuse "unbound"
      | Exit -> refuse "exit") in
  match raw with
  | None->None
  | Some s->
    let domain=List.filter_map (fun (_,a)->if has_param a then Some ("P:",a,Z.one) else None) chosen in
    let s=if domain=[] then s else {s with obligations=compact_obligations (domain @ s.obligations)} in
    if Sys.getenv_opt "V44_OBL"=Some "1" then (
      diag_bump diag_partitions (Printf.sprintf "obligations %s %d" name (List.length s.obligations / 100 * 100));
      if List.length s.obligations > 50000 && not (Hashtbl.mem obl_dumped name) then (
        Hashtbl.replace obl_dumped name ();
        let oc=open_diag_out "V44_OBL" ("obl_"^name^".txt") in
        List.iter (fun (reg,base,count) -> Printf.fprintf oc "%s | %s | %s | %s
" reg
          (String.concat " + " (List.map (fun (v,k)->Z.to_string k^"*"^v) base.terms)) (Z.to_string base.c) (Z.to_string count)) s.obligations;
        close_out oc));
    (try Some (instantiate line bounds subst s) with Error(code,reason,_) ->
      diag_bump diag_partitions ("param-instantiate "^name^" "^code^": "^(if String.length reason>70 then String.sub reason 0 70 else reason)); None)
 and interval_affine line bounds x = interval line bounds x
 in
 let initial=constant 0 "initial data width" (eval 0 source.env [] source.data) in
 budget_check 0 "QUBIT_CAPACITY" "initial data qubits" initial (machine "qubits");
 (* A maintenance contract that names its round call (`round_body g(args)`) is checked against that
    body: the call is walked at time 0 in a frame of its own whose four registers are the extents
    of g's header at those arguments, g's own contract is applied, and the contract's round, block
    qubits, measure qubits and loads must cover the measurement taken before g's contract. The walk
    leaves no summary, counter or action behind for the program walk. *)
 List.iter (fun (cname,(call,l)) ->
   (* [explicit]: the round call of `maintenance explicit <call>`, not a contract's round_body: the
      same body rules, nothing declared to compare with. *)
   let explicit= cname=explicit_name in
   let refuse m=fail l "MAINTENANCE_ROUND" ((if explicit then cname else "spec "^cname)^": "^m) in
   let spec=if explicit then [] else List.assoc cname source.specs in
   let gname,rest=split_at l call "(" in
   if not (ends ")" rest) then fail l "SPEC_SYNTAX" "round_body is <gadget>(<literal arguments>)";
   let args=split (sub rest 0 (String.length rest-1)) in
   List.iter (fun a->if a="" || not (String.for_all (fun c->c>='0' && c<='9') a) then
     fail l "SPEC_SYNTAX" "round_body arguments are literal naturals") args;
   let g=match List.assoc_opt gname source.gadgets with Some g->g | None->refuse ("round_body names no gadget: "^gname) in
   if List.length args<>List.length g.formals then refuse ("round_body has the wrong argument count for "^gname);
   (* Rule 1: a round body runs outside the program's clock, in every round of every block; an update of the
      frame table there would be a write no guard is ordered after *)
   (let names_table=if !frame_table_on then Str.regexp "pauli_frame_update" else Str.regexp "pauli_frame_update[ \t]+table\\b" in
    let rec has names_table seen (g:gadget)=
      let rec node (n:node)=(try ignore (Str.search_forward names_table n.text 0); true with Not_found->false)
        || List.exists node n.children
        || (match find n.text "call " with
            | Some i -> (try
                let after=String.sub n.text (i+5) (String.length n.text-i-5) in
                let callee=trim (fst (split_at n.line after "(")) in
                not (List.mem callee seen) && (match List.assoc_opt callee source.gadgets with
                  | Some c -> has names_table (callee::seen) c | None -> false)
              with Error _ -> false)
            | None -> false) in
      List.exists node g.body in
    if has names_table [gname] g then refuse ("the round body "^gname^" updates or reads the frame table: a round body may not");
    (* the premise rule: a round body is charged for every block in every round, apart from the run's
       counts, so a premise there would price maintenance at a claim no verdict lists as used *)
    if has (Str.regexp "\\(^\\|[ \t]\\)premise[ \t]+name=") [gname] g then
      fail l "PREMISE" ((if explicit then cname else "spec "^cname)^": the round body "^gname^" runs a premise: a premise is not a maintenance round's"));
   (* The load is charged for every maintained block, wherever it lies. One measured call covers them
      all only when the body is one fixed list of statements placed by its arguments: no loop, guard
      or call, and each formal only a register offset (then timing, services, peaks and counts do
      not depend on the arguments). *)
   (* Also fixed: a straight line of such statements and of calls, at times free of the formals, of
      gadgets that are fixed in the same sense, each argument a literal or a formal plus a literal. *)
   let rec fixed depth (g:gadget) =
     depth<8 && List.for_all (fun (n:node)->n.children=[]) g.body &&
     (let calls,plain=List.partition (fun (n:node)->find n.text "call "<>None) g.body in
      offset_shape {g with name=g.name^(if calls=[] then "" else "#statements");body=plain} g.span_text<>None &&
      List.for_all (fun (n:node)->
        try
          let before,after=split_at n.line n.text "call " in
          let callee,rest=split_at n.line after "(" in
          not (List.exists (fun f->mentions_name f before) g.formals) && ends ")" rest &&
          List.for_all (fun a->match_re "\\([A-Za-z_][A-Za-z0-9_']*\\( *\\+ *[0-9]+\\)?\\|[0-9]+\\)" (trim a)<>None)
            (split (sub rest 0 (String.length rest-1))) &&
          (match List.assoc_opt (trim callee) source.gadgets with Some c -> fixed (depth+1) c | None -> false)
        with Error _ -> false) calls) in
   if not (fixed 0 g) then
     refuse ("the round body "^gname^" is not one fixed body placed by its arguments (a loop, a guard, a call of a body that is not fixed, or a formal outside a register offset): its measurement at these arguments does not cover every block the load is charged for");
   let local=List.map2 (fun f a->f,scalar_z (natural_z l a)) g.formals args @ source.env in
   let extents=(try
       let parts=List.map (fun x->split_at l x ":") (split g.extents) in
       if List.sort compare (List.map fst parts)<>["ancilla";"c";"data";"syndrome"] then raise Exit;
       List.map (fun (k,v)->k,constant_z l (k^" register extent") (eval l local [] (expression l v))) parts
     with Exit | Error _ -> refuse ("the header of "^gname^" does not give four constant register extents at these arguments")) in
   let reset_summaries ()=
     Hashtbl.reset summaries; summaries_old_t:=Hashtbl.create 1;
     Hashtbl.reset param_summaries; param_summaries_old:=Hashtbl.create 1;
     Hashtbl.reset templates; Hashtbl.reset wide_failed;
     Hashtbl.reset arm_memo; arm_memo_old:=Hashtbl.create 1;
     Hashtbl.reset case_memo; case_memo_old:=Hashtbl.create 1;
     Hashtbl.reset param_failures; Hashtbl.reset param_successes;
     spill_tables:=[]; gen_words:=[] in
   let saved_actions= !actions and saved_structured= !structured
   and saved_nodes= !seen_nodes and saved_hits= !cache_hits and saved_adds= !cache_adds and saved_drops= !cache_drops
   and saved_cm=(!cm_fallbacks,!cm_never_read,!cm_never_decoded,!cm_unwritten,!cm_family_outside,!cm_family_interval) in
   let restore ()=
     widths_now:=widths; reset_summaries ();
     actions:=saved_actions; structured:=saved_structured;
     seen_nodes:=saved_nodes; cache_hits:=saved_hits; cache_adds:=saved_adds; cache_drops:=saved_drops;
     (let a,b,c,d,e,f=saved_cm in cm_fallbacks:=a; cm_never_read:=b; cm_never_decoded:=c; cm_unwritten:=d; cm_family_outside:=e;
      cm_family_interval:=f) in
   reset_summaries (); widths_now:=extents; last_contract_input:=None;
   let node={text=Printf.sprintf "@0 ns  call %s(%s)" gname (String.concat ", " args);line=l;children=[]} in
   let root=(try walk [] source.env [] [node] with
     | Error(code,message,at) -> restore (); raise (Error(code,"round_body of spec "^cname^": "^message,at))
     | e -> restore (); raise e) in
   restore ();
   round_body_reach:=reach_union !round_body_reach root.reach;
   let p,span=match !last_contract_input with
     | Some (n,p,d) when n=gname -> p,d
     | _ -> refuse ("the round body "^gname^" was not measured") in
   if root.retained<>0 || p.retained<>0 || p.ports.returned<>[] || p.ports.consumed<>[] || p.minimum<0 then
     refuse ("the round body "^gname^" does not close its storage");
   let data_extent=List.assoc "data" extents in
   List.iter (fun (site:site)->
     if site.reg<>"data" || not (contains_site l [] {reg="data";base=scalar 0;count=data_extent;top=None} site) then
       refuse ("the round body "^gname^" uses a qubit outside its block's data extent")) p.ports.borrowed;
   (* What ties the call to one syndrome round of one block: beside its own requested and released
      qubits it touches one contiguous run of data qubits, which is the block (block_qubits equals
      it); it writes syndrome records, at most the measure bits the contract is charged for. *)
   let borrowed_sites=merge_sites l p.ports.borrowed in
   let borrowed=site_count l borrowed_sites in
   let written=site_count l (merge_sites l (List.filter (fun (s:site)->s.reg="syndrome") (List.map fst p.ports.rwrites))) in
   let value k=spec_value l source.env [] spec k in
   let declared k=if List.mem_assoc k spec then value k else refuse ("round_body needs field "^k) in
   let phase=if explicit then None else snd (Option.get (maintenance_name cname)) in
   if not explicit && not (Z.equal (Z.of_int (declared "round")) span) then
     refuse (Printf.sprintf "round %d ns differs from the span %s ns of %s" (declared "round") (Z.to_string span) gname);
   (* (--bounds-only keeps no sites and no record writes: nothing to compare there) *)
   if !validate_resources then (match phase with
    | None ->
      if List.length borrowed_sites>1 then
        refuse (Printf.sprintf "the data qubits %s touches are not one contiguous block" gname);
      if not explicit && not (Z.equal (Z.of_int (declared "block_qubits")) borrowed) then
        refuse (Printf.sprintf "block_qubits %d differs from the %s data qubits %s borrows" (declared "block_qubits") (Z.to_string borrowed) gname);
      (* rule 3: idle blocks are told apart by place, so the block a round names is one of them *)
      (match idle_period,borrowed_sites with
       | Some _,[s] when cname<>"maintenance" || (s.base.terms=[] && Z.sign (Z.erem s.base.c borrowed)=0) -> ()
       | Some _,_ when cname="maintenance" -> fail l "IDLE_MAINTENANCE" (Printf.sprintf
           "spec maintenance: the round body %s names data qubits that do not start at a multiple of block_qubits: idle_period tells blocks by place, block j being data[j*block_qubits, (j+1)*block_qubits)" gname)
       | _ -> ());
      (* explicit: the data register is whole blocks of this round *)
      if explicit && (Z.sign borrowed=0 || Z.sign (Z.rem (Z.of_int initial) borrowed)<>0) then
        refuse (Printf.sprintf "the data register of %d qubits is not whole blocks of the %s data qubits %s touches" initial (Z.to_string borrowed) gname);
      if Z.sign written=0 then
        refuse (Printf.sprintf "the round body %s writes no syndrome record: it is not a syndrome round" gname);
      if not explicit && Z.gt written (Z.of_int (declared "measure_qubits")) then
        refuse (Printf.sprintf "measure_qubits %d is below the %s syndrome bits %s writes" (declared "measure_qubits") (Z.to_string written) gname)
    | Some _ ->
      if Z.gt written (Z.of_int (declared "syndrome_bits")) then
        refuse (Printf.sprintf "syndrome_bits %d is below the %s syndrome bits %s writes" (declared "syndrome_bits") (Z.to_string written) gname);
      (* a phase has no block_qubits of its own: its round stays within the base contract's block *)
      let base=String.sub cname 0 (String.rindex cname '.') in
      (match List.assoc_opt base source.specs with
       | Some b when List.mem_assoc "block_qubits" b && Z.leq borrowed (Z.of_int (spec_value l source.env [] b "block_qubits")) -> ()
       | _ -> refuse (Printf.sprintf "%s borrows %s data qubits, more than the block of spec %s" gname (Z.to_string borrowed) base)));
   if not explicit && declared "measure_qubits"<p.peak then
     refuse (Printf.sprintf "measure_qubits %d is below the private peak %d of %s" (declared "measure_qubits") p.peak gname);
   if not explicit then List.iter (fun (i,k)->if declared k<p.services.(i) then
       refuse (Printf.sprintf "%s %d is below the measured %d of %s" k (declared k) p.services.(i) gname))
     [0,"gates";2,"decoders";3,"classical_data_bandwidth";5,"ancilla_bandwidth"];
   if p.services.(1)<>0 then refuse ("the round body "^gname^" uses a factory");
   (* A contract may not omit a service its body uses. The routing field is optional (owner rule of
      2026-10-04: rounds inside a patch are unrouted): absent, the round body must measure no
      routing; declared, it must cover the measurement. *)
   let routing=if explicit then "operations of the listing" else if List.mem_assoc "qubit_routing_bandwidth" spec then (
       if value "qubit_routing_bandwidth"<p.services.(4) then
         refuse (Printf.sprintf "qubit_routing_bandwidth %d is below the measured %d of %s" (value "qubit_routing_bandwidth") p.services.(4) gname);
       "checked")
     else (
       if p.services.(4)<>0 then
         refuse (Printf.sprintf "qubit_routing_bandwidth: measured %d of %s, not declared (a contract may not omit a service its round body uses)" p.services.(4) gname);
       maintenance_routing_undeclared:=true; "undeclared") in
   let listed keep=String.concat "," (List.filter_map (fun (k,_)->if keep (not (maintenance_input spec k)) then Some k else None) spec) in
   maintenance_rounds:=(["spec",cname;"round_body",call;"span_ns",Z.to_string span;"borrowed_data_qubits",Z.to_string borrowed;
       "private_peak_qubits",string_of_int p.peak;"syndrome_bits_written",Z.to_string written;"routing",routing;
       (* fields compared with this measurement, and fields taken as model inputs (no body verifies them) *)
       "verified_fields","\001"^listed Fun.id;"input_fields","\001"^listed not;
       "inputs_restated",string_of_bool (List.mem_assoc ("inputs."^cname) source.specs)]
     @ Array.to_list (Array.mapi (fun i n->"measured_"^service_fields.(i),string_of_int n) p.services)):: !maintenance_rounds)
   (List.rev source.round_bodies @ (match source.mround with Some c -> [explicit_name,c] | None -> []));
 (* from here on: the program's own calls of the explicit round gadget *)
 explicit_round:=Option.map (fun (call,l)->fst (split_at l call "(")) source.mround;
 (* Rule 4b: a program's call of the round body over one whole data block is that block's round *)
 round_credit:=(match maintenance with
   | Some spec when List.mem_assoc "round_credit" spec ->
     let refuse m=fail 0 "MAINTENANCE" ("spec maintenance: round_credit "^m) in
     if spec_value 0 source.env [] spec "round_credit"<>1 then refuse "is 1 total";
     if mextended then refuse "is for one code without phases: a phase's or another code's round measures other checks";
     (match List.assoc_opt "maintenance" source.round_bodies, mcontracts 0 with
      | Some (call,_),[c] when c.mc_code="" && c.mc_bq>0 && initial mod c.mc_bq=0 ->
        let rb=trim (fst (split_at 0 call "(")) in
        (* the round body names its block only through its argument: every data operand of every line
           mentions its one formal, so a call names the block its argument names, and nothing else *)
        (match List.assoc_opt rb source.gadgets with
         | Some (g:gadget) ->
           (match g.formals with [f] ->
              let mentions t=let n=String.length f in
                let rec at i=i+n<=String.length t && ((String.sub t i n=f
                  && (i=0 || not (match t.[i-1] with 'A'..'Z'|'a'..'z'|'0'..'9'|'_' -> true | _ -> false))
                  && (i+n=String.length t || not (match t.[i+n] with 'A'..'Z'|'a'..'z'|'0'..'9'|'_' -> true | _ -> false))) || at (i+1)) in at 0 in
              let rec operands t i acc=match (try Some (Str.search_forward (Str.regexp_string "data[") t i) with Not_found -> None) with
                | None -> acc
                | Some j -> (match String.index_from_opt t j ']' with
                    | Some k -> operands t (k+1) (String.sub t (j+5) (k-j-5)::acc) | None -> acc) in
              let rec lines (n:node)=n.text :: List.concat_map lines n.children in
              List.iter (fun t -> List.iter (fun x -> if not (mentions x) then
                  refuse (Printf.sprintf "needs a round body whose data operands all name its block argument %s; %s names data[%s]" f rb x))
                  (operands t 0 [])) (List.concat_map lines g.body)
            | _ -> refuse "needs a round body of one formal, the block's first data qubit")
         | None -> refuse ("names no gadget "^rb));
        Some (rb,c.mc_bq,initial/c.mc_bq,c.mc_load)
      | None,_ -> refuse "needs the round body (round_body)"
      | _ -> refuse "needs one maintained code whose blocks tile the data register")
   | _ -> None);
 cm_root_next:=true; root_frame_actions:=None; idle_replace:=[];
 let s=walk [] source.env [] source.body in
 program_reach:=s.reach; program_walked:=true;
 (* rule 3: the program's own end, before the factories' warm-up is added *)
 let program_finish=s.finish in
 if s.obligations<>[] then fail 0 "INTERNAL" "unresolved parameter obligations at program scope";
 if !validate_resources then List.iter(fun site->
   if site.reg<>"data" || not(contains_site 0 [] {reg="data";base=scalar 0;count=Z.of_int initial;top=None} site) then
     fail 0 "USE_BEFORE_ALLOCATION" "program requires an unallocated input outside its initial data register")s.ports.borrowed;
 if !validate_resources then List.iter (fun ((site:site),_)->if site.reg=frame_live_reg then
     fail 0 "USE_BEFORE_ALLOCATION" "a table update names an ancilla that no frame allocates") s.ports.rraw;
 if not !structured then check_flat_lifetimes initial !actions;
 if s.minimum<0 then fail 0 "UNBALANCED_RELEASE" "program releases more ancillas than allocated";
 if s.retained<>0 then fail 0 "ANCILLA_LEAK" (Printf.sprintf "%d allocated ancillas/workspace remain at program return" s.retained);
 let mdata=maintenance_data initial (mcontracts 0) in
 let s,maintained,maintained_bits=List.fold_left (fun (s,mq,bits) (c,blocks)->
     {s with services=Array.mapi (fun i n->add 0 n (blocks*c.mc_load.(i))) s.services},
     add 0 mq (blocks*c.mc_mq),add 0 bits (blocks*c.mc_bits)) (s,0,0) mdata in
 (* Rule 2: every factory of every supply contract runs for the whole program and keeps one finished
    state until a request takes it; the first state is ready at the program's start because the
    factories start one latency before it. *)
 let supply_slots=if supply_contracts=[] then 0 else machine "factories" in
 let supply_field spec k=factory_value 0 spec k in
 (* a factory's qubits: its workspace, and the finished state it keeps until a request takes it *)
 let supply_held spec=add 0 (supply_field spec "workspace_qubits") (supply_field spec "output_qubits") in
 let supply_qubits=List.fold_left (fun n (_,spec)->add 0 n (mul 0 supply_slots (supply_held spec))) 0 supply_contracts in
 let supply_warmup=List.fold_left (fun n (_,spec)->max n (supply_field spec "latency")) 0 supply_contracts in
 let s=if supply_contracts=[] then s else {s with
   finish=Z.add s.finish (Z.of_int supply_warmup);
   qvol=Z.add s.qvol (Z.mul (Z.of_int supply_qubits) (Z.add s.finish (Z.of_int supply_warmup)));
   qbvol=Z.add s.qbvol (List.fold_left (fun v (_,spec)->let w=supply_held spec in
       if w>=loc_block then Z.add v (Z.mul (Z.of_int (mul 0 supply_slots w)) (Z.add s.finish (Z.of_int supply_warmup))) else v) Z.zero supply_contracts);
   services=Array.mapi (fun i n->List.fold_left (fun n (_,spec)->
       let per=match i with
         | 0->supply_field spec "gates" | 2->supply_field spec "decoders"
         | 3->supply_field spec "classical_data_bandwidth" | 4->supply_field spec "qubit_routing_bandwidth"
         | 5->rate 0 (supply_held spec) (supply_field spec "latency")
         | _->0 in
       add 0 n (mul 0 supply_slots per)) n supply_contracts) s.services} in
 let maintained=add 0 maintained supply_qubits in
 let peak=add 0 (add 0 initial maintained) s.peak in
 if supply_contracts<>[] then supply_out:=[
   "contracts","["^String.concat "," (List.map (fun (n,_)->"\""^n^"\"") supply_contracts)^"]";
   "factories",string_of_int supply_slots;"constant_qubits",string_of_int supply_qubits;
   "warmup_ns",string_of_int supply_warmup];
 (* classical memory: the data register's Pauli frame and its blocks' decoder buffers for the whole
    run, the stored tables, and the root frame's peak; live record and syndrome bits never exceed
    their registers' declared widths *)
 if !cm_on then (
   let z=Z.of_int and str=Z.to_string in
   let wc=List.assoc "c" widths and ws=List.assoc "syndrome" widths in
   let window=z !cm_window in
   let round=Z.add (z maintained_bits) s.cpk.(3) in
   let buffers=Z.mul window round and pauli=Z.mul (z 2) (z peak) in
   let tables=List.sort compare
     (Hashtbl.fold (fun name (extent,_,upper) l->(name,z extent,max 1 (Z.numbits upper))::l) bounded_tables
       (Hashtbl.fold (fun name (t:table) l->
         (name,z (Array.length t.entries),max 1 (Z.numbits t.prefix_max.(Array.length t.entries)))::l) input_tables [])) in
   List.iter (fun n->if not (List.exists (fun (m,_,_)->m=n) tables) then
     fail 0 "STORED_TABLE" (n^" is not a declared table")) !cm_stored;
   let held (n,e,w)=if List.mem n !cm_stored then Z.mul e (z w) else Z.zero in
   let stored=List.fold_left (fun a t->Z.add a (held t)) Z.zero tables in
   let total=Z.add (Z.add (Z.mul (z 2) (z (initial+maintained))) (Z.mul window (z maintained_bits)))
     (Z.add stored s.cpk.(0)) in
   let capped=not !cm_source in
   let records=if capped then Z.min s.cpk.(1) wc else s.cpk.(1) and syndrome=Z.min s.cpk.(2) ws in
   let total=if capped then Z.min total (Z.add (Z.add pauli buffers) (Z.add stored (Z.add wc ws))) else total in
   cm_total:=total; cm_backlog:=syndrome;
   cm_breakdown:=["records",str records;"syndrome",str syndrome;"maintained_buffers",str buffers;
     "pauli_frame",str pauli;"stored_tables",str stored;
     "capacity",(match List.assoc_opt "classical_memory" source.machine with Some c->string_of_int c | None->"null");
     "decoder_window_rounds",string_of_int !cm_window;"decoder_window_source","\""^cm_window_source^"\"";
     "maintained_measure_bits_per_round_peak",str round;
     "maintained_stream_peak_bits_per_us",(if mextended then (
         (* each code's and each phase's bits over its own round; live patches are blocks of the patch contract *)
         let patch=match maintenance_patch (mcontracts 0) with
           | Some c when c.mc_bits>0 -> Q.mul (Q.make s.cpk.(3) (z c.mc_bits)) (maintenance_bit_rate c)
           | _ -> Q.zero in
         let q=Q.mul (Q.of_int 1000) (List.fold_left (fun q (c,blocks)->
           Q.add q (Q.mul (Q.of_int blocks) (maintenance_bit_rate c))) patch mdata) in
         str (Z.cdiv (Q.num q) (Q.den q)))
       else match maintenance_round with
       | Some r when r>0 -> str (Z.cdiv (Z.mul round (z 1000)) (z r)) | _ -> "null");
     "tables","["^String.concat "," (List.map (fun ((n,e,w) as t)->Printf.sprintf
       "{\"name\":\"%s\",\"extent\":%s,\"word_bits\":%d,\"policy\":\"%s\",\"bits_charged\":%s}"
       n (str e) w (if List.mem n !cm_stored then "stored" else "generated") (str (held t))) tables)^"]";
     "output_record_bits",str (site_count 0 !cm_output_sites);
     "record_register_bits",str wc;"syndrome_register_bits",str ws;"register_cap_applied",string_of_bool capped;
     "records_never_read",str !cm_never_read;"syndrome_never_decoded",str !cm_never_decoded;
     "records_read_unwritten",str !cm_unwritten;"liveness_fallbacks",string_of_int !cm_fallbacks;
     "parity_families_outside_reads",string_of_int !cm_family_outside]);
 (* the data register's blocks are live for the whole run *)
 (let data_blocks=List.fold_left (fun n (_,blocks)->n+blocks) 0 mdata in
  (* a contract's block volume: its data blocks for the whole run, and the patches if they are its blocks *)
  let mvol c blocks=Z.add (Z.mul (Z.of_int blocks) s.finish)
    (match maintenance_patch (mcontracts 0) with Some p when p==c -> s.bvol | _ -> Z.zero) in
  let mrounds v round=match round with Some r when r>0 -> Some (Z.cdiv v (Z.of_int r)) | _ -> None in
  (* rule 5: with one set of measure qubits a block completes one base round per full syndrome, the
     phase's period, not one per base round *)
  let cadence (c:mcontract)=if c.mc_one_basis then (match c.mc_phases with [p] -> Some p.ph_period | _ -> c.mc_round) else c.mc_round in
  let mcoded=List.exists (fun (c,_)->c.mc_code<>"") mdata in
  let vol=Z.add s.bvol (Z.mul (Z.of_int data_blocks) s.finish) in
  let whole=Z.mul (Z.of_int initial) s.finish in
  location_out:=["mode",(if loc_count_only then "\"count_only: capacity and budget checks skipped\"" else "\"checked\"");
    "block_ns",Z.to_string vol;
    "qubit_ns_all",Z.to_string (Z.add s.qvol whole);
    "qubit_ns_block_allocations",Z.to_string (Z.add s.qbvol whole);
    "block_allocation_threshold",string_of_int loc_block;
    "initial_data_qubits",string_of_int initial;
    "block_rounds",(if mcoded then
        (* blocks of several codes: each code's blocks counted in rounds of its own contract *)
        Z.to_string (List.fold_left (fun n (c,blocks)->Z.add n (Option.value ~default:Z.zero (mrounds (mvol c blocks) (cadence c)))) Z.zero mdata)
      else match mdata,maintenance_round with
        | [(c,_)],_ when c.mc_one_basis -> (match mrounds vol (cadence c) with Some n -> Z.to_string n | None -> "null")
        | _,Some r when r>0 -> Z.to_string (Z.cdiv vol (Z.of_int r)) | _ -> "null")]
    @ List.concat (List.map (fun (c,blocks)->
        let v=mvol c blocks and tag=if c.mc_code="" then "" else "@"^c.mc_code in
        (if c.mc_code="" then [] else ["block_ns"^tag,Z.to_string v;"data_blocks"^tag,string_of_int blocks;
           "block_rounds"^tag,(match mrounds v (cadence c) with Some n -> Z.to_string n | None -> "null");
           "round_ns"^tag,(match c.mc_round with Some r -> string_of_int r | None -> "null")])
        @ List.map (fun p->"block_rounds"^tag^"."^p.ph_name,Z.to_string (Z.cdiv v (Z.of_int p.ph_period))) c.mc_phases) mdata)
    @ ["round_ns",(match maintenance_round with Some r -> string_of_int r | None -> "null");
    "data_blocks",string_of_int data_blocks]
    (* rule 3: the rounds of the data blocks at the active cadence and at the idle one; block_rounds
       above stays the count with every round at the active cadence. Active: block_rounds less the
       rounds the idle stretches remove. Services stay charged at the active cadence for the whole run. *)
    @ (match idle_period,maintenance_round,mdata with
       | None,_,_ -> []
       | Some p,Some r,[(c,blocks)] ->
         let found=if not !validate_resources then None else (match !root_frame_actions with
           | Some actions ->
             (* rule 3b: each recorded loop window stands down for its trips' windows *)
             let per=Hashtbl.create 64 in
             List.iter (fun ((a:frame_action),r) -> Hashtbl.add per (Hashtbl.hash (a.at_line,a.at_time,a.until)) (a,r)) !idle_replace;
             let actions=if !idle_replace=[] then actions else List.concat_map (fun (a:frame_action) ->
                 match List.find_opt (fun (b,_)->b==a) (Hashtbl.find_all per (Hashtbl.hash (a.at_line,a.at_time,a.until))) with
                 | Some (_,r) -> r | None -> [a]) actions in
             idle_cadence ~blocks ~bq:c.mc_bq ~horizon:program_finish ~round:r ~period:p actions
           | None -> fail 0 "INTERNAL" "idle_period: the program frame's actions were not kept") in
         let gone,idle,idle_ns,stretches,unused=Option.value found ~default:(Z.zero,Z.zero,Z.zero,Z.zero,0) in
         ["idle_period_ns",string_of_int p;"idle_checked",string_of_bool (found<>None);
          "block_idle_ns",Z.to_string idle_ns;"idle_stretches",Z.to_string stretches;
          "idle_blocks_never_used",string_of_int unused;"block_rounds_idle",Z.to_string idle;
          "block_rounds_active",Z.to_string (Z.sub (Z.cdiv vol (Z.of_int r)) gone)]
       | Some _,_,_ -> fail 0 "INTERNAL" "idle_period without one maintained code and its round")
    @ ["opcode_counts","{"^String.concat "," (Array.to_list (Array.mapi (fun i n->"\""^loc_ops.(i)^"\":"^Z.to_string n) (Array.sub s.opc 0 pf_opc)))^"}"]
    (* the premise rule: every premise the listing declares, its claim and how often the run used it; a verdict that
       used one is conditional on it, and the figure without premises stays the audited one *)
    @ (if !premise_sources=[] then [] else (
       let used=List.map (fun (n,src)->n,src,s.opc.(premise_slot n)) !premise_sources in
       (* what each execution is charged: the declared latency, workspace and services *)
       let charged n=match List.assoc_opt ("premise."^n) source.specs with
         | Some spec -> obj (List.map (fun (k,u)->k,obj ["value",json_int (factory_value 0 spec k);"unit",json_string u]) premise_units)
         | None -> "null" in
       premise_verdict:=["premises_used","["^String.concat "," (List.map (fun (n,src,c)->
           obj ["name",json_string n;"source",json_string src;"count",Z.to_string c;"charged",charged n]) used)^"]";
        "conditional_on_premises",string_of_bool (List.exists (fun (_,_,c)->Z.sign c>0) used)];
       [])));
 program_measure:=Some (Printf.sprintf "PROGRAM qubits=%d runtime_ns=%s initial=%d %s" peak (Z.to_string s.finish) initial
   (String.concat " " (Array.to_list (Array.mapi (fun i n -> Printf.sprintf "%s=%d" service_names.(i) n) s.services))));
 budget_check 0 "CAPACITY_NOT_ADMITTED" "peak qubits upper bound" peak (machine "qubits");
 Array.iteri(fun i n->budget_check 0 "CAPACITY_NOT_ADMITTED" service_names.(i) n (machine service_names.(i)))s.services;
 (match List.assoc_opt "classical_memory" source.machine with
  | Some c when Z.gt !cm_total (Z.of_int c) && not loc_count_only ->
    fail 0 "CLASSICAL_MEMORY_NOT_ADMITTED" (Printf.sprintf "classical_memory: peak %s bits exceeds limit %d bits" (Z.to_string !cm_total) c)
  | _->());
 (match List.assoc_opt "program" source.specs with
 | None->fail 0 "MISSING_SPEC" "missing spec program"
 | Some spec->budget_check 0 "PROGRAM_BUDGET" "program qubits upper bound" peak (spec_value 0 source.env [] spec "qubits");
   budget_check_z 0 "PROGRAM_BUDGET" "program runtime upper bound" s.finish (spec_runtime 0 source.env [] spec));
 (match List.assoc_opt "program" source.specs with
  | Some spec when List.mem_assoc "classical_memory" spec ->
    let b=spec_value 0 source.env [] spec "classical_memory" in
    if Z.gt !cm_total (Z.of_int b) && not loc_count_only then fail 0 "PROGRAM_BUDGET"
      (Printf.sprintf "program classical_memory: peak %s bits exceeds budget %d bits" (Z.to_string !cm_total) b)
  | _ -> ());
 (* An explicit listing keeps its data alive by its own operations: at least, the program calls the
    named round gadget on qubits of the data register. (Not checked: that every block gets a round,
    or how often.) *)
 (match source.mround with
  | Some (call,l) when initial>0 && not (reach_has !program_reach reach_round) && !validate_resources -> fail l "MAINTENANCE_MODE"
      ("the listing declares `maintenance explicit "^call^"` and the program never calls that round gadget on the data register")
  | _ -> ());
 if !collect_violations && !violations<>[] then fail 0 "CONTRACTS_NOT_ADMITTED"
   (Printf.sprintf "%d contract fields are below what was measured" (List.length !violations));
 rs_check (fun () ->
   (* 5. a printed gadget contract no body was measured against *)
   List.iter (fun (name,_)->if List.mem_assoc name source.gadgets && not (contract_measured name) then
     fail 0 "UNCHECKED_SPEC" ("spec "^name^": no call reached this gadget, so its contract was never checked")) (List.rev source.specs);
   (* 3. a field of a checked contract that no check read *)
   List.iter (fun (name,spec)->if List.mem_assoc name source.gadgets || name="program" then
     List.iter (fun (k,_)->if not (Hashtbl.mem spec_reads (name,k)) then fail 0 "UNCHECKED_FIELD"
       (Printf.sprintf "spec %s declares %s, which no check read in this run" name k)) spec) (List.rev source.specs);
   (* Maintained blocks are (i) the program's data register, which the VM charges as blocks of the
      maintenance contract for the whole run, and (ii) patch allocations (`request_ancilla ... patch`),
      which are refused without a contract in every mode. A data register with no maintenance
      contract is charged nothing: not a verdict on printed contracts. *)
   if initial>0 && mcontracts 0=[] && source.mmode=None then fail 0 "MISSING_SPEC"
     (Printf.sprintf "the program has a data register of %d qubits, no maintenance contract and no maintenance declaration (`maintenance explicit` or `maintenance none`): its blocks would be charged no maintenance, unsaid" initial));
 initial,peak,s,not !structured

(* Fields a new option adds to the report, also to a refusal's. Empty without the options. *)
let verdict_extras : (string * string) list ref = ref []
(* rule 7: the checked set-bit certificates, as fields of the report *)
let certificate_extras () =
  if !certificates_checked<>[] then verdict_extras := !verdict_extras @
    ["certificates","["^String.concat "," (List.map (fun (t,pop,pos,base,width,words,set,md5) ->
        obj ["table",json_string t;"pop",json_string pop;"pos",json_string pos;"base",Z.to_string base;"width",json_int width;
             "words",json_int words;"set_bits",json_int set;
             "table_md5",(match md5 with Some h -> json_string h | None -> "null")]) !certificates_checked)^"]";
     (* rule 7's premise, not checked here: what P and Q say of T's words, and that the listing reads them so *)
     "certificates_premise",json_string "the evaluator named by table_md5 computed each certificate's tables from its bounded table's words: P[i] the number of set bits of T[B + i], row i of Q their positions from the top down, padded with zeros; and the listing's loops that run the set bits read P and Q so (a loop bound P[e - B], a bit index Q[(e - B) * W + t]). Neither is checked here"]
(* `--memory-tails` changes what a verdict's peak means (see [memory_tails]): a verdict taken with
   it says so; one taken without it has no such field. *)
let mode_extras () = if !memory_tails then ["memory_tails","true"] else []
let provenance_fields : (string * string) list ref = ref []
let contracts_json () = obj (List.map (fun (name,m)->name,obj (["instances",json_int m.cinstances;"symbolic_instances",json_int m.csymbolic;
    "qubits",(if m.cmeasured>0 then Z.to_string m.cfoot else "null");
    "qubits_region_bound",(if m.cmeasured<m.cinstances then Z.to_string m.cbound else "null")]
  @ (if not !exact_footprints then [] else
      (* how the `qubits` contract was compared: with a per-instance footprint at every check, or
         with the sum over a region at one check or more; and the checks of each kind *)
      ["qubits_check",json_string (if List.exists (fun (k,_)->List.mem k ["above_point_limit";"symbol_without_range";"site_not_placed"]) m.cchecks
         then "region_sum" else "per_instance");
       "qubits_checks",obj (List.map (fun (k,n)->k,json_int n) (List.sort compare m.cchecks))])
  @ [
    "runtime_ns",Z.to_string m.cspan]
  @ Array.to_list (Array.mapi (fun i n->service_fields.(i),json_int n) m.cpeaks)
  @ ["busy_window_ns",(match m.cwindow with Some (a,b) -> "["^Z.to_string a^","^Z.to_string b^"]" | None -> "null")]))
  (List.sort compare (Hashtbl.fold (fun name m l->if contract_measured name then (name,m)::l else l) contract_measures [])))
(* The report's `first` item of a finding: the first offending item, so that a count can be traced
   to the listing. [pf_source]: the parsed listing, for the unit and the text of a line. *)
let pf_source : source option ref = ref None
(* The unit that holds [line] (a gadget's name, or "program") and the statement written there. *)
let pf_statement line = match !pf_source with
  | None -> None
  | Some src ->
    let rec find_line = function
      | [] -> None
      | (n:node)::rest -> if n.line=line then Some n.text else (match find_line n.children with Some t -> Some t | None -> find_line rest) in
    let rec units = function
      | [] -> (match find_line src.body with Some t -> Some ("program",t) | None -> None)
      | (name,(g:gadget))::rest -> (match find_line g.body with Some t -> Some (name,t) | None -> units rest) in
    units src.gadgets
(* A statement without its time stamp, cut to 240 bytes at a character boundary. *)
let pf_cut text =
  let t=trim text in
  let t=if t<>"" && t.[0]='@' then (match find t " ns  " with Some i -> trim (sub t (i+5) (String.length t)) | None -> t) else t in
  if String.length t<=240 then t else (
    let n=ref 240 in
    while !n>0 && Char.code t.[!n] land 0xC0=0x80 do decr n done;
    String.sub t 0 !n^" ...")
let pf_callee text =
  if not (starts "call " text) then None else (
    let rest=sub text 5 (String.length text) in
    Some (trim (match String.index_opt rest '(' with Some i -> sub rest 0 i | None -> rest)))
(* [line]: the statement the finding is counted at (the rule's `first_line`); [cells]: the first
   offending cells (a gate's operands) as the frame that counts them holds them ([pf_cells_text]): numbers at program
   scope, a loop's binder and a parametric walk's formals inside a body; [operand]: the statement's
   own clause that names them, as written; [via]: the statement of the program through which a
   need of a statement inside a gadget reached the program; [port]: for cells of a call's or
   loop's port, the whole port; [inside]: another statement the cells originate at, when the VM
   keeps it. Absent parts are null. *)
let pf_item ?(extent="bits") ?(operand="") ?(via=0) ?port ?(inside=0,"") line (found:(string*string*Z.t) option) =
  if line<=0 then "null" else (
    let str_opt=function Some s -> json_string s | None -> "null" in
    let where l=match pf_statement l with
      | Some (name,text) -> let t=pf_cut text in json_string name,json_string t,str_opt (pf_callee t)
      | None -> "null","null","null" in
    let cells=function
      | Some (registers,addresses,bits) -> ["register",json_string registers;"address",json_string addresses;extent,Z.to_string bits]
      | None -> ["register","null";"address","null";extent,"null"] in
    let name,text,callee=where line in
    obj (["line",json_int line;"unit",name;"statement",text;"callee",callee]
      @ cells found
      @ ["operand",(if operand="" then "null" else json_string (pf_cut operand));
         "via",(if via<=0 || via=line then "null" else (let _,t,c=where via in obj ["line",json_int via;"statement",t;"callee",c]));
         "port",(match port with Some (p:site) -> obj (List.tl (cells (pf_cells_text [p]))) | None -> "null");
         "inside",(match inside with
           | (l,op) when l>0 && l<>line -> let u,t,_=where l in
             obj ["line",json_int l;"unit",u;"statement",t;"operand",(if op="" then "null" else json_string (pf_cut op))]
           | _ -> "null")]))
(* The verdict's `protocol_findings` (report only). [root]: the program's summary of a completed
   walk and whether the program is one straight line of statements; None in a refusal, whose rule
   counts are null. FORMALRV_VM_FINDINGS_TRACE=1 (diagnostics): the program-scope needs and the
   lines of the per-frame findings, on stderr. *)
let pf_scope="Report only: rules this VM does not enforce; nothing here refuses and no other field depends on it. count: record bits, or gate executions; first_line: the least line of a counted finding. first: the first item of that line, null at count 0: line, unit (the gadget holding the line, or program), statement (the listing line without its time stamp, at most 240 bytes), callee (when the statement is a call); register, address, bits (the first offending cells in the listing's operand syntax reg[lo:hi], as the frame that counts them holds them: numbers at program scope, a loop's binder and a gadget's formals inside a body; for a gate its operands and qubits); operand (the statement's own clause that names the cells, as written); via (for cells of a statement inside a gadget that are counted at program scope: the program statement they came through, with its callee); port (for cells of a call's or loop's port: the whole port); inside (another statement the cells originate at, when the VM keeps it). bound exact: the program has no loop, guard, case or call and was compared cell by cell. gate_without_route (C4's rule of the staged compiler, on each frame's own statements): a two-qubit gate with no route statement of its frame that holds every operand, is complete by the gate's start and was not ended by a later route, allocation or release of one of its qubits or by a child that uses one; a frame's count times its calls and trips, guards as taken, the larger of alternatives; bound upper for this rule (a containment not shown counts); the compiler's local-rounds exemption is not applied. read_unwritten: cells a statement reads for which no write complete by the read is found among the other statements and children of its frame, nor of any enclosing frame up to the program; a loop's reads leave as the hull over its trips unless an earlier trip writes them. read_before_decode: the same for a value read (parity, frame update, guard) and a decode or a parity's output. Both bound upper under two conventions of this VM: a producer under a guard or in a case arm counts as run, and a producer port that is a hull (a loop whose trips leave gaps, a group of more than 4096 pieces) counts for all its cells; a cell written again keeps an earlier decode's credit. syndrome_never_decoded: cells of a syndrome write for which no decode input whose read is not before the write's completion is found among the other statements and children of its frame, nor of any enclosing frame up to the program (a loop's pending writes leave as the hull over its trips unless a later trip decodes them); bound upper under the same two conventions, a decode in place of a producer; a cell decoded and written again is counted. syndrome_bits_written, syndrome_bits_decoded: the syndrome bits that statements write and that decodes read, per execution (guards as taken, the larger of alternatives). record_overwrite: record bits outside source registers written by two statements or children of one frame (same address shape), or again by a later trip of a loop (stride below width), summed over walked frames times calls and trips (bound frame_sum: not a bound). record_rewritten_before_read: record bits (of source registers too) that are read (a value read or a decode's input) after something written LATER in the program has written the same cells again, so that the read sees that value and not the one the program had written before it. In a frame: the read's cells that a write (for a value read also a decode) of a later statement or child holds, of the same address shape and issued by the read's last time (the refusing checks make it complete by the first); not the cells that a statement before the reader produces in full after that producer is complete. In a loop whose trips have a period: per read port of the body the bits that later trips' write ports of the same address shape and stride have written again by the read's first time, over the trips that have such a later trip. Summed over walked frames times calls and trips (bound frame_sum: a child's port is a hull of cells with one time window, a child's read port counts its cells once whatever the number of reads behind it, and a guard counts as taken; writes and decodes are compared apart, so a later owner's write is not hidden by an earlier owner's decode that completes after it. Cells of different address shapes are not compared: pairs_not_compared counts the pairs of a read and a group of producers of another shape that the bounds do not show apart, in every frame walked, and above 0 the count may miss reads. By default the count is a rule (RECORD_REWRITTEN; --no-record-order only counts) and those pairs are decided: under an obligation checked where a gadget's formals are numbers, or by cutting the loops whose indices tell the shapes apart). would_refuse_require_specs: the first refusal the checks of --require-specs reach in this run, or null. comment_lines: lines of the listing holding #. untracked_ports above 0: record ports dropped where a site could not be moved or compared; the record counts may then miss reads. Null counts: the walk did not complete, or --bounds-only."
let pf_json (root:(summary*bool) option) =
  let checked=match root with Some _ -> !validate_resources | None -> false in
  let line l=if l>0 then json_int l else "null" in
  let straight=match root with Some (_,straight) -> straight && !pf_lost=0 && not !pf_coarse | None -> false in
  (* [item]: the `first` item, built only for a counted finding *)
  let rule ?(extra=[]) ?(exact_when_straight=true) ?(item=fun () -> "null") loose found =
    let count,first=match found with Some (n,l) when checked -> Some n,l | _ -> None,0 in
    let counted=match count with Some n -> Z.sign n>0 | None -> false in
    obj (["count",(match count with Some n -> Z.to_string n | None -> "null");
      "first_line",(if counted then line first else "null");
      "bound",json_string (if straight && exact_when_straight then "exact" else loose)] @ extra
      @ ["first",(if counted then (try item () with _ -> "null") else "null")]) in
  let frame slot=match root with Some (s,_) -> Some (s.opc.(pf_opc+slot),pf_first.(slot)) | None -> None in
  let frame_item ?extent slot ()=pf_item ?extent pf_first.(slot) pf_first_cells.(slot) in
  let needs ?(registers=true) ?(more=[]) (pick:pf_ports->pf_need list) =
    match (if checked then !pf_root_needs else None) with
    | None -> rule ~extra:more "upper" None
    | Some p ->
      let l=pick p in
      let sites=merge_sites 0 (List.map (fun (n:pf_need)->n.nsite) l) in
      let split=if not registers then [] else
        (let registers=List.sort_uniq compare (List.map (fun (s:site)->s.reg) sites) in
         ["registers",obj (List.map (fun r->r,Z.to_string (pf_bits (List.filter (fun (s:site)->s.reg=r) sites))) registers)]) in
      (* the need of the least line, and of the least address there *)
      let item ()=match List.sort (fun (a:pf_need) (b:pf_need)->
          let c=compare a.nline b.nline in if c<>0 then c else
          let c=compare a.nsite.reg b.nsite.reg in if c<>0 then c else Z.compare a.nsite.base.c b.nsite.base.c) l with
        | (n:pf_need)::_ -> pf_item ~operand:n.ntext ~via:n.nvia n.nline (pf_cells_text [n.nsite])
        | [] -> "null" in
      rule ~extra:(split @ more) ~item "upper" (Some (pf_bits sites,List.fold_left (fun m (n:pf_need)->if m=0 || n.nline<m then n.nline else m) 0 l)) in
  if pf_tracing then (
    let show rule (n:pf_need)=Printf.eprintf "FINDING %s line %d %s[%s%s] bits %s read %s..%s ns\n" rule n.nline n.nsite.reg
      (String.concat "" (List.map (fun (v,k)->Z.to_string k^"*"^v^" + ") n.nsite.base.terms)) (Z.to_string n.nsite.base.c)
      (Z.to_string n.nsite.count) (Z.to_string n.nfirst) (Z.to_string n.nlast) in
    (match !pf_root_needs with
     | Some p -> List.iter (show "read_unwritten") p.nw; List.iter (show "read_before_decode") p.nd;
       List.iter (show "syndrome_never_decoded") p.np
     | None -> ());
    List.iter (fun ((slot,l,reg),n)->Printf.eprintf "FINDING %s line %d %s in %s walked frames\n"
        (match slot with 0 -> "gate_without_route" | 1 -> "record_overwrite" | 2 -> "record_rewritten_before_read"
         | _ -> "record_rewritten_before_read, not compared:")
        l reg (Z.to_string n))
      (List.sort compare (Hashtbl.fold (fun k n acc->(k,n)::acc) pf_lines [])));
  obj ["complete",string_of_bool checked;
    "gate_without_route",rule ~item:(frame_item ~extent:"qubits" 0) "upper" (frame 0);
    "read_before_decode",needs (fun p->p.nd);
    "read_unwritten",needs (fun p->p.nw);
    "syndrome_never_decoded",needs ~registers:false (fun p->p.np)
      ~more:(let cell i=match root with Some (s,_) when checked -> Z.to_string s.opc.(i) | _ -> "null" in
        ["syndrome_bits_written",cell pf_syndrome_written;"syndrome_bits_decoded",cell pf_syndrome_decoded]);
    "record_overwrite",rule ~item:(frame_item 1) "frame_sum" (frame 1);
    (* a child's ports are hulls and time windows: never "exact", also for a program that is one straight line *)
    "record_rewritten_before_read",rule ~extra:["pairs_not_compared",(if checked then string_of_int !pf_uncompared else "null")]
      ~exact_when_straight:false ~item:(frame_item 2) "frame_sum" (frame 2);
    "would_refuse_require_specs",(match !pf_would_refuse with
      | Some (code,l) -> obj ["code",json_string code;"line",json_int l] | None -> "null");
    "comment_lines",obj ["count",json_int !pf_comments;"first_line",line !pf_comment_line];
    "untracked_ports",json_int !pf_lost;
    "scope",json_string pf_scope]
let read_bytes path = let c=open_in_bin path in
  Fun.protect ~finally:(fun ()->close_in_noerr c) (fun ()->really_input_string c (in_channel_length c))
(* The text of a stage folder: its files joined in the order of `sources` (the rule of the folder
   reader; restated here so that the md5 below does not depend on which reader the VM is built with). *)
let stage_bytes dir =
  String.concat "" (List.map (fun n->read_bytes (Filename.concat dir n))
    (List.filter ((<>) "") (List.map String.trim (String.split_on_char '\n' (read_bytes (Filename.concat dir "sources"))))))
(* --machine FILE: the machine the compiler was given. FILE holds one machine block and spec blocks
   (the factory contracts; a maintenance contract if it is authored input). The listing must print
   exactly that machine: every block of FILE is in the listing with the same fields, values and
   units, the listing's machine block and each of its factory contracts is in FILE, and a stage
   folder whose first member is a `.machine` file holds FILE byte for byte. *)
let check_machine_input (source:source) listing path =
  let refuse m=fail 0 "MACHINE_MISMATCH" m in
  let bytes=try read_bytes path with Sys_error m -> refuse ("machine file: "^m) in
  let machine=ref None and specs=ref [] and rounds=ref [] and msources=ref [] in
  (try
    let lines=List.filter_map (fun (n,s)->
        let s=List.hd (String.split_on_char '#' s) in
        if trim s="" then None else (
          let depth=ref 0 in while !depth<String.length s && s.[!depth]=' ' do incr depth done;
          Some (!depth,trim s,n)))
      (List.mapi (fun i s->i+1,s) (String.split_on_char '\n' bytes)) in
    let a=Array.of_list lines and i=ref 0 in
    let closed text =
      let b=Buffer.create 200 in Buffer.add_string b text;
      while not(String.contains (Buffer.contents b) '}') && !i<Array.length a do
        let _,t,_=a.(!i) in incr i; Buffer.add_char b ' ';Buffer.add_string b t done;
      Buffer.contents b in
    while !i<Array.length a do
      let indent,text,line=a.(!i) in incr i;
      if indent<>0 then fail line "INDENTATION" "unexpected top-level indentation";
      if starts "machine " text then (
        if !machine<>None then fail line "MACHINE" "duplicate machine";
        machine:=Some (fields line (machine_units @ optional_machine_units) (closed text)))
      else if starts "spec " text && ends ":" text then (
        let name=trim(sub text 5 (String.length text-1)) in
        if List.mem_assoc name !specs then fail line "SPEC" ("duplicate spec "^name);
        if !i>=Array.length a then fail line "SPEC" "missing resource clause";
        let d,t,l=a.(!i) in incr i;
        if d=0 || not(starts "resource " t) then fail l "SPEC" "expected indented resource clause";
        specs:=(name,fields l (units_of_spec name) (closed t)):: !specs;
        if premise_name name<>None then (
          match (if !i<Array.length a then (let d,t,_=a.(!i) in if d>0 then premise_source_of t else None) else None) with
          | Some s -> incr i; msources:=(Option.get (premise_name name),s):: !msources
          | None -> fail l "PREMISE" ("spec "^name^": the resource clause is followed by source \"<the paper's claim>\""));
        if !i<Array.length a then (let d,t,_=a.(!i) in if d>0 && starts "resource_interface " t then incr i);
        if !i<Array.length a then (let d,t,_=a.(!i) in if d>0 && starts "round_body " t then (
          incr i; rounds:=(name,trim(sub t 11 (String.length t))):: !rounds)))
      else fail line "SYNTAX" "a machine file holds one machine block and spec blocks"
    done
  with Error(code,message,line) -> refuse (Printf.sprintf "machine file line %d: %s: %s" line code message));
  (* a quantity written with a scaled unit is its value: `1 ppt` in the machine file and `1000 ppq`
     in the listing (or `1 us` and `1000 ns`) are one field *)
  let norm l=List.map (fun (k,e)->k,(match e with
    | Bin('*',N a,N b) -> let z=Z.mul (Z.of_int a) (Z.of_int b) in if Z.fits_int z then N (Z.to_int z) else e
    | e -> e)) l in
  let same a b=List.sort compare (norm a)=List.sort compare (norm b) in
  let differing a b=
    let a=norm a and b=norm b in
    let keys=List.sort_uniq compare (List.map fst a @ List.map fst b) in
    String.concat ", " (List.filter (fun k->List.assoc_opt k a<>List.assoc_opt k b) keys) in
  (match !machine with
   | None -> refuse "the machine file has no machine block"
   | Some m -> if not (same m source.mraw) then
       refuse ("the listing's machine block differs from the machine file in: "^differing m source.mraw));
  List.iter (fun (name,spec)->match List.assoc_opt name source.specs with
    | None -> refuse ("spec "^name^" of the machine file is not in the listing")
    | Some s -> if not (same spec s) then
        refuse (Printf.sprintf "spec %s of the listing differs from the machine file in: %s" name (differing spec s));
      if List.assoc_opt name !rounds<>Option.map fst (List.assoc_opt name source.round_bodies) then
        refuse ("spec "^name^": round_body of the listing differs from the machine file")) !specs;
  List.iter (fun (name,_)->if (List.mem name ["factory";"factory_ccz";"factory_autoccz";"factory_y"] || input_name name<>None || premise_name name<>None) && not (List.mem_assoc name !specs) then
    refuse ("the listing's spec "^name^" is not in the machine file")) source.specs;
  (* the premise rule: a premise's claim is the machine file's, word for word *)
  List.iter (fun (n,s)->if List.assoc_opt n !msources<>Some s then
    refuse ("spec premise."^n^": the listing's source line differs from the machine file's")) !premise_sources;
  (if (try Sys.is_directory listing with Sys_error _ -> false) then
     match List.filter ((<>) "") (List.map String.trim (String.split_on_char '\n' (read_bytes (Filename.concat listing "sources")))) with
     | first :: _ when ends ".machine" first ->
       if read_bytes (Filename.concat listing first)<>bytes then
         refuse ("the stage folder's member "^first^" is not byte-equal to the machine file")
     | _ -> ());
  verdict_extras:= !verdict_extras @ ["machine_input",obj["path",json_string path;"md5",json_string (Digest.to_hex (Digest.string bytes))]]
let () =
 let file=ref "" and json=ref false and inputs=ref "" and machine_file=ref "" and provenance=ref false in
 Arg.parse ["--json",Arg.Set json,"emit structured JSON";
   "--inputs",Arg.Set_string inputs,"explicit scalars, finite tables, and universally bounded guard tables";
   "--bounds-only",Arg.Clear validate_resources,"conditional envelopes without allocation admission";
   "--classical-memory",Arg.Set cm_on,"report the classical-memory peak (always reported when the machine declares classical_memory)";
   "--output-records",Arg.String (fun s->cm_on:=true;cm_outputs:=s),"record cells that are program outputs, live to the program's end: \"c[lo:hi], ...\"";
   "--stored-tables",Arg.String (fun s->cm_on:=true;cm_stored:=split s),"declared tables held in classical memory for the whole run: \"T, ...\" (default: generated, not charged)";
   "--validate-resources",Arg.Set validate_resources,"require compositional allocation and exclusive-use admission";
   "--no-record-order",Arg.Clear record_order,"do not refuse a read of record bits that something written later in the program has written again by then; `protocol_findings.record_rewritten_before_read` only counts them (without this option such a read is refused, RECORD_REWRITTEN, and a loop whose later trips do so is cut to single trips, which are compared)";
   "--record-order",Arg.Set record_order,"the rule of record order, which is the default (kept for command lines that name it)";
   "--trips",Arg.Set_string only_trips,"with --inner J: walk the J-th statement, a loop `for A <= v < B step S ns:` whose body statements have time stamps, over its trips max(A, LO) .. min(B, HI) - 1 only (\"LO:HI\"), each at its own time: a part of that loop for a localized audit; the verdict then has program_trips";
   "--inner",Arg.Set_int only_inner,"with --statement K: walk only the J-th top-level statement of the body of the gadget that statement calls (1 is the first), as written: a piece of that call for a localized audit; the verdict then has program_inner \"G:J/N\" and is not the listing's (--require-specs refuses it)";
   "--statement",Arg.Set_int only_statement,"walk the program's K-th top-level statement only (1 is the first), as written: a piece of the listing for a localized audit; the verdict then has program_statement \"K/N\" and is not the listing's (--require-specs refuses it)";
   "--memory-tails",Arg.Set memory_tails,"charge a call, and a loop's trip in flight, the storage its body still holds at its age instead of its peak until it ends (docs/design/VM_PEAK_STAIRCASE.md section 9; also FORMALRV_VM_MEMORY_TAILS=1); the verdict then has memory_tails: true";
   "--root",Arg.Set_string only_root,"walk one call of a gadget as the program: \"G(argument, ...)\" at time 0, arguments as in a call statement, or @FILE holding that text (a piece for a localized audit of a gadget below the top level); the verdict then has program_root and is not the listing's (--require-specs refuses it)";
   "--require-specs",Arg.Set require_specs,"default-mode verdict on the printed contracts only: every called gadget has a complete constant contract, and every printed contract was checked against a body";
   "--machine",Arg.Set_string machine_file,"the machine input file: the listing's machine block and factory contracts must equal it";
   "--report-contracts",Arg.Set report_contracts,"add the per-gadget measurements (contracts, unreached_gadgets) to the report, as --require-specs does, with no other effect";
   "--exact-footprints",Arg.Set exact_footprints,"measure every gadget footprint at the called instances: a parametric walk whose borrowed sites may coincide is not used (slower)";
   "--provenance",Arg.Set provenance,"add the provenance block to the report: md5 of the listing text, the machine file and the inputs file, the mode and the VM source (always added under --require-specs)";
   "--reactive-uniform",Arg.String (fun t ->
     reactive_uniform:=List.map (fun part ->
       let part=String.trim part in
       match String.index_opt part '[', String.index_opt part ':', String.index_opt part ']' with
       | Some a, Some c, Some b when a<c && c<b && b=String.length part-1 ->
         (String.trim (String.sub part 0 a),Z.of_string (String.trim (String.sub part (a+1) (c-a-1))),
          Z.of_string (String.trim (String.sub part (c+1) (b-c-1))))
       | _ -> raise (Arg.Bad ("--reactive-uniform: a band is NAME[LO:HI], not "^part)))
       (String.split_on_char ',' t)),
   "rule 4 (docs/design/VM_REACTIVE_EXPECTED_TIME.md): record bands \"m[LO:HI], ...\" whose bits are independent fair coins; the verdict adds reactive_expected_runtime, an upper bound on the expected time of a reactive run that skips the guards on one such band at cuts";
  "--reactive-pass",Arg.String (fun t -> reactive_pass:=Some (Z.of_string t)),
   "internal: the second pass of rule 4, run by the VM itself; prints only reactive_expected_runtime";
  "--collect-contract-violations",Arg.Set collect_violations,"list every contract field below its measurement instead of stopping at the first; never a validated status"] (fun s->if !file<>"" then raise(Arg.Bad "one SysProg file required");file:=s) "resource_vm FILE.sysprog [--json] [--validate-resources]";
 let started=Sys.time() in
 (* a refusal met after a global limit was passed, kept beside the INCONCLUSIVE it becomes *)
 let after_limit=ref None in
 at_exit (fun () -> in_exit:=true);
 List.iter (fun v -> match Sys.getenv_opt v with
   | Some spec -> check_diag_out v (if v<>"FORMALRV_VM_MEMPROF" then spec else match String.rindex_opt spec ':' with
       | Some i when i > 1 && Option.is_some (float_of_string_opt (String.sub spec (i+1) (String.length spec - i - 1))) -> String.sub spec 0 i
       | _ -> spec)
   | None -> ()) ["FORMALRV_VM_DIAG";"FORMALRV_VM_MEASURE";"FORMALRV_VM_MEMPROF"];
 (try (try (try
  (* a test: FORMALRV_VM_TEST_CHILD_FAIL=io, the reactive second pass cannot read its input *)
  if !reactive_pass<>None && Sys.getenv_opt "FORMALRV_VM_TEST_CHILD_FAIL"=Some "io" then
    raise (Sys_error "test hook: the second pass's input is gone");
  if !file="" then fail 0 "INPUT" "one SysProg file required";
  if !inputs<>"" then read_inputs !inputs;
  (* the md5 of the exact text validated (a stage folder: its files joined in `sources` order) *)
  let listing_hex ()=Digest.to_hex (if (try Sys.is_directory !file with Sys_error _ -> false)
    then Digest.string (stage_bytes !file) else Digest.file !file) in
  if !require_specs || !provenance then (
    (* What this verdict is about, computed here so that a checker can recompute it: the md5 of the
       exact text validated (a stage folder: its files joined in `sources` order), of the machine
       file and of the inputs file as given; the charging mode and the switches that change what a
       verdict means; the sha1 of the VM sources this binary was built from. In a refusal too. *)
    let md5_of path=if path="" then "null" else json_string (Digest.to_hex (Digest.file path)) in
    let listing_md5=json_string (listing_hex ()) in
    let inputs_md5=md5_of !inputs in
    verdict_extras:=(if !require_specs then ["require_specs","true";"listing_md5",listing_md5;"inputs_md5",inputs_md5] else [])
      ; provenance_fields:=(["listing_md5",listing_md5;"machine_md5",md5_of !machine_file;"inputs_md5",inputs_md5;
          "mode",json_string (if Sys.getenv_opt "FORMALRV_VM_ACTUAL_SERVICES"=Some "1" then "measured-services" else "default");
          "require_specs",string_of_bool !require_specs;"bounds_only",string_of_bool (not !validate_resources);
          "loc_count_only",string_of_bool loc_count_only;
          (* the other switches that change what is checked or reported, as given on the command line *)
          "classical_memory",string_of_bool !cm_on;
          "output_records",(if !cm_outputs="" then "null" else json_string !cm_outputs);
          "stored_tables","["^String.concat "," (List.map json_string !cm_stored)^"]";
          "collect_contract_violations",string_of_bool !collect_violations;
          "report_contracts",string_of_bool !report_contracts;
          "exact_footprints",string_of_bool !exact_footprints;
          "vm_source_sha1",json_string Vm_source_id.resource_vm;"vm_symsum_sha1",json_string Vm_source_id.symsum;
          "environment",environment_provenance ()]));
  let source=parse !file in
  certificate_extras ();
  let source=if !only_statement=0 then source else (
    let n=List.length source.body and k= !only_statement in
    verdict_extras:= !verdict_extras @ ["program_statement",json_string (Printf.sprintf "%d/%d" k n)];
    if k<1 || k>n then fail 0 "MODE" (Printf.sprintf "--statement %d: the program has %d top-level statements" k n);
    {source with body=[List.nth source.body (k-1)]}) in
  if !only_trips<>"" && !only_inner=0 then fail 0 "MODE" "--trips LO:HI needs --inner J: the loop whose trips are taken";
  let find_sub t w =
    let lt=String.length t and lw=String.length w in
    let rec go i = if i+lw>lt then None else if String.sub t i lw=w then Some i else go (i+1) in go 0 in
  let source=if !only_inner=0 then source else (
    if !only_statement=0 then fail 0 "MODE" "--inner J needs --statement K: the call whose gadget's body is reduced";
    let call=match source.body with [n] when n.children=[] -> n | _ -> fail 0 "MODE" "--inner: the statement is not one call" in
    let text=call.text in
    (* the statement's time stamp and the rest, as the walker reads them: the first unit word after
       a complete expression *)
    let re=pattern_re "[ \t]+\\(ns\\|us\\|µs\\|ms\\|s\\)[ \t]+" in
    let unit_word from = match (try Some (Str.search_forward re text from) with Not_found -> None) with
      | Some at -> Some (at,Str.match_end ())
      | None -> None in
    let not_a_call ()=fail call.line "MODE" "--inner: the statement is not a call of a gadget" in
    if not (starts "@" text) then not_a_call ();
    let rec complete = function
      | None -> not_a_call ()
      | Some (at,after) ->
        if (try ignore (expression call.line (trim (sub text 1 at))); true with Error _ -> false) then (at,after)
        else complete (unit_word (at+1)) in
    let _,after=complete (unit_word 1) in
    let head=sub text 0 after and tail=trim (sub text after (String.length text)) in
    if not (starts "call " tail) then not_a_call ();
    let name,args=split_at call.line (sub tail 5 (String.length tail)) "(" in
    let name=trim name in
    (* `call uncompute g(...)` runs the inverse gadget the listing declares as !rev!g, as the walker reads it *)
    let gname=if starts "uncompute " name then "!rev!"^trim (sub name 10 (String.length name)) else name in
    let g=match List.assoc_opt gname source.gadgets with Some g -> g | None -> fail call.line "MODE" ("--inner: the listing has no gadget "^gname) in
    let n=List.length g.body and j= !only_inner in
    if j<1 || j>n then fail call.line "MODE" (Printf.sprintf "--inner %d: %s has %d top-level statements" j gname n);
    verdict_extras:= !verdict_extras @ ["program_inner",json_string (Printf.sprintf "%s:%d/%d" gname j n)];
    (* The call of statement K only is given a copy of G whose body is the J-th statement: every
       other call of G (G's own, or another gadget's) keeps G's whole body, and the copy's
       measurements are reported under its own name. *)
    let copy=gname^"~inner" in
    if List.mem_assoc copy source.gadgets || List.mem_assoc copy source.specs then
      fail call.line "MODE" ("--inner: the listing already names "^copy);
    let stmt=List.nth g.body (j-1) in
    let stmt=if !only_trips="" then stmt else (
      let lo,hi=match String.split_on_char ':' !only_trips with
        | [a;b] -> trim a,trim b
        | _ -> fail 0 "MODE" "--trips takes LO:HI" in
      ignore (natural_z 0 lo); ignore (natural_z 0 hi);
      let t=stmt.text in
      let form ()=fail stmt.line "MODE" "--trips: the statement is not a loop `for A <= v < B step S ns:` or `every P ns:` whose body statements have time stamps" in
      if not (starts "for " t) || not (ends " ns:" t) || stmt.children=[] then form ();
      let after_for=sub t 4 (String.length t) in
      let i_le=match find_sub after_for " <= " with Some i -> i | None -> form () in
      let a=sub after_for 0 i_le and rest=sub after_for (i_le+4) (String.length after_for) in
      let i_lt=match find_sub rest " < " with Some i -> i | None -> form () in
      let v=trim (sub rest 0 i_lt) and rest=sub rest (i_lt+3) (String.length rest) in
      let every,i_step=match find_sub rest " step ", find_sub rest " every " with
        | Some i, None -> false,i
        | None, Some i -> true,i
        | _ -> form () in
      let b=sub rest 0 i_step and step=sub rest (i_step+(if every then 7 else 6)) (String.length rest-4) in
      let ident c=match c with 'a'..'z'|'A'..'Z'|'0'..'9'|'_'|'\'' -> true | _ -> false in
      if v="" || not (String.for_all ident v) then form ();
      let binder="rv_trips_skip" in
      (* the move is pasted into the body's time stamps, where the loop's index is bound: A or B
         naming an outer value spelled as the index would be captured, as would any name spelled
         as the sum's binder; both are refused *)
      let names_word e w=
        let n=String.length e and lw=String.length w in
        let rec go i=i+lw<=n && ((String.sub e i lw=w && (i=0 || not (ident e.[i-1])) && (i+lw=n || not (ident e.[i+lw]))) || go (i+1)) in
        go 0 in
      let rec texts (n:node)=n.text :: List.concat_map texts n.children in
      if List.exists (fun e -> find_sub e binder<>None) (texts stmt) || names_word a v || names_word b v then
        fail stmt.line "MODE" ("--trips: the loop's bounds name its index "^v^", or the loop names "^binder);
      (* S with the loop's index written as t + A *)
      let subst e=
        let n=String.length e and buf=Buffer.create (String.length e+64) in
        let i=ref 0 in
        while !i<n do
          if ident e.[!i] then (
            let j=ref !i in while !j<n && ident e.[!j] do incr j done;
            let w=String.sub e !i (!j - !i) in
            Buffer.add_string buf (if w=v then "("^binder^" + ("^a^"))" else w); i:= !j)
          else (Buffer.add_char buf e.[!i]; incr i)
        done; Buffer.contents buf in
      let mx=Printf.sprintf "%s + ((%s) - %s)" lo a lo in
      let x=Printf.sprintf "(%s) - ((%s) - (%s))" mx mx b in
      let my=Printf.sprintf "%s + ((%s) - %s)" hi x hi in
      let y=Printf.sprintf "(%s) - ((%s) - (%s))" my my b in
      (* an `every P` loop: trip v starts (v - A)*P after the loop; P does not depend on v *)
      if every && subst step<>step then form ();
      let offset=if every then Printf.sprintf "((%s) - (%s))*(%s)" x a step
        else Printf.sprintf "(Σ %s < (%s) - (%s) . %s)" binder x a (subst step) in
      let children=List.map (fun (c:node) ->
        let ct=c.text in
        if not (starts "@" ct) then form ();
        let re=pattern_re "[ \t]+\\(ns\\|us\\|µs\\|ms\\|s\\)[ \t]+" in
        let unit_word from = match (try Some (Str.search_forward re ct from) with Not_found -> None) with
          | Some at -> Some (at,Str.matched_group 1 ct,Str.match_end ())
          | None -> None in
        let rec complete = function
          | None -> form ()
          | Some (at,u,after) ->
            if (try ignore (expression c.line (trim (sub ct 1 at))); true with Error _ -> false) then (at,u,after)
            else complete (unit_word (at+1)) in
        let at,u,after=complete (unit_word 1) in
        if u<>"ns" then form ();
        {c with text=Printf.sprintf "@(%s) + (%s) ns  %s" (trim (sub ct 1 at)) offset (sub ct after (String.length ct))}) stmt.children in
      verdict_extras:= !verdict_extras @ ["program_trips",json_string !only_trips];
      {stmt with text=Printf.sprintf "for %s <= %s < %s %s %s ns:" x v y (if every then "every" else "step") step; children}) in
    (* the copy keeps G's printed contract, against which the part is checked as G's body would be *)
    let specs=match List.assoc_opt gname source.specs with Some sp -> (copy,sp)::source.specs | None -> source.specs in
    {source with body=[{call with text=head^"call "^copy^"("^args}]; specs;
      gadgets=(copy,{g with name=copy;body=[stmt]})::source.gadgets}) in
  let source=if !only_root="" then source else (
    (* `--root @FILE`: the call is the file's text (a compiled listing's argument expressions can
       be longer than a command line) *)
    let call=trim (if starts "@" !only_root then
        (try In_channel.with_open_bin (sub !only_root 1 (String.length !only_root)) In_channel.input_all
         with Sys_error m -> fail 0 "MODE" ("--root: "^m))
      else !only_root) in
    verdict_extras:= !verdict_extras @ ["program_root",json_string (if String.length call>200 then String.sub call 0 200^"..." else call)];
    if !only_statement<>0 then fail 0 "MODE" "--root and --statement are two ways to choose the program's body: give one";
    let name=match String.index_opt call '(' with Some i -> trim (String.sub call 0 i) | None -> "" in
    if name="" || not (ends ")" call) then fail 0 "MODE" "--root takes a call: G(argument, ...)";
    if not (List.mem_assoc name source.gadgets) then fail 0 "MODE" ("--root: the listing has no gadget "^name);
    (* the line of the program's first statement, for a refusal's place (0 for an empty body) *)
    let line=match source.body with n::_ -> n.line | [] -> 0 in
    {source with body=[{text="@0 ns  call "^call;line;children=[]}]}) in
  pf_source:=Some source;
  machine_given:= !machine_file<>"";
  if !machine_file<>"" then check_machine_input source !file !machine_file;
  (* rule 4: the main pass walks without the bands *)
  let bands= !reactive_uniform in
  if !reactive_pass=None then reactive_uniform:=[];
  let initial,peak,s,lifetimes=
    (* a strict parameter's refusal is taken by the parametric walk that owns the parameter
       ([Param_refusal]); one that reached no such walk is a defect of the VM, reported as one *)
    try interpret source with Param_refusal (reason,at) ->
      raise (Error("INTERNAL","a refusal on a strict parameter reached no parametric walk: "^reason,at)) in
  (* rule 4, the second pass: only the reactive object, bounded by the verdict's runtime *)
  (match !reactive_pass with
   | Some main_finish ->
     let counted=List.filter (fun ((g:site),_,_,_) -> g.base.terms=[] && g.top=None
         && List.exists (fun (r,lo,hi) -> r=g.reg && Z.leq lo g.base.c && Z.leq (Z.add g.base.c g.count) hi) bands) s.credit in
     let c=List.fold_left (fun a (_,w,n,_) -> Q.add a (Q.make (Z.mul n w) (Z.of_int 2))) Q.zero counted in
     let e=Q.min (Q.sub (Q.of_bigint s.finish) c) (Q.of_bigint main_finish) in
     (match !limit_hit with Some (_,l,m) -> raise (Time_limit (l,m)) | None -> ());
     spill_final ();
     print_endline (obj (["status",json_string "COMPUTED";"upper_bound_ns",json_string (Q.to_string e);
       "upper_bound_ns_float",Printf.sprintf "%.3f" (Q.to_float e);
       "saving_ns",json_string (Q.to_string (Q.sub (Q.of_bigint main_finish) e));
       "second_pass_runtime_ns",Z.to_string s.finish;
       "guards_counted",Z.to_string (List.fold_left (fun a (_,_,n,_) -> Z.add a n) Z.zero counted);
       "guards_at_cuts",Z.to_string (List.fold_left (fun a (_,_,n,_) -> Z.add a n) Z.zero s.credit);
       "premise",json_string "the bits of the declared bands are independent fair coins when written, independent of the other records";
       "bands","["^String.concat "," (List.map (fun (r,lo,hi) -> json_string (Printf.sprintf "%s[%s:%s]" r (Z.to_string lo) (Z.to_string hi))) bands)^"]";
       "off",string_of_bool !reactive_off]
       @ (if !local_limits=[] then [] else ["work_limits_recovered",local_limits_json ()])));
     exit 0
   | None -> ());
  (* Rule U1 (docs/design/VM_SOURCE_RECORD_ORDER.md, issue #37): a source record cell is classical
     memory that only a store writes. A read of one before a write of it listed later sees no
     value the program wrote: refused. A read of one no write meets sees its initial value, 0
     (owner, 4 November 2026): admitted and reported. *)
  (* A part of the program (--statement, --inner, --root) may read cells its rest stores: the rule
     is not applied there, and the verdict says so, as the record checks across parts are not. *)
  if !validate_resources && not loc_count_only then (
    if !only_statement<>0 || !only_root<>"" then
      verdict_extras:= !verdict_extras @ ["source_record_reads",json_string
        "not checked: the walk is a part of the program (--statement, --inner or --root), whose source records may be written outside it"]
    else (
      if !pf_lost>0 && !pf_source_read then
        fail 0 "SOURCE_RECORD_UNTRACKED" (Printf.sprintf
          "%d record port(s) were dropped (untracked_ports), so not every read of a source record can be shown written before it" !pf_lost);
      (* refused: a read every cell of which is read before a write of it listed later; admitted
         and reported: a read of cells no write of the program meets (their initial value, 0),
         and a read whose cells meet a write that the VM cannot show covers them or comes after it
         (hulls, address shapes, loop trips) *)
      (match !pf_source_open with
       | [] -> ()
       | (n0::_ as l) ->
         let n=List.fold_left (fun (m:pf_need) (n:pf_need)->if n.nline<m.nline then n else m) n0 l in
         fail n.nline "SOURCE_RECORD_UNWRITTEN" (Printf.sprintf
           "source record bits (at most %s) are read before every write of them in the listing's order, the first at %s ns by `%s`"
           (Z.to_string (pf_bits (merge_sites 0 (List.map (fun (n:pf_need)->n.nsite) l))))
           (Z.to_string n.nfirst) n.ntext));
      match !pf_root_needs with
      | Some _ ->
        let bits l=Z.to_string (pf_bits (merge_sites 0 (List.map (fun (n:pf_need)->n.nsite) l))) in
        let initial=match !pf_source_initial with
          | [] -> []
          | (n0::_ as l) ->
            let n=List.fold_left (fun (m:pf_need) (n:pf_need)->if n.nline<m.nline then n else m) n0 l in
            [Printf.sprintf "read at their initial value: at most %s bits (no write of the program meets them), the first at %s ns by `%s`"
               (bits l) (Z.to_string n.nfirst) n.ntext]
        and rest=match !pf_source_rest with
          | [] -> []
          | l -> [Printf.sprintf "not shown written: at most %s bits of source records meet a write the VM cannot show covers them or comes after them (rule U1 refuses only reads before a write of their cells listed later)" (bits l)] in
        verdict_extras:= !verdict_extras @ ["source_record_reads",json_string (match initial @ rest with
          | [] -> "checked: every read of a source record is covered by a write before it"
          | parts -> String.concat "; " parts)]
      | None -> ()));
  (* a global limit passed in the main pass ends the run before a second pass *)
  (match !limit_hit with Some (_,l,m) -> raise (Time_limit (l,m)) | None -> ());
  let reactive_field=if bands=[] || not !json then [] else (
    (* the same command line, with the second pass's flag; its one line of output is the object *)
    let out=try Filename.temp_file "resource_vm_reactive" ".json" with Sys_error m ->
      vm_failure "TEMP_IO" ("the second pass's output file cannot be made in the temporary directory: "^io_reason m) in
    at_exit (fun () -> try Sys.remove out with Sys_error _ -> ());
    let args=List.tl (Array.to_list Sys.argv) @ ["--reactive-pass";Z.to_string s.finish] in
    let cmd=String.concat " " (List.map Filename.quote (Sys.executable_name :: args)) ^ " > " ^ Filename.quote out in
    let rc=Sys.command cmd in
    let text=try let ic=open_in_bin out in let n=in_channel_length ic in let t=really_input_string ic n in close_in ic; String.trim t with Sys_error _ -> "" in
    (try Sys.remove out with Sys_error _ -> ());
    (* Only the second pass's own object is taken: COMPUTED or REFUSED (any refusal of its walk) with
       exit 0, INCONCLUSIVE with exit 3, and with exit 2 only the loop partitions it could not
       localize (NONUNIFORM_LOOP, its Split_loop and Residue_split ends). Any other end (IO, a VM
       failure, a signal, an exception, no object) is a VM failure of this run. *)
    let is st=let p="{\"status\":\""^st^"\"" in
      String.length text>String.length p && String.sub text 0 (String.length p)=p
      && text.[String.length text-1]='}' && not (String.contains text '\n') in
    let partition=let p="{\"status\":\"ERROR\",\"code\":\"NONUNIFORM_LOOP\"" in
      is "ERROR" && String.length text>String.length p && String.sub text 0 (String.length p)=p in
    (* a second pass stopped by a signal (^C reaches the process group): this run stops with it *)
    if rc>128 && rc<160 then (prerr_endline (Printf.sprintf "resource_vm: the reactive second pass was stopped by a signal (exit %d)" rc); exit rc);
    if not ((rc=0 && (is "COMPUTED" || is "REFUSED")) || (rc=2 && partition) || (rc=3 && is "INCONCLUSIVE")) then
      vm_failure "REACTIVE_PASS" (Printf.sprintf "the reactive second pass exited %d %s" rc
        (if text="" then "with no output" else if text.[0]='{' then "with an object that is not a second pass's" else "with output that is no object"));
    let text=if text<>"" && text.[0]='{' then text
      else obj ["status",json_string "NOT_COMPUTED";"reason",json_string "the second pass printed no object"] in
    ["reactive_expected_runtime",text]) in
  let result=obj ((if !supply_out=[] then [] else ["factory_supply",obj !supply_out]) @ !premise_verdict @ ["status",json_string(if loc_count_only then "LOCATION_COUNT_ONLY" else if !validate_resources then "RESOURCE_VALIDATED" else "RESOURCE_BOUND");"mode",json_string "resource-only-upper-bound";
    "full_resource_validation",string_of_bool !validate_resources;
    "allocation_lifetimes",json_string(if !validate_resources then "checked_compositionally" else if lifetimes then "checked_straight_line" else "not_validated_structured");
    "source",json_string !file;"initial_data_qubits",json_int initial;
    "machine",obj(List.map(fun(k,n)->k,obj["value",json_int n;"unit",json_string(List.assoc k (machine_units @ optional_machine_units))])source.machine);
    "peak_qubits_upper_bound",json_int peak;"location",obj !location_out;"runtime_upper_bound_ns",Z.to_string s.finish]
    (* Rule 4: present only under --reactive-uniform, from its own pass *)
    @ reactive_field
    @ [
    "service_reservations",obj(Array.to_list(Array.mapi(fun i n->service_names.(i),json_int n)s.services));
    "dynamic_instruction_count",Z.to_string s.ops;"dynamic_call_count",Z.to_string s.calls;
    "instruction_count_interpretation",json_string "upper bounds, including optional branches";
    "universally_bounded_tables","["^String.concat "," (Hashtbl.fold(fun name (extent,lower,upper) rows ->
      obj["name",json_string name;"extent",json_int extent;
          "lower_inclusive",Z.to_string lower;"upper_inclusive",Z.to_string upper]::rows) bounded_tables [] |> List.sort compare)^"]"]
    (* Present only when a bounded-table read was charged at its upper end: the result is then an
       envelope over the table's values, and each such read is named with how often it was charged. *)
    @ (let targs=List.filter (fun (k,_) -> Hashtbl.mem table_argument_index k) s.envelope in
       if targs=[] then [] else ["abstracted_table_arguments","["^String.concat ","
      (List.map (fun ((name,at,use),n) ->
        let lo,hi=Option.value ~default:(Z.zero,Z.zero) (Hashtbl.find_opt envelope_ranges (name,at,use)) in
        let il,ih=Hashtbl.find table_argument_index (name,at,use) in
        obj["table",json_string name;"line",json_int at;"use",json_string use;
            "index_lower_inclusive",Z.to_string il;"index_upper_inclusive",Z.to_string ih;
            "value_lower_inclusive",Z.to_string lo;"value_upper_inclusive",Z.to_string hi;"calls_charged",Z.to_string n])
        (List.sort (fun ((a,l,u),_) ((b,m,v),_) -> compare (l,a,u) (m,b,v)) targs))^"]";
       "abstracted_table_arguments_interpretation",json_string "every figure is an upper bound over all table values in the listed ranges, not the figure of the supplied table"])
    @ (if Hashtbl.length table_argument_declined=0 then [] else ["table_arguments_declined","["^String.concat ","
      (List.map (fun ((at,callee,index,table,cls),n) ->
        obj["table",json_string table;"line",json_int at;"callee",json_string callee;"argument",json_int index;
            "reason",json_string cls;"attempts",json_int n])
        (List.sort compare (Hashtbl.fold (fun k n acc -> (k,n)::acc) table_argument_declined [])))^"]"])
    @ (let s={s with envelope=List.filter (fun (k,_) -> not (Hashtbl.mem table_argument_index k)) s.envelope} in
       if s.envelope=[] then [] else ["bounded_table_envelope","["^String.concat ","
      (List.map (fun ((name,at,use),n) ->
        let lo,hi=Option.value ~default:(Z.zero,Z.zero) (Hashtbl.find_opt envelope_ranges (name,at,use)) in
        obj["table",json_string name;"line",json_int at;"use",json_string use;
            "lower_inclusive",Z.to_string lo;"charged_upper",Z.to_string hi;"charged_arms",Z.to_string n])
        (List.sort (fun ((a,l,u),_) ((b,m,v),_) -> compare (l,a,u) (m,b,v)) s.envelope))^"]"]) @ [
    "summary_nodes_visited",json_int !seen_nodes;"cached_gadget_instances",json_int(!cache_adds);
    "summary_cache_hits",json_int !cache_hits;"compressed_loops",string_of_bool s.compressed;
    (* the called gadgets that have no contract: what the program's summary reached ([reach]) *)
    "inferred_gadget_specs","["^String.concat "," (List.map json_string (List.sort compare
      (List.filter (fun n->reach_has !program_reach n && not (List.mem_assoc n source.specs)) (List.map fst source.gadgets))))^"]";
    "cpu_seconds",Printf.sprintf "%.6f" (Sys.time()-.started);
    "scope",json_string (if !validate_resources then
      "Resource admission for the printed schedule: physical register bounds, compositional allocation/release identities, exclusive qubit use, machine capacities, and gadget/program upper budgets. Factory internals are the authored service contract. Conservative loop/call envelopes and all-taken guards. Does not certify quantum semantics, classical record causality/SSA, declarative protocol interfaces, lower bounds, or optimality."
      else "Quantitative resource admission for the printed schedule, conditional on valid operand ownership/allocation identities. Loop/call envelopes are conservative; guarded counts use the all-taken bound. Checks machine capacities and program upper budgets. Does not certify quantum semantics, causal order, operand ownership/SSA, gadget borrowed-wire qubit specs, lower bounds, or optimality.");
    "protocol_findings",pf_json (Some (s,lifetimes)) ]
    @ (if !cm_on then ["classical_memory_peak_bits",Z.to_string !cm_total;"syndrome_register_peak_bits",Z.to_string !cm_backlog;
        "classical_memory_breakdown",obj !cm_breakdown] else [])
    @ (match cm_export_hull with
       | Some n when !cm_on -> ["classical_memory_export_hull",obj ["limit",string_of_int n;"frames_hulled",string_of_int !cm_hulled;
           "parity_families_by_interval",string_of_int !cm_family_interval;
           "interpretation",json_string "a frame's classical exports above the limit are kept as one hull per register, shape and read class (possible writes): the classical-memory figures and the record-liveness protocol counts are upper bounds of the exact ones; the verdict does not depend on them unless a classical_memory capacity is declared"]]
       | _ -> [])
    @ !verdict_extras @ mode_extras ()
    @ (if !provenance_fields=[] then [] else ["provenance",obj (!provenance_fields
        (* the maintenance mode the listing declares (null: none declared; null in a refusal raised before the listing was read) *)
        @ ["maintenance",(match !maintenance_declared with Some m -> json_string m | None -> "null")])])
    @ (if not (!require_specs || !report_contracts) then [] else [
        (* gadgets no call reached: they carry no contract (a contract there is UNCHECKED_SPEC) *)
        "unreached_gadgets","["^String.concat "," (List.map json_string (List.sort compare
          (List.filter (fun n->not (contract_measured n && List.mem_assoc n source.specs)) (List.map fst source.gadgets))))^"]";
        (* per checked gadget: instances measured, and the largest footprint, span and service
           peaks and the hull of the busy windows over them *)
        "contracts",contracts_json ()])
    @ (if !maintenance_decode=[] then [] else [
        (* per contract with decode_batch_rounds: r, k, the batch's bits, job(r), k x r x T and the margin *)
        "maintenance_decode","["^String.concat "," (List.rev_map (fun row->obj (List.map (fun (k,v)->k,
          if k="spec" then json_string v else v) row)) !maintenance_decode)^"]"])
    @ (if !maintenance_rounds=[] then [] else [
        "maintenance_rounds","["^String.concat "," (List.rev_map (fun row->obj (List.map (fun (k,v)->k,
            if v<>"" && v.[0]='\001' then "["^String.concat "," (List.map json_string (List.filter ((<>) "") (String.split_on_char ',' (String.sub v 1 (String.length v-1)))))^"]"
            else json_string v) row)) !maintenance_rounds)^"]";
        "maintenance_routing",json_string (if !maintenance_routing_undeclared then "undeclared" else "checked")])) in
  (match !limit_hit with Some (_,l,m) -> raise (Time_limit (l,m)) | None -> ());
  spill_final ();
  (* a verdict reached after recovering from a local limit lists it *)
  let result=if !local_limits<>[] && String.length result>1 then
    String.sub result 0 (String.length result-1)^",\"work_limits_recovered\":"^local_limits_json ()^"}" else result in
  if not !json && !local_limits<>[] then
    print_endline ("work limits recovered: "^String.concat ", " (List.map (fun (c,l,_) -> Printf.sprintf "%s at line %d" c l) !local_limits));
  if !json then print_endline result else (List.iter (fun (k,v)->Printf.printf "location %s=%s
" k v) !location_out;
    Printf.printf "%s: %d qubits; %s ns\n" (if loc_count_only then "LOCATION_COUNT_ONLY (capacity and budget checks skipped)" else if !validate_resources then "RESOURCE_VALIDATED" else "RESOURCE_BOUND (conditional)") peak (Z.to_string s.finish);
    Printf.printf "%s dynamic instructions summarized in %d nodes; %d gadget summaries\n" (Z.to_string s.ops) !seen_nodes !cache_adds;
    if s.envelope<>[] then Printf.printf "bounded-table envelope: %d reads charged at their upper end, %s times\n" (List.length s.envelope)
      (Z.to_string (List.fold_left (fun a (_,n) -> Z.add a n) Z.zero s.envelope));
    print_endline (if !validate_resources then "Resource admission checked; quantum semantics, classical causality and lower bounds are outside this mode."
      else "Conditional quantitative accounting; allocation identities are not admitted.");
    if !cm_on then Printf.printf "classical_memory peak_bits=%s syndrome_register_peak_bits=%s %s\n" (Z.to_string !cm_total) (Z.to_string !cm_backlog)
      (String.concat " " (List.map (fun (k,v)->k^"="^v) !cm_breakdown)))
 (* a global limit passed: INCONCLUSIVE whatever a caller made of it, with the limit's code; the
    run's own refusal is kept. Only the VM's refusals and limits become INCONCLUSIVE: another
    exception after a limit (a crash, a file that fails) is still a VM failure. *)
 with
 | e when (match e with Time_limit _ -> true | Error _ | Split_loop _ | Residue_split _ -> !limit_hit<>None | _ -> false) ->
   spill_final ();
   let c,l,m=match !limit_hit, e with
     | Some x, _ -> x | None, Time_limit (l,m) -> "TIME_LIMIT",l,m | None, _ -> "TIME_LIMIT",0,"" in
   (match e with
    | Error (c',m',l') when c'<>c || l'<>l || m'<>m -> after_limit:=Some (c',m',l')
    | Split_loop (v,pivot) -> after_limit:=Some ("NONUNIFORM_LOOP",Printf.sprintf "loop partition could not be localized (%s at %d)" v pivot,0)
    | Residue_split _ -> after_limit:=Some ("NONUNIFORM_LOOP","loop residue partition could not be localized",0)
    | _ -> ());
   raise (Error (c,m,l))
 | Sys_error m when !limit_hit<>None -> spill_final (); vm_failure "VM_IO" ("after a work limit: "^io_reason m)
 | e -> spill_final (); raise e)
 (* A refusal that is a local limit's own exception, reaching the top as raised, is INCONCLUSIVE
    with the limit's code (the refusal's own in refusal_code); any other refusal is ERROR and lists
    the local limits raised before it. *)
 with
 | (Error(code,message,line) as e) when !reactive_pass<>None ->
   spill_final ();
   let local=if !limit_hit=None then local_limit_of e else None in
   let inconclusive= !limit_hit<>None || local<>None in
   print_endline (obj (["status",json_string (if inconclusive then "INCONCLUSIVE" else "REFUSED");
     "code",json_string (match local with Some (c,_) -> c | None -> code);"message",json_string message;"line",json_int line]
     @ (match local with Some (c,_) when c<>code -> ["refusal_code",json_string code] | _ -> [])
     @ local_limits_raised ()
     @ (match !after_limit with
        | Some (c,m,l) when inconclusive -> ["refusal_after_limit",obj ["code",json_string c;"message",json_string m;"line",json_int l]]
        | _ -> [])));
   exit (if inconclusive then 3 else 0)
 | (Error(code,message,line) as e)->
   spill_final ();
   let local=if !limit_hit=None then local_limit_of e else None in
   let inconclusive= !limit_hit<>None || local<>None in
   print_endline(obj(["status",json_string (if inconclusive then "INCONCLUSIVE" else "ERROR");"mode",json_string "resource-only-upper-bound";"source",json_string !file;
     "code",json_string (match local with Some (c,_) -> c | None -> code);"message",json_string message;"line",json_int line;"cpu_seconds",Printf.sprintf "%.6f"(Sys.time()-.started);
     "protocol_findings",pf_json None]
     @ (match local with Some (c,_) when c<>code -> ["refusal_code",json_string code] | _ -> [])
     @ local_limits_raised ()
     @ (match !after_limit with None -> [] | Some (c,m,l) ->
         ["refusal_after_limit",obj ["code",json_string c;"message",json_string m;"line",json_int l]])
     @ !verdict_extras @ mode_extras ()
    @ (if !provenance_fields=[] then [] else ["provenance",obj (!provenance_fields
        (* the maintenance mode the listing declares (null: none declared; null in a refusal raised before the listing was read) *)
        @ ["maintenance",(match !maintenance_declared with Some m -> json_string m | None -> "null")])])
     (* what was measured before the refusal (the instances whose contract check completed) *)
     @ (if not (!require_specs || !report_contracts) then [] else ["contracts",contracts_json ()])
     @ (if not !collect_violations then [] else ["contract_violations","["^String.concat "," (List.map (fun ((gadget,field),(code,measured,limit,message))->
         obj["gadget",json_string gadget;"field",json_string field;"code",json_string code;"measured",Z.to_string measured;
             "limit",Z.to_string limit;"message",json_string message]) (List.sort compare !violations))^"]"])));
   exit (if inconclusive then 3 else 2)
 | Sys_error message->print_endline(obj["status",json_string "ERROR";"code",json_string "IO";"message",json_string message;"protocol_findings",pf_json None]);exit 2
 | Split_loop (v,pivot)->
   if Sys.getenv_opt "V44_TRACE"=Some "5" then prerr_endline (Printexc.get_backtrace ());
   print_endline(obj(["status",json_string "ERROR";"code",json_string "NONUNIFORM_LOOP";"message",json_string (Printf.sprintf "loop partition could not be localized (%s at %d)" v pivot);"protocol_findings",pf_json None] @ local_limits_raised ()));exit 2
 | Residue_split _->print_endline(obj(["status",json_string "ERROR";"code",json_string "NONUNIFORM_LOOP";"message",json_string "loop residue partition could not be localized";"protocol_findings",pf_json None] @ local_limits_raised ()));exit 2
 | e -> vm_failure "UNCAUGHT_EXCEPTION" (Printexc.to_string e)
 ) with e -> vm_failure "UNCAUGHT_EXCEPTION" ("while the run's end is printed: "^Printexc.to_string e))
