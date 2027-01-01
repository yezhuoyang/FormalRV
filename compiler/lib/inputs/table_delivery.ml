(* The classical delivery of lookup tables: storage and bandwidth against demand.

   A listing reads table entries as if the control system held them.  A paper's tables are computed
   classically and delivered (GidneyEkera2021 F35), which neither the VM nor the schedule charges.

   A family of tables: `tables` distinct tables of `entries` entries of `word_bits` bits; each table
   is read `reads` times over a run, an entry every `entry_ns`, by at most `concurrent` lookups at
   once.  `stored` tables are generated once and kept (their bits are classical memory); otherwise
   each read has them generated and delivered, and only the entry in use is held.

   Judged, in exact integers: the bits held against `memory_bits`, the delivery rate against
   `bandwidth_bits_per_us`, and the bits a run moves against the total the rate allows in `run_ns`.
   Both capacities are the input's declaration, normally the machine's spare classical capacity.

   Generation (F35's other half), when `generator_bits_per_us` is declared: the classical generator's
   throughput.  A family generated per use is generated as it is read, so its rate of reads must be
   within the generator's (the generator is shared: the sum over such families).  A stored family is
   generated once before the run, which takes its bits over the generator's rate (`precompute_ns`,
   reported and added to nothing; it is a time before the quantum run starts).  The generator's
   throughput is a machine value and an assumption. *)

type family = {
  name : string;
  tables : int;
  entries : int;
  word_bits : int;
  reads : int;
  entry_ns : int;
  concurrent : int;
  stored : bool;
}

type t = {
  families : family list;
  memory_bits : int option;
  bandwidth_bits_per_us : int;
  run_ns : int;
  generator_bits_per_us : int option;
}

type result = {
  held_bits : int;
  delivered_bits : int;
  peak_bits_per_us : int; (* rounded up *)
  generated_bits_per_us : int; (* the generator's load from the families generated per use, rounded up *)
  precompute_ns : int; (* generating the stored families before the run; 0 without a generator *)
  refusals : string list;
}

let mul = Gexpr.checked_mul
let add = Gexpr.checked_add

let check_input (m : t) =
  if m.bandwidth_bits_per_us <= 0 || m.run_ns <= 0 then
    invalid_arg "table_delivery: bandwidth and run must be positive";
  (match m.generator_bits_per_us with
  | Some g when g <= 0 -> invalid_arg "table_delivery: the generator's rate must be positive"
  | _ -> ());
  List.iter
    (fun f ->
      if
        f.tables < 0 || f.entries <= 0 || f.word_bits <= 0 || f.reads < 0 || f.entry_ns <= 0
        || f.concurrent <= 0
      then invalid_arg ("table_delivery: family " ^ f.name ^ " has a value out of range"))
    m.families

let table_bits f = mul f.entries f.word_bits
let held_bits f = if f.stored then mul f.tables (table_bits f) else mul f.concurrent f.word_bits

(* every read moves its table's bits once, whether from memory or from the generator *)
let delivered_bits f = mul (mul f.tables f.reads) (table_bits f)

(* the rate of one lookup, an entry per entry_ns, rounded up, times the lookups at once *)
let rate_of f = mul f.concurrent ((mul f.word_bits 1000 + f.entry_ns - 1) / f.entry_ns)

let eval (m : t) : result =
  check_input m;
  let held_bits_total = List.fold_left (fun a f -> add a (held_bits f)) 0 m.families in
  let delivered = List.fold_left (fun a f -> add a (delivered_bits f)) 0 m.families in
  let peak = List.fold_left (fun a f -> add a (rate_of f)) 0 m.families in
  let generated = List.fold_left (fun a f -> if f.stored then a else add a (rate_of f)) 0 m.families in
  let stored_bits =
    List.fold_left (fun a f -> if f.stored then add a (mul f.tables (table_bits f)) else a) 0 m.families
  in
  let precompute =
    match m.generator_bits_per_us with Some g -> (mul stored_bits 1000 + g - 1) / g | None -> 0
  in
  let refusals =
    (match m.memory_bits with
    | Some c when held_bits_total > c ->
        [ Printf.sprintf "the tables hold %d bits, above the %d declared" held_bits_total c ]
    | _ -> [])
    @ (if peak > m.bandwidth_bits_per_us then
         [ Printf.sprintf "delivery needs %d bits/us, above the %d declared" peak m.bandwidth_bits_per_us ]
       else [])
    (* delivered * 1000 > bandwidth * run_ns, in floats: both products can pass the integer range *)
    @ (if float_of_int delivered *. 1000. > float_of_int m.bandwidth_bits_per_us *. float_of_int m.run_ns then
         [ Printf.sprintf "a run moves %d bits, more than the rate carries in %d ns" delivered m.run_ns ]
       else [])
    @
    match m.generator_bits_per_us with
    | Some g when generated > g ->
        [ Printf.sprintf "generation per use needs %d bits/us, above the generator's %d" generated g ]
    | _ -> []
  in
  {
    held_bits = held_bits_total;
    delivered_bits = delivered;
    peak_bits_per_us = peak;
    generated_bits_per_us = generated;
    precompute_ns = precompute;
    refusals;
  }
