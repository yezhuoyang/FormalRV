(* The code distance a run's error budget needs (Beverland2022 F30), and the machine at that distance.

   A paper sizes its code distance from an error budget: a run of A logical steps on B tiles fails
   with probability at most A·B·P(d), P(d) = a·(p/p_th)^((d+1)/2), and d is the smallest odd distance
   whose failure stays within the logical share of the budget.  The paper applies the rule to its own
   estimate of the run.  Here it is applied to the compiled run: A is the VM's runtime bound in
   logical steps of d rounds, B its qubit bound in tiles.  A longer run needs a larger d, a larger d
   lengthens the run, so `pick` is one step of a fixed point: compile at d, pick d', recompile at d'
   on the machine `scale_machine` gives, until d' = d.

   Exact rationals throughout (zarith).  `scale_machine` applies the distance rule of
   `FormalRV/QParamSpecSys/Machine/DistanceScaling.lean`: decode latency ⌈t₀·d³/d₀³⌉, decoder input
   d² − 1 bits/µs, a distilled factory's latency (and output period) t₀·d/d₀ rounded up, its output
   patch d² data qubits when it was d₀²; the board, the counts and the bandwidths stay as they are.
   A factory that cultivates its state keeps its latency: name it in `~cultivated`. *)

type model = {
  a : Q.t;
  p : Q.t;
  p_th : Q.t; (* P(d) = a·(p/p_th)^((d+1)/2) per tile and logical step *)
  budget : Q.t; (* the logical share of the run's error budget *)
  round_ns : int; (* one syndrome round of the compiled code; a step is d rounds *)
  tile_per_d2 : int;
}
(* qubits of a tile per d² (2 for a rotated surface-code tile) *)

let rec qpow (x : Q.t) (n : int) : Q.t = if n <= 0 then Q.one else Q.mul x (qpow x (n - 1))
let rate (m : model) (d : int) : Q.t = Q.mul m.a (qpow (Q.div m.p m.p_th) ((d + 1) / 2))
let ceil_div (x : int) (y : int) : int = (x + y - 1) / y

(* A run of `runtime_ns` on `qubits`, read at distance d. *)
let steps (m : model) ~(runtime_ns : int) (d : int) : int = max 1 (ceil_div runtime_ns (d * m.round_ns))
let tiles (m : model) ~(qubits : int) (d : int) : int = max 1 (ceil_div qubits (m.tile_per_d2 * d * d))

(* The run's logical steps and tiles are counted at the distance it was compiled at, `at`; they are
   the program's, so the rule reprices only P(d), as the paper does. *)
let fails (m : model) ~(runtime_ns : int) ~(qubits : int) ~(at : int) (d : int) : Q.t =
  Q.mul (Q.of_int (steps m ~runtime_ns at * tiles m ~qubits at)) (rate m d)

type pick = {
  at : int;
  fails_at : Q.t; (* the run as compiled, at its own distance *)
  needed : int;
  fails_needed : Q.t; (* the smallest odd distance within the budget, same run *)
  fixed : bool;
}
(* needed = at *)

(* The smallest odd d ≥ 3 whose failure on the run stays within the budget.  The run's steps and
   tiles are those compiled at `at`; a run compiled at another distance has other counts, which is
   why the answer is one step of the fixed point, not its end.  None if no d up to `max_d` does. *)
let pick ?(max_d = 201) (m : model) ~(runtime_ns : int) ~(qubits : int) ~(at : int) : pick option =
  if m.round_ns <= 0 || m.tile_per_d2 <= 0 then
    invalid_arg "distance_budget: round_ns and tile_per_d2 are positive";
  if Q.leq m.budget Q.zero then invalid_arg "distance_budget: the budget is positive";
  if Q.geq (Q.div m.p m.p_th) Q.one then invalid_arg "distance_budget: p is below threshold";
  let ok d = Q.leq (fails m ~runtime_ns ~qubits ~at d) m.budget in
  let rec go d = if d > max_d then None else if ok d then Some d else go (d + 2) in
  Option.map
    (fun needed ->
      {
        at;
        fails_at = fails m ~runtime_ns ~qubits ~at at;
        needed;
        fails_needed = fails m ~runtime_ns ~qubits ~at needed;
        fixed = needed = at;
      })
    (go 3)

(* The machine at another distance *)

(* `key: N ns` (or `total`, `bits/us`) occurrences of a field, rewritten by `f`. *)
let rewrite_field (key : string) (f : int -> int) (text : string) : string =
  let pat = key ^ ":" in
  let n = String.length text and k = String.length pat in
  let b = Buffer.create n in
  let is_ident c = (c >= 'a' && c <= 'z') || c = '_' || (c >= '0' && c <= '9') in
  let rec go i =
    if i >= n then ()
    else if i + k <= n && String.sub text i k = pat && (i = 0 || not (is_ident text.[i - 1])) then begin
      Buffer.add_string b pat;
      let j = ref (i + k) in
      while !j < n && text.[!j] = ' ' do
        Buffer.add_char b ' ';
        incr j
      done;
      let s = !j in
      while !j < n && text.[!j] >= '0' && text.[!j] <= '9' do
        incr j
      done;
      if !j = s then go s
      else begin
        Buffer.add_string b (string_of_int (f (int_of_string (String.sub text s (!j - s)))));
        go !j
      end
    end
    else (
      Buffer.add_char b text.[i];
      go (i + 1))
  in
  go 0;
  Buffer.contents b

let cube_scaled (t0 : int) (d0 : int) (d : int) : int =
  let c x = x * x * x in
  ((t0 * c d) + c d0 - 1) / c d0

let linear_scaled (t0 : int) (d0 : int) (d : int) : int = ceil_div (t0 * d) d0

(* The machine block keeps its board, counts and bandwidths; its decode and magic-state latencies
   follow the rule.  Each `spec factory…` block is scaled unless its name is in `cultivated`. *)
let scale_machine ?(cultivated = []) ~(d0 : int) ~(d : int) (text : string) : string =
  if d0 <= 0 || d <= 0 then invalid_arg "distance_budget: distances are positive";
  let lines = String.split_on_char '\n' text in
  (* a `spec NAME:` line opens a contract; its `resource` line follows *)
  let rec go current acc = function
    | [] -> List.rev acc
    | line :: rest -> (
        let t = String.trim line in
        if String.length t > 5 && String.sub t 0 5 = "spec " then
          go (Some (String.trim (String.sub t 5 (String.length t - 5)))) (line :: acc) rest
        else if String.length t > 8 && String.sub t 0 8 = "machine " then
          let line =
            line
            |> rewrite_field "decoder_latency_ns" (fun t0 -> cube_scaled t0 d0 d)
            |> rewrite_field "magic_state_latency_ns" (fun t0 -> linear_scaled t0 d0 d)
            |> rewrite_field "decoder_bandwidth" (fun _ -> (d * d) - 1)
          in
          go None (line :: acc) rest
        else
          match current with
          | Some name
            when String.length name >= 7
                 && String.sub name 0 7 = "factory"
                 && not
                      (List.mem
                         (String.trim (String.map (fun c -> if c = ':' then ' ' else c) name))
                         cultivated) ->
              let line =
                line
                |> rewrite_field "latency" (fun t0 -> linear_scaled t0 d0 d)
                |> rewrite_field "output_period" (fun t0 -> linear_scaled t0 d0 d)
                |> rewrite_field "output_qubits" (fun q -> if q = d0 * d0 then d * d else q)
              in
              go current (line :: acc) rest
          | _ -> go current (line :: acc) rest)
  in
  String.concat "\n" (go None [] lines)

(* The VM verdict's two figures *)

(* The integer after `"key":` in a JSON text, the VM's own output; no other JSON is read. *)
let json_int (key : string) (text : string) : int option =
  let pat = "\"" ^ key ^ "\"" in
  let n = String.length text and k = String.length pat in
  let rec find i =
    if i + k > n then None else if String.sub text i k = pat then Some (i + k) else find (i + 1)
  in
  match find 0 with
  | None -> None
  | Some i ->
      let j = ref i in
      while !j < n && (text.[!j] = ' ' || text.[!j] = ':') do
        incr j
      done;
      let s = !j in
      while !j < n && text.[!j] >= '0' && text.[!j] <= '9' do
        incr j
      done;
      if !j = s then None else Some (int_of_string (String.sub text s (!j - s)))

(* The verdict's status is `RESOURCE_VALIDATED`. *)
let validated (text : string) : bool =
  let pat = "\"RESOURCE_VALIDATED\"" in
  let n = String.length text and k = String.length pat in
  let rec find i = i + k <= n && (String.sub text i k = pat || find (i + 1)) in
  find 0

(* A model file: `key=value` words, values integers or fractions `n/m`. *)
let model_of_text (text : string) : model =
  let words =
    String.split_on_char '\n' text
    |> List.concat_map (String.split_on_char ' ')
    |> List.map String.trim
    |> List.filter (fun w -> w <> "")
  in
  let kvs =
    List.map
      (fun w ->
        match String.index_opt w '=' with
        | Some i -> (String.sub w 0 i, String.sub w (i + 1) (String.length w - i - 1))
        | None -> invalid_arg ("distance_budget: expected key=value, got " ^ w))
      words
  in
  let get k =
    match List.assoc_opt k kvs with
    | Some v -> v
    | None -> invalid_arg ("distance_budget: the model needs " ^ k)
  in
  let q k = Q.of_string (get k) and i k = int_of_string (get k) in
  {
    a = q "a";
    p = q "p";
    p_th = q "p_th";
    budget = q "budget";
    round_ns = i "round_ns";
    tile_per_d2 = i "tile_per_d2";
  }
