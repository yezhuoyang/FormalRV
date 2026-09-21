(* Partition complete syndrome rounds into decoder jobs at the authored bandwidth.
   The operation latency is unchanged; each batch owns disjoint consecutive records. *)
let rounds_per_job ~bits_per_us ~latency_ns ~checks =
  if bits_per_us <= 0 || latency_ns <= 0 || checks <= 0 then
    Error "positive bandwidth, decoder latency and stabilizer count are required"
  else if bits_per_us > max_int / latency_ns then
    Error "decoder bandwidth-time product exceeds the compiler integer bound"
  else
    let rounds = (bits_per_us * latency_ns / 1000) / checks in
    if rounds = 0 then Error "one syndrome round exceeds decoder classical bandwidth"
    else Ok rounds

let count rounds limit =
  if rounds = 0 then 0 else 1 + (rounds - 1) / limit

let size rounds limit index = min limit (max 0 (rounds - index * limit))

(* An authored decode can be one coupled problem; never partition its input silently. *)
let atomic ~bits_per_us ~latency_ns ~records =
  if records < 0 then Error "negative decoder input size"
  else if records = 0 then Ok ()
  else match rounds_per_job ~bits_per_us ~latency_ns ~checks:1 with
    | Error message -> Error message
    | Ok capacity when records <= capacity -> Ok ()
    | Ok capacity -> Error (Printf.sprintf
        "atomic decode reads %d bits, but %d bits/us over %d ns admits at most %d bits; a later start cannot repair this demand"
        records bits_per_us latency_ns capacity)
