(* Runs of consecutive slots that advance by one step, which a round or a split writes as one loop. *)

(* [items] cut into runs, each as long as it gets: consecutive items a common [step] apart, with that step (None: a run of
   one) *)
let rec of_list ~(step : 'a -> 'a -> 'd option) (items : 'a list) : ('a list * 'd option) list =
  match items with
  | [] -> []
  | first :: rest ->
      let rec extend run previous common = function
        | item :: rest as items -> (
            match step previous item with
            | Some d when common = None || common = Some d -> extend (item :: run) item (Some d) rest
            | _ -> (List.rev run, common, items))
        | [] -> (List.rev run, common, [])
      in
      let run, common, rest = extend [ first ] first None rest in
      (run, common) :: of_list ~step rest
