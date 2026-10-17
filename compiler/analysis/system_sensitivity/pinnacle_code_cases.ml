open Formalrv_compile

let require name condition = if not condition then failwith name
let () =
  let blocks = Pinnacle_code.all () in
  let catalog = Pinnacle_code.checked_catalog blocks in
  require "declarations only, with no program comments" (not (String.contains catalog '#'));
  require "all five paper dimensions"
    (List.map (fun (c : Code.block) -> c.n,c.k,c.d) blocks =
      [30,8,4;62,10,6;126,12,10;254,14,16;510,16,24]);
  List.iter2 (fun (seed : Pinnacle.code) (block : Code.block) ->
    require "all redundant paper check rows retained" (List.length block.stabs=seed.n);
    require "every paper stabilizer has weight six"
      (List.for_all (fun op -> List.length (Code.support op)=6) block.stabs);
    (* These supports are transcribed separately from Eqs. (gb-sx, gb-sz),
       fixing the L/R sector and inverse-shift convention. *)
    let x0=List.hd block.stabs and z0=List.nth block.stabs seed.lift in
    let expected_x=List.sort compare (seed.a @ List.map ((+) seed.lift) seed.b) in
    let expected_z=List.sort compare
      (List.map (fun b -> (seed.lift-b) mod seed.lift) seed.b @
       List.map (fun a -> seed.lift+(seed.lift-a) mod seed.lift) seed.a) in
    require "paper X0" (Code.support x0=expected_x);
    require "paper Z0 inverse convention" (Code.support z0=expected_z);
    require "check rank fixes complete dimension"
      (Code.symplectic_rank block.n block.stabs=block.n-block.k);
    (* The existing admission checker must detect a deliberately broken
       complete basis, not just accept our generated one. *)
    let bad={block with log_z=List.tl block.log_z @ [List.hd block.log_z]} in
    require "permuted dual basis is rejected" (not (Code.check_wf bad).wf_ok);
    let bad_dimension={block with k=block.k+1} in
    require "incorrect dimension is rejected" (not (Code.check_wf bad_dimension).wf_ok))
    Pinnacle.codes blocks;
  Printf.printf "Pinnacle codes: five exact stabilizer families, complete logical pairings, parser roundtrip and negative controls passed\n"
