(* Listing-level checkers (docs/design/QEC_TO_SYS_PASSES.md §7, findings F16-F18).

   Every other checker of the staged compiler reads an intermediate program.  These read
   the final listing only, as the printer writes it (`Sys_census.gadget_body_for_export`),
   together with the declared code and the machine, so a fault introduced by any pass after
   the one a stage checker follows is still seen.

   L1  templates.  The gate content of every compiler helper, in time order:
       - a round helper measures every declared check, each into its own syndrome bit; a
         phase's helper (`surfaceRound__<phase>`, or in a multi-code file
         `surfaceRound__<Code>[__<phase>]`) measures exactly that phase's checks of its own
         code (`Code.phase_checks`), check j of the phase into `syndrome[cbase + j]`;
       - alternative j of a representative helper is the controlled row (or the frame
         update) of the declared representative j.
       Along the way: every ancilla is used only between its request and its release and
       not after its measurement, no two operations hold one qubit at once, and every
       two-qubit gate starts after a completed route over both operands that no later
       route, request or release has invalidated (with `local-rounds`, a round helper's gate
       whose operands both lie in its own patch extraction needs none). *)

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  Fan_helper_check.reset ();
  Listing_walk.reset ();
  Record_discipline.reset ();
  Round_blocks.reset ();
  Work_census.reset ();
  Work_demand.reset ()
