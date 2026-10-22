#!/bin/bash
# One Cain-Xu queue, one job at a time (a compile takes 11 GB and a full validation three VM pieces of up to
# 4.8 GB each, so the two never overlap): lines "PAPER SETTING MODE" (MODE fullpieces: compile if needed, then the
# full resource validation by the record's pieces). A yielded job (not enough memory) is retried after a minute;
# finished lines go to QUEUE.done with their result line, failures to QUEUE.failed. Safe to restart: done lines
# are skipped. Paused by the STOP file or QUEUE.stop at a job boundary.
Q=$1
B=/d/formalrv_work/sens-20261014
touch $Q.done $Q.failed
while read -r paper set mode; do
  [ -z "$paper" ] && continue
  case $paper in \#*) continue ;; esac
  grep -q "^$paper $set $mode " $Q.done && continue
  grep -q "^$paper $set $mode " $Q.failed && continue
  while true; do
    [ -f $B/STOP ] && { echo "$(date +%T) STOP file: queue paused before $paper $set" >> $Q.log; exit 0; }
    [ -f $Q.stop ] && { echo "$(date +%T) $Q.stop: queue paused before $paper $set" >> $Q.log; exit 0; }
    echo "$(date +%T) start $paper $set $mode" >> $Q.log
    out=$(cd $B && /usr/bin/bash run_setting16.sh $paper $set $mode 2>&1 | tail -1)
    case "$out" in
      *yielded*) echo "$(date +%T) yield $paper $set ($out)" >> $Q.log; sleep 60 ;;
      *RESOURCE_*|*"NO VERDICT"*|*ERROR*) echo "$paper $set $mode $(date +%T) $out" >> $Q.done; echo "$(date +%T) done $out" >> $Q.log; break ;;
      *) echo "$paper $set $mode $(date +%T) $out" >> $Q.failed; echo "$(date +%T) failed $paper $set: $out" >> $Q.log; break ;;
    esac
  done
done < $Q
echo "$(date +%T) queue $Q finished" >> $Q.log
