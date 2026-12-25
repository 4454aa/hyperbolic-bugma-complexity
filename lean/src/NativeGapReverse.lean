import NativeFourPointGap
import NativeGapBall
namespace HyperbolicBugma.NativeGapReverse
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.NativeGapAudit
open HyperbolicBugma.NativeGapBall HyperbolicBugma.NativeFourPointGap HyperbolicBugma.LongLock
open HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardedScan
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def reverseGap (gap:Nat→Nat→Nat×Nat) (i k:Nat):Nat×Nat:=
  ((gap i (3-k)).1,((gap i (3-k)).2+2)%4)
def reversePoses (gap:Nat→Nat→Nat×Nat):List (Nat×Nat):=
  (List.range 4).map fun i=>reverseGap gap i 0
def reverseRegion (gap:Nat→Nat→Nat×Nat) (q:Nat):Bool:=
  (List.range 4).any fun i=>(List.range 3).any fun k=>(reverseGap gap i k).1==q

theorem lock_gap_reverse_check :
    gapStraightCheck longGeometry (reverseRegion lockGapPose) (reversePoses lockGapPose) (reverseGap lockGapPose)=true:=by native_decide
theorem cross_gap_reverse_check :
    gapStraightCheck crossingGeometry (reverseRegion crossGapPose) (reversePoses crossGapPose) (reverseGap crossGapPose)=true:=by native_decide
theorem lock_reverse_guard :
    rowGuardCheck (reverseRegion lockGapPose) lockQList19 lockFrames=true:=by native_decide
theorem cross_reverse_guard :
    rowGuardCheck (reverseRegion crossGapPose) crossQList19 crossFrames=true:=by native_decide
theorem lock_reverse_ball :
    gapBallCheck lockFrames lockQList19 (reverseGap lockGapPose) lockGapSafe=true:=by native_decide
theorem cross_reverse_ball :
    gapBallCheck crossFrames crossQList19 (reverseGap crossGapPose) crossGapSafe=true:=by native_decide
theorem lock_reverse_distinct : gapDistinctCheck (reverseGap lockGapPose)=true:=by native_decide
theorem cross_reverse_distinct : gapDistinctCheck (reverseGap crossGapPose)=true:=by native_decide
theorem lock_reverse_head : gapHeadCheck (reverseGap lockGapPose)=true:=by native_decide
theorem cross_reverse_head : gapHeadCheck (reverseGap crossGapPose)=true:=by native_decide

def regionBoundCheck (R:Nat→Bool) (gap:Nat→Nat→Nat×Nat) (n:Nat):Bool :=
  (List.range 4).all fun i=>(List.range 3).all fun k=>decide ((reverseGap gap i k).1<n)
theorem lock_reverse_bound : regionBoundCheck (reverseRegion lockGapPose) lockGapPose lockFrames.size=true:=by native_decide
theorem cross_reverse_bound : regionBoundCheck (reverseRegion crossGapPose) crossGapPose crossFrames.size=true:=by native_decide

theorem reverse_bound {gap:Nat→Nat→Nat×Nat} {n q:Nat}
    (H:regionBoundCheck (reverseRegion gap) gap n=true) (hr:reverseRegion gap q=true):q<n:=by
  obtain ⟨i,hi,Hk⟩:=List.any_eq_true.mp hr
  obtain ⟨k,hk,Hq⟩:=List.any_eq_true.mp Hk
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp H i hi) k hk
  have he:=beq_iff_eq.mp Hq
  exact he ▸ of_decide_eq_true hh

theorem reverse_step_match {A:ChartMove} {ts fs:Array Frame} {g G:Geometry} {gap:Nat→Nat→Nat×Nat} {qs:List Vec}
    (E:ProtectedEmbed A fs ts (fun q=>q∈qs))
    (hg:g.rows=(fromFrames fs).rows) (hG:G.rows=(fromFrames ts).rows)
    (H:rowGuardCheck (reverseRegion gap) qs fs=true)
    (Hbound:regionBoundCheck (reverseRegion gap) gap fs.size=true):
    StepMatch (fun q=>reverseRegion gap q=true) (ProtectedEmbed.slot A fs ts) g G:=by
  intro p d hp hd
  have hi:=reverse_bound Hbound hp
  obtain ⟨hc,hn⟩:=row_guard_sound H hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact E.actual_step hg hG hi hd hc hn

end HyperbolicBugma.NativeGapReverse
