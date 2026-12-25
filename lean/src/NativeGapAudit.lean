import OuterGapTransport
import NativePrefixFrames
import FullAtlasFootprint
namespace HyperbolicBugma.NativeGapAudit
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.LocalGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def nativeGapPose (g:Geometry) (tails:List (List Frame)) (i k:Nat) : Nat×Nat :=
  (HyperbolicBugma.CrossingTransport.poseFor g tails[i]![k+16]!).getD (0,0)
def lockGapPose := nativeGapPose longGeometry HyperbolicBugma.LongLock.tails
def crossGapPose := nativeGapPose crossingGeometry HyperbolicBugma.CrossingTransport.tails

def gapStraightCheck (g:Geometry) (R:Nat→Bool) (poses:List (Nat×Nat)) (gap:Nat→Nat→Nat×Nat) : Bool :=
  (List.range 4).all fun i=>
    gap i 0==poses[i]! &&
    (List.range 3).all fun k=>
      let p:=gap i k
      let f:=gap i (k+1)
      let b:=gap i (k-1)
      R p.1 && decide (p.2<4) && step g p.1 ((p.2+2)%4)==some (f.1,(f.2+2)%4) &&
      ((k==0)||step g p.1 p.2==some b) &&
      (step g p.1 ((p.2+1)%4)).isNone &&
      (step g p.1 ((p.2+3)%4)).isNone

theorem lock_gap_straight : gapStraightCheck longGeometry lockR19 cutPoses lockGapPose=true:=by native_decide
theorem cross_gap_straight : gapStraightCheck crossingGeometry crossR19 normalCutPoses crossGapPose=true:=by native_decide

theorem gap_straight {g:Geometry} {R:Nat→Bool} {poses:List (Nat×Nat)} {gap:Nat→Nat→Nat×Nat}
    (H:gapStraightCheck g R poses gap=true) {i k:Nat} (hi:i<4) (hk:k<3):
    gap i 0=poses[i]! ∧ R (gap i k).1=true ∧ (gap i k).2<4 ∧
    step g (gap i k).1 (((gap i k).2+2)%4)=some ((gap i (k+1)).1,((gap i (k+1)).2+2)%4) ∧
    (k≠0→step g (gap i k).1 (gap i k).2=some (gap i (k-1))) ∧
    step g (gap i k).1 (((gap i k).2+1)%4)=none ∧
    step g (gap i k).1 (((gap i k).2+3)%4)=none:=by
  have H1:=List.all_eq_true.mp H i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,beq_iff_eq] at H1
  have H2:=List.all_eq_true.mp H1.2 k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true,Option.isNone_iff_eq_none] at H2
  rcases H2 with ⟨⟨⟨⟨⟨hR,hh⟩,hs⟩,hb⟩,hL⟩,hRgt⟩
  exact ⟨H1.1,hR,hh,hs,fun hn=>hb.resolve_left hn,hL,hRgt⟩


theorem gap_global_steps {g G:Geometry} {R:Nat→Bool} {poses:List (Nat×Nat)}
    {gap:Nat→Nat→Nat×Nat} {f:Nat→Nat}
    (H:gapStraightCheck g R poses gap=true)
    (Hmatch:HyperbolicBugma.GuardedScan.StepMatch (fun q=>R q=true) f g G)
    {i k:Nat} (hi:i<4) (hk:k<3):
    step G (f (gap i k).1) (((gap i k).2+2)%4)=some (f (gap i (k+1)).1,((gap i (k+1)).2+2)%4) ∧
    (k≠0→step G (f (gap i k).1) (gap i k).2=some (f (gap i (k-1)).1,(gap i (k-1)).2)) ∧
    step G (f (gap i k).1) (((gap i k).2+1)%4)=none ∧
    step G (f (gap i k).1) (((gap i k).2+3)%4)=none:=by
  obtain ⟨_,hR,hh,hout,hin,hleft,hright⟩:=gap_straight H hi hk
  refine ⟨?_,?_,?_,?_⟩
  · rw [Hmatch _ _ hR (by omega),hout]; rfl
  · intro hn
    rw [Hmatch _ _ hR hh,hin hn]; rfl
  · rw [Hmatch _ _ hR (by omega),hleft]; rfl
  · rw [Hmatch _ _ hR (by omega),hright]; rfl

#print axioms gap_global_steps
end HyperbolicBugma.NativeGapAudit
