import NativeGapAudit
namespace HyperbolicBugma.NativeGapBall
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.GuardGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.LocalGeometry HyperbolicBugma.NativeGapAudit
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def gapBallCheck (fs:Array Frame) (qs:List Vec) (gap:Nat→Nat→Nat×Nat) (safe:Nat→Bool):Bool:=
  let Q:=centersSet qs
  let I:=(fromFrames fs).index
  (List.range 4).all fun i=>
    (List.range 3).all fun k=>
      let p:=(gap i k).1
      decide (p<fs.size) && Q.contains fs[p]!.c0 &&
      ball3.all fun F=>
        let x:=shift fs[p]! F.c0
        Q.contains x &&
        match I.get? x with
        | none=>true
        | some q=>safe q

def lockGapSafe (q:Nat):Bool := decide (255≤q) && !(lockFrames[q]!.c0==sentinel.c0) && !(lockFrames[q]!.c0==sentinelHeart.c0)
def crossGapSafe (q:Nat):Bool := !(crossFrames[q]!.c0==sentinel.c0) && !(crossFrames[q]!.c0==sentinelHeart.c0)

theorem lock_gap_ball : gapBallCheck lockFrames lockQList19 lockGapPose lockGapSafe=true:=by native_decide
theorem cross_gap_ball : gapBallCheck crossFrames crossQList19 crossGapPose crossGapSafe=true:=by native_decide

theorem gap_ball_checked {fs qs gap safe} (H:gapBallCheck fs qs gap safe=true)
    {i k:Nat} (hi:i<4) (hk:k<3):
    let p:=(gap i k).1
    p<fs.size ∧ fs[p]!.c0∈qs ∧
    ∀ F∈ball3,shift fs[p]! F.c0∈qs ∧
      ∀ q,(fromFrames fs).index.get? (shift fs[p]! F.c0)=some q→safe q=true := by
  dsimp only
  have H1:=List.all_eq_true.mp H i (List.mem_range.mpr hi)
  have H2:=List.all_eq_true.mp H1 k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at H2
  refine ⟨H2.1.1,?_,?_⟩
  · simpa [centersSet_contains,List.contains_iff_mem] using H2.1.2
  · intro F hF
    have hh:=List.all_eq_true.mp H2.2 F hF
    simp only [Bool.and_eq_true] at hh
    refine ⟨by simpa [centersSet_contains,List.contains_iff_mem] using hh.1,?_⟩
    intro q hq
    have hx:=hh.2
    change (match (fromFrames fs).index.get? (shift fs[(gap i k).1]! F.c0) with | none=>true | some q=>safe q)=true at hx
    rw [hq] at hx
    exact hx

theorem gap_ball_global {fs ts qs gap safe} {A:ChartMove}
    (H:gapBallCheck fs qs gap safe=true)
    (E:ProtectedEmbed A fs ts (fun x=>x∈qs))
    {i k:Nat} (hi:i<4) (hk:k<3) {j:Nat}
    (Hj:InBall ts (ProtectedEmbed.slot A fs ts (gap i k).1) j) :
    ∃ q,j=ProtectedEmbed.slot A fs ts q∧q<fs.size∧fs[q]!.c0∈qs∧safe q=true:=by
  obtain ⟨hp,hQ,hBall⟩:=gap_ball_checked H hi hk
  obtain ⟨hj,F,hF,he⟩:=Hj
  have hframe:=E.frame hp hQ
  rw [hframe.2,A.shift_eq] at he
  obtain ⟨hq,Hsafe⟩:=hBall F hF
  have hindex: (fromFrames ts).index.get? (A.pt (shift fs[(gap i k).1]! F.c0))=some j:=by
    rw [←centerIndex_hash E.targetNodup]
    exact centerIndex_complete E.targetNodup hj he
  have hmatch:=E.query hq
  change (fromFrames ts).index.get? (A.pt (shift fs[(gap i k).1]! F.c0))=((fromFrames fs).index.get? (shift fs[(gap i k).1]! F.c0)).map (ProtectedEmbed.slot A fs ts) at hmatch
  rw [hindex] at hmatch
  cases hlocal:(fromFrames fs).index.get? (shift fs[(gap i k).1]! F.c0) with
  | none=>rw [hlocal] at hmatch;contradiction
  | some q=>
    have hEq:j=ProtectedEmbed.slot A fs ts q:=Option.some.inj (by rw [hlocal] at hmatch;exact hmatch)
    have hc:=indexed_center hlocal
    exact ⟨q,hEq,hc.1,hc.2.1.symm ▸ hq,Hsafe q hlocal⟩

#print axioms gap_ball_global
end HyperbolicBugma.NativeGapBall
