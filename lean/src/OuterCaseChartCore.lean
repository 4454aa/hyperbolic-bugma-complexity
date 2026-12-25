import OuterCaseComputeCore
import OuterChartCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomTransport
set_option maxHeartbeats 1000000

/-- The complete selected-action case transports through any exact chart
that preserves the four relevant geometric predicates on the footprint. -/
theorem worldCase_chart_core {n m : Nat} {park park' : List Vec} (A : ChartMove)
    {F : Frame} {d : Fin 4} (H : WorldActionCaseFor n park F d)
    (hq : ∀ x∈wordPoints F d.val,
      (x∈periodicMap n ↔ A.pt x∈periodicMap m) ∧
      (x∈park ↔ A.pt x∈park') ∧
      (x=goalCells[0]! ↔ A.pt x=goalCells[0]!) ∧
      (x=goalCells[1]! ↔ A.pt x=goalCells[1]!)) :
    WorldActionCaseFor m park' (A.frm F) d := by
  let Q:=nextFrame F d.val
  let B:=nextFrame Q 0
  let C:=nextFrame B 0
  have qF:=hq F.c0 (by simp [wordPoints])
  have qA:=hq (nextFrame F 0).c0 (by simp [wordPoints])
  have qQ:=hq Q.c0 (by simp [wordPoints,Q])
  have qB:=hq B.c0 (by simp [wordPoints,Q,B])
  have qC:=hq C.c0 (by simp [wordPoints,Q,B,C])
  have hF:(A.frm F).c0=A.pt F.c0:=A.center _
  have hA:(nextFrame (A.frm F) 0).c0=A.pt (nextFrame F 0).c0:=by rw [←chart_nextFrame,A.center]
  have hQ:(nextFrame (A.frm F) d.val).c0=A.pt Q.c0:=by rw [←chart_nextFrame,A.center] <;> rfl
  have hB:(nextFrame (nextFrame (A.frm F) d.val) 0).c0=A.pt B.c0:=by rw [←chart_nextFrame,←chart_nextFrame,A.center] <;> rfl
  have hC:(nextFrame (nextFrame (nextFrame (A.frm F) d.val) 0) 0).c0=A.pt C.c0:=by
    rw [←chart_nextFrame,←chart_nextFrame,←chart_nextFrame,A.center] <;> rfl
  have gf (x : Vec) (hx : x∈wordPoints F d.val) :
      goalFree x ↔ goalFree (A.pt x) :=
    and_congr (not_congr (hq x hx).2.2.1) (not_congr (hq x hx).2.2.2)
  have wf (x : Vec) (hx : x∈wordPoints F d.val) :
      worldFree park x ↔ worldFree park' (A.pt x) :=
    and_congr (not_congr (hq x hx).2.1) (gf x hx)
  cases H with
  | phantom h=>
    apply WorldActionCaseFor.phantom
    rw [hF,hA]
    rcases h with h|h|h
    · exact Or.inl (fun hm=>h (qA.1.mpr hm))
    · exact Or.inr (Or.inl (fun hm=>h ((gf _ (by simp [wordPoints])).mpr hm)))
    · exact Or.inr (Or.inr (fun hm=>h ((gf _ (by simp [wordPoints])).mpr hm)))
  | missing h=>
    apply WorldActionCaseFor.missing
    rw [hQ]
    exact fun hm=>h (qQ.1.mpr hm)
  | attack h=>
    apply WorldActionCaseFor.attack
    rw [hQ]
    exact qQ.2.2.1.mp h
  | forwardBlocked hd h=>
    have he:d=0:=Fin.ext hd
    subst d
    change (nextFrame (nextFrame (A.frm F) 0) 0).c0=A.pt B.c0 at hB
    apply WorldActionCaseFor.forwardBlocked rfl
    rw [hB]
    exact h.imp (fun hm=>fun hp=>hm (qB.1.mpr hp)) qB.2.2.1.mp
  | noTarget hd hq' hb=>
    apply WorldActionCaseFor.noTarget hd
    · rw [hQ]; exact (wf Q.c0 (by simp [wordPoints,Q])).mp hq'
    · rw [hB];exact fun hm=>hb (qB.1.mpr hm)
  | forward hd hm hb hc=>
    have he:d=0:=Fin.ext hd
    subst d
    change (nextFrame (nextFrame (A.frm F) 0) 0).c0=A.pt B.c0 at hB
    change (nextFrame (nextFrame (nextFrame (A.frm F) 0) 0) 0).c0=A.pt C.c0 at hC
    apply WorldActionCaseFor.forward rfl
    · rw [hB];exact qB.1.mp hm
    · rw [hB];exact (wf B.c0 (by simp [wordPoints,Q,B])).mp hb
    · rw [hC]
      exact hc.imp (wf C.c0 (by simp [wordPoints,Q,B,C])).mp qC.2.2.1.mp
  | full hp=>
    apply WorldActionCaseFor.full
    intro y hy
    rw [chart_wordPoints] at hy
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
    exact (wf x hx).mp (hp x hx)
end HyperbolicBugma.GlobalTransport
