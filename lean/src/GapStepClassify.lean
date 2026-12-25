import NativeGapAudit
namespace HyperbolicBugma.GapStepClassify
open HyperbolicBugma.Game HyperbolicBugma.RoomTransport HyperbolicBugma.NativeGapAudit

theorem pose_has_target {G:Geometry} {p h d q nh:Nat} (H:poseStep G p h d=some (q,nh)):
    ∃ td,step G p ((h+d)%4)=some (q,td):=by
  unfold poseStep at H
  cases he:step G p ((h+d)%4) with
  | none=>simp [he] at H
  | some r=>
    obtain ⟨q',td⟩:=r
    simp only [he,Option.bind_some] at H
    cases ha:step G p h with
    | none=>simp [ha] at H
    | some a=>
      obtain ⟨a,ah⟩:=a
      cases hb:step G q' ((td+4-d)%4) with
      | none=>simp [ha,hb] at H
      | some b=>
        simp only [ha,hb,Bind.bind,Option.bind] at H
        split at H
        · contradiction
        · have hEq:=Option.some.inj H
          have hq:q'=q:=congrArg Prod.fst hEq
          exact ⟨td,by rw [hq]⟩

theorem entry_gap_target {G:Geometry} {p h0 next nh0 h d q nh:Nat}
    (Hh:h0<4) (Hd:d<4) (Hf:step G p ((h0+2)%4)=some (next,(nh0+2)%4))
    (Hl:step G p ((h0+1)%4)=none) (Hr:step G p ((h0+3)%4)=none)
    {rev:Bool} (Hrev:h=(h0+(if rev then 2 else 0))%4)
    (Hskip:d≠(if !rev then 0 else 2)) (Hp:poseStep G p h d=some (q,nh)):q=next:=by
  obtain ⟨td,Ht⟩:=pose_has_target Hp
  have hh:(h+d)%4=(h0+1)%4∨(h+d)%4=(h0+2)%4∨(h+d)%4=(h0+3)%4:=by
    cases rev <;> simp at Hrev Hskip ⊢ <;> omega
  rcases hh with hh|hh|hh
  · rw [hh,Hl] at Ht; contradiction
  · rw [hh,Hf] at Ht
    exact (congrArg Prod.fst (Option.some.inj Ht)).symm
  · rw [hh,Hr] at Ht; contradiction

theorem inside_gap_target {G:Geometry} {p h0 prev ph0 next nh0 h d q nh:Nat}
    (Hh:h0<4) (Hf:step G p ((h0+2)%4)=some (next,(nh0+2)%4))
    (Hb:step G p h0=some (prev,ph0))
    (Hl:step G p ((h0+1)%4)=none) (Hr:step G p ((h0+3)%4)=none)
    (Hp:poseStep G p h d=some (q,nh)):q=prev∨q=next:=by
  obtain ⟨td,Ht⟩:=pose_has_target Hp
  have hh:(h+d)%4=h0∨(h+d)%4=(h0+1)%4∨(h+d)%4=(h0+2)%4∨(h+d)%4=(h0+3)%4:=by omega
  rcases hh with hh|hh|hh|hh
  · rw [hh,Hb] at Ht
    exact Or.inl (congrArg Prod.fst (Option.some.inj Ht)).symm
  · rw [hh,Hl] at Ht; contradiction
  · rw [hh,Hf] at Ht
    exact Or.inr (congrArg Prod.fst (Option.some.inj Ht)).symm
  · rw [hh,Hr] at Ht; contradiction

end HyperbolicBugma.GapStepClassify
