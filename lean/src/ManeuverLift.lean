import ManeuverBall
import CarrierProjection
import SweepFrame
import GaugeScan
namespace HyperbolicBugma.ManeuverLift
open HyperbolicBugma.Game HyperbolicBugma.RoomTransport HyperbolicBugma.CarrierProjection
open HyperbolicBugma.SweepFrame HyperbolicBugma.PushFrame

theorem blocked_map (f off:Nat→Nat) (hf:∀ x y,f x=f y→x=y) (a q:Nat) (ev:Event) :
    blocked (f a) (f q) (mapEvent f off ev)=blocked a q ev := by
  cases he:ev.cell with
  | none=>simp [blocked,mapEvent,he]
  | some i=>
    have hEq : ∀ x y,f x=f y↔x=y:=fun x y=>⟨hf x y,congrArg f⟩
    apply Bool.eq_iff_iff.mpr
    simp [blocked,mapEvent,he,bne_iff_ne,beq_iff_eq,hEq]

theorem blocked_any_map (f off:Nat→Nat) (hf:∀ x y,f x=f y→x=y) (a q:Nat) (es:List Event) :
    (es.map (mapEvent f off)).any (blocked (f a) (f q))=es.any (blocked a q) := by
  simp only [List.any_map,Function.comp_def,blocked_map f off hf]

/-- Monotone pose lifting: only successful source edges and the consumed
lateral-event list are compared. Additional open cells beyond the local
room cannot invalidate a successful maneuver. -/
theorem poseStep_lift {g G:Geometry} {f off:Nat→Nat} (hf:∀ x y,f x=f y→x=y)
    {p h d q nh:Nat} (hd:d<4) (H:poseStep g p h d=some (q,nh))
    (Hstep:∀ p d q h,step g p d=some (q,h)→step G (f p) (heading off p d)=some (f q,heading off q h))
    (Hsweep: d%2=1→eventsAt G.rows (f p) (heading off p ((h+d)%4)) (heading off p h)=
      (eventsAt g.rows p ((h+d)%4) h).map (mapEvent f off)) :
    poseStep G (f p) (heading off p h) d=some (f q,heading off q nh) := by
  cases hq:step g p ((h+d)%4) with
  | none=>simp [poseStep,hq,bind,Option.bind] at H
  | some z=>
    obtain ⟨a,td⟩:=z
    cases ha:step g p h with
    | none=>simp [poseStep,hq,ha,bind,Option.bind] at H
    | some y=>
      obtain ⟨b,bh⟩:=y
      cases hb:step g a ((td+4-d)%4) with
      | none=>simp [poseStep,hq,ha,hb,bind,Option.bind] at H
      | some v=>
        obtain ⟨c,ch⟩:=v
        have hq':step G (f p) ((heading off p h+d)%4)=some (f a,heading off a td):=by
          have he:((heading off p h+d)%4)=heading off p ((h+d)%4):=by unfold heading;omega
          rw [he];exact Hstep _ _ _ _ hq
        have ha':step G (f p) (heading off p h)=some (f b,heading off b bh):=Hstep _ _ _ _ ha
        have hb':step G (f a) ((heading off a td+4-d)%4)=some (f c,heading off c ch):=by
          have he:((heading off a td+4-d)%4)=heading off a ((td+4-d)%4):=by unfold heading;omega
          rw [he];exact Hstep _ _ _ _ hb
        rw [poseStep_known ha' hq',hb']
        have heport:((heading off p h+d)%4)=heading off p ((h+d)%4):=by unfold heading;omega
        have henh:((heading off a td+4-d)%4)=heading off a ((td+4-d)%4):=by unfold heading;omega
        have hs:poseStep g p h d = (if decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked b a)
          then none else some (a,((td+4-d)%4))) := by rw [poseStep_known ha hq,hb]
        have H':(if decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked b a)
          then none else some (a,((td+4-d)%4)))=some (q,nh):=hs.symm.trans H
        rw [heport,henh]
        by_cases ho:d%2=1
        · rw [Hsweep ho,blocked_any_map f off hf]
          by_cases Hbad:(eventsAt g.rows p ((h+d)%4) h).any (blocked b a)=true
          · simp [ho,Hbad] at H'
          · simp [ho,Bool.eq_false_iff.mpr Hbad] at H' ⊢
            obtain ⟨he,hh⟩:=H'
            subst q;subst nh;exact ⟨rfl,rfl⟩
        · simp [ho] at H' ⊢
          obtain ⟨he,hh⟩:=H'
          subst q;subst nh;exact ⟨rfl,rfl⟩

def blockedCell (a q:Nat) : Option Nat→Bool
  | none=>true
  | some i=> i != a && i == q

theorem blocked_any_cells (a q:Nat) (es:List Event) :
    es.any (blocked a q)=(es.map Event.cell).any (blockedCell a q) := by
  rw [List.any_map]
  congr 1

theorem blocked_cells_map (f:Nat→Nat) (hf:∀ x y,f x=f y→x=y) (a q:Nat) (xs:List (Option Nat)) :
    (xs.map (Option.map f)).any (blockedCell (f a) (f q))=xs.any (blockedCell a q) := by
  rw [List.any_map]
  congr 1
  funext e
  cases e with
  | none=>rfl
  | some i=>
    have H:∀ x y,f x=f y↔x=y:=fun x y=>⟨hf x y,congrArg f⟩
    apply Bool.eq_iff_iff.mpr
    simp [blockedCell,bne_iff_ne,beq_iff_eq,H]

/-- Monotone pose lifting: only successful source edges and the consumed
lateral-event list are compared. Additional open cells beyond the local
room cannot invalidate a successful maneuver. -/
theorem poseStep_lift_cells {g G:Geometry} {f off:Nat→Nat} (hf:∀ x y,f x=f y→x=y)
    {p h d q nh:Nat} (hd:d<4) (H:poseStep g p h d=some (q,nh))
    (Hstep:∀ p d q h,step g p d=some (q,h)→step G (f p) (heading off p d)=some (f q,heading off q h))
    (Hsweep: d%2=1→(eventsAt G.rows (f p) (heading off p ((h+d)%4)) (heading off p h)).map Event.cell=
      ((eventsAt g.rows p ((h+d)%4) h).map Event.cell).map (Option.map f)) :
    poseStep G (f p) (heading off p h) d=some (f q,heading off q nh) := by
  cases hq:step g p ((h+d)%4) with
  | none=>simp [poseStep,hq,bind,Option.bind] at H
  | some z=>
    obtain ⟨a,td⟩:=z
    cases ha:step g p h with
    | none=>simp [poseStep,hq,ha,bind,Option.bind] at H
    | some y=>
      obtain ⟨b,bh⟩:=y
      cases hb:step g a ((td+4-d)%4) with
      | none=>simp [poseStep,hq,ha,hb,bind,Option.bind] at H
      | some v=>
        obtain ⟨c,ch⟩:=v
        have hq':step G (f p) ((heading off p h+d)%4)=some (f a,heading off a td):=by
          have he:((heading off p h+d)%4)=heading off p ((h+d)%4):=by unfold heading;omega
          rw [he];exact Hstep _ _ _ _ hq
        have ha':step G (f p) (heading off p h)=some (f b,heading off b bh):=Hstep _ _ _ _ ha
        have hb':step G (f a) ((heading off a td+4-d)%4)=some (f c,heading off c ch):=by
          have he:((heading off a td+4-d)%4)=heading off a ((td+4-d)%4):=by unfold heading;omega
          rw [he];exact Hstep _ _ _ _ hb
        rw [poseStep_known ha' hq',hb']
        have heport:((heading off p h+d)%4)=heading off p ((h+d)%4):=by unfold heading;omega
        have henh:((heading off a td+4-d)%4)=heading off a ((td+4-d)%4):=by unfold heading;omega
        have hs:poseStep g p h d = (if decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked b a)
          then none else some (a,((td+4-d)%4))) := by rw [poseStep_known ha hq,hb]
        have H':(if decide (d%2=1) && (eventsAt g.rows p ((h+d)%4) h).any (blocked b a)
          then none else some (a,((td+4-d)%4)))=some (q,nh):=hs.symm.trans H
        rw [heport,henh]
        by_cases ho:d%2=1
        · rw [blocked_any_cells, Hsweep ho, blocked_cells_map f hf, ←blocked_any_cells]
          by_cases Hbad:(eventsAt g.rows p ((h+d)%4) h).any (blocked b a)=true
          · simp [ho,Hbad] at H'
          · simp [ho,Bool.eq_false_iff.mpr Hbad] at H' ⊢
            obtain ⟨he,hh⟩:=H'
            subst q;subst nh;exact ⟨rfl,rfl⟩
        · simp [ho] at H' ⊢
          obtain ⟨he,hh⟩:=H'
          subst q;subst nh;exact ⟨rfl,rfl⟩

end HyperbolicBugma.ManeuverLift
