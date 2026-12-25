import CutPortPose
import TimerTransportInventory
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.CellList HyperbolicBugma.CarrierActions HyperbolicBugma.MirrorTemplate
set_option maxHeartbeats 1000000
attribute [local irreducible] compactGeometry compactFrames compactIndex cuts seeds clean

theorem carrier_exists {r : Seed} (hr : r∈seeds) (rev : Bool) :
    ∃ s c,compactTwinRoot r rev=some s ∧ compactCarrierOf s=some c := by
  have h:=List.all_eq_true.mp carrier_stock_checked r hr
  simp only [Bool.and_eq_true] at h
  have hh:checkCarrierStock r rev=true:=by cases rev <;> simp_all
  unfold checkCarrierStock at hh
  cases hs:compactTwinRoot r rev with
  | none=>simp [hs] at hh
  | some s=>
    cases hc:compactCarrierOf s with
    | none=>simp [hs,hc] at hh
    | some c=>exact ⟨s,c,rfl,hc⟩

theorem TimerCutData.replant {n : Nat} (d : TimerCutData n) {l b j : Nat}
    (hl : l<n) (hb : b<2) (hj : j<4) (rev : Bool) :
    ∃ D : TimerCutData n,D.l=l ∧ D.b=b ∧ D.j=j ∧ D.rev=rev ∧
      D.goal=d.goal ∧ stockList n D.get=stockList n d.get ∧
      stockLabels n D.get=stockLabels n d.get ∧ (d.clean→D.clean) := by
  let i:=2*l+b
  have hi:i<2*n:=by dsimp [i];omega
  obtain ⟨r,hr,hm,hstock,hport,hlabel⟩:=replant_seed (d.hvalid i hi) hj
  obtain ⟨s,c,hs,hc⟩:=carrier_exists hm rev
  let D:TimerCutData n:={
    get:=stockUpdate d.get i r
    l:=l,b:=b,j:=j,rev:=rev,root:=s,c:=c
    e:=d.e,eh:=d.eh,v:=d.v,vh:=d.vh
    hvalid:=stockUpdate_valid d.hvalid hm
    hl:=hl,hb:=hb,hj:=hj
    hport:=by simp [stockUpdate,i,hport]
    hroot:=by simp [stockUpdate,i,hs]
    hc:=hc,hgoal:=d.hgoal }
  refine ⟨D,rfl,rfl,rfl,rfl,rfl,stockList_update_same hstock,stock_labels_update_same hlabel,?_⟩
  intro hclean k hk
  by_cases he:k=i
  · subst k
    obtain ⟨r',hr',hc',_,_,_⟩:=replant_clean (hclean i hi) hj
    have he:r'=r:=Option.some.inj (hr'.symm.trans hr)
    subst r'
    simp [D,stockUpdate,hc']
  · simpa [D,stockUpdate,he] using hclean k hk

theorem TimerCutData.carry_eq {n : Nat} (d : TimerCutData n) :
    mapObjects n d.l d.b d.c.objects =
    timerCarry (compactIndex n d.l d.b d.c.p) (compactHeading n d.l d.b d.c.p d.c.h)
      (compactIndex n d.l d.b d.c.v) (compactHeading n d.l d.b d.c.v d.c.vh) := rfl

theorem TimerCutData.phys_canonical {n : Nat} (d : TimerCutData n) :
    d.phys=timerBoard n d.get (compactIndex n d.l d.b d.c.p)
    (timerCarry (compactIndex n d.l d.b d.c.p) (compactHeading n d.l d.b d.c.p d.c.h)
      (compactIndex n d.l d.b d.c.v) (compactHeading n d.l d.b d.c.v d.c.vh)) d.goal := by
  unfold TimerCutData.phys
  rw [d.carry_eq]

end HyperbolicBugma.GlobalTransport
