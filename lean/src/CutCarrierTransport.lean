import CutReplant
import TimerTransportBoard
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.CellList HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
attribute [local irreducible] compactIndex compactFrames pFrames cuts lockRows seeds clean

theorem TimerCutData.carryFree {n : Nat} (hn : 3≤n) (d : TimerCutData n) :
    CarryFree (fixedObjects n d.get d.goal) (compactIndex n d.l d.b d.c.p)
      (compactIndex n d.l d.b d.c.v) := by
  obtain ⟨c,hc,_,_,_,_,_,hp,hv,_,_,_,hstock,_⟩:=carrier_stock_sound d.seed_mem d.hroot
  have he:c=d.c:=Option.some.inj (hc.symm.trans d.hc)
  subst c
  intro o ho
  unfold fixedObjects at ho
  rcases List.mem_append.mp ho with ho|ho
  · obtain ⟨i,hi,ho⟩:=List.mem_flatMap.mp ho
    have hi':i<2*n:=List.mem_range.mp hi
    by_cases hidx:i=2*d.l+d.b
    · subst i
      rw [show (2*d.l+d.b)/2=d.l by have:=d.hb;omega,
          show (2*d.l+d.b)%2=d.b by have:=d.hb;omega] at ho
      obtain ⟨v,hv',rfl⟩:=List.mem_map.mp ho
      exact ⟨fun h=> (hstock v hv').1 (compactIndex_inj d.hb _ _ h),
        fun h=> (hstock v hv').2 (compactIndex_inj d.hb _ _ h)⟩
    · exact ⟨placed_other_absent hn d.hl d.hb (compactR_slot hp) d.hvalid hi' hidx ho,
        placed_other_absent hn d.hl d.hb (compactR_slot hv) d.hvalid hi' hidx ho⟩
  · exact ⟨goal_region_absent hn d.hl d.hb d.hgoal hp o ho,
      goal_region_absent hn d.hl d.hb d.hgoal hv o ho⟩

theorem TimerCutData.cleanCarrier {n : Nat} (hn : 3≤n) (d : TimerCutData n) :
    CleanCarrier (timerInitialGeometry n) (inventoryAt (fixedObjects n d.get d.goal))
      d.e d.eh d.v d.vh d.phys (compactIndex n d.l d.b d.c.p)
      (compactHeading n d.l d.b d.c.p d.c.h) := by
  have hC:=d.carrierActual hn
  rw [d.phys_canonical] at hC ⊢
  exact timerBoard_clean_carrier d.hvalid d.hgoal (d.carryFree hn) hC

theorem same_carrier_pose {g : Geometry} {s t : Game.State} {p h a ah b bh : Nat}
    (A : Carrier g s p h a ah) (B : Carrier g t p h b bh) :
    a=b ∧ ah=bh := Prod.mk.inj (Option.some.inj (A.stepAhead.symm.trans B.stepAhead))

/-- Equality of complete stable physical states follows from identical
fixed stocks, sentinel, and player pose, regardless of how a seed's
representative was replanted. -/
theorem TimerCutData.samePose {n : Nat} (hn : 3≤n) (D : TimerCutData n)
    {get : Nat→Seed} {p h a ah : Nat}
    (hstock : stockList n D.get=stockList n get)
    (hpose : p=compactIndex n D.l D.b D.c.p ∧ h=compactHeading n D.l D.b D.c.p D.c.h)
    (C : Carrier (timerInitialGeometry n)
      (timerBoard n get p (timerCarry p h a ah) D.goal) p h a ah) :
    timerBoard n get p (timerCarry p h a ah) D.goal=D.phys := by
  obtain ⟨rfl,rfl⟩:=hpose
  have hC:=D.carrierActual hn
  obtain ⟨rfl,rfl⟩:=same_carrier_pose C hC
  rw [D.phys_canonical]
  unfold timerBoard
  rw [hstock]
end HyperbolicBugma.GlobalTransport
