import SeedObjects
import CompactDirectionContract
import PeriodicPorts
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] compactIndex compactFrames lockRows cuts compactGeometry

def cutSlotsCheck (j : Nat) : Bool :=
  let c:=cuts[j]!
  compactR c.p && compactR c.v && c.h<4 && c.vh<4 &&
  compactD c.p c.h && compactD c.p ((c.h+2)%4) &&
  decide (step compactGeometry c.p c.h=some (c.v,c.vh)) &&
  decide ((compactCutFrame j).c0=compactFrames[c.p]!.c0) &&
  decide ((nextFrame (compactCutFrame j) 0).c0=compactFrames[c.v]!.c0)

theorem cut_slots_checked : (List.range 4).all cutSlotsCheck=true := by native_decide

theorem cut_slots {j : Nat} (hj : j<4) :
    compactR cuts[j]!.p=true ∧ compactR cuts[j]!.v=true ∧ cuts[j]!.h<4 ∧ cuts[j]!.vh<4 ∧
    compactD cuts[j]!.p cuts[j]!.h=true ∧ compactD cuts[j]!.p ((cuts[j]!.h+2)%4)=true ∧
    step compactGeometry cuts[j]!.p cuts[j]!.h=some (cuts[j]!.v,cuts[j]!.vh) ∧
    (compactCutFrame j).c0=compactFrames[cuts[j]!.p]!.c0 ∧
    (nextFrame (compactCutFrame j) 0).c0=compactFrames[cuts[j]!.v]!.c0 := by
  have h:=List.all_eq_true.mp cut_slots_checked j (List.mem_range.mpr hj)
  simp only [cutSlotsCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1,h.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.2,h.1.1.1.1.1.2,
    h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

def normalCutCarrier (j : Nat) : CompactCarrier := ⟨cuts[j]!.p,cuts[j]!.h,cuts[j]!.v,cuts[j]!.vh⟩

theorem compact_normal_carrier {r : Seed} (hr : r∈seeds) :
    compactCarrierOf r.state=some (normalCutCarrier r.atPort) := by
  have hs:compactTwinRoot r false=some r.state:=rfl
  obtain ⟨c,hc,hj,_,_,hp,hh,_,_,_,_,_,_,_⟩:=carrier_stock_sound hr hs
  have hstep:= (carrier_of_sound hc).2.2
  simp only [Bool.false_eq_true,if_false] at hh
  rw [hp,hh,(cut_slots hj).2.2.2.2.2.2.1] at hstep
  have hv : (cuts[r.atPort]!.v,cuts[r.atPort]!.vh)=(c.v,c.vh) := Option.some.inj hstep
  have he : c=normalCutCarrier r.atPort := by
    cases c
    simp [normalCutCarrier] at hp hh hv ⊢
    exact ⟨hp,hh,hv.1.symm,hv.2.symm⟩
  rwa [he] at hc

theorem compact_cut_centers {n l b j : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2) (hj : j<4) :
    (pFrames n)[compactIndex n l b cuts[j]!.p]!.c0=portPoint false l (4*b+j) ∧
    (pFrames n)[compactIndex n l b cuts[j]!.v]!.c0=portPoint true l (4*b+j) := by
  obtain ⟨hp,hv,_,_,_,_,_,hpc,hvc⟩:=cut_slots hj
  have hp':=compactR_slot hp
  have hv':=compactR_slot hv
  have h1:=compact_frame_at hn hl hb hp'.1 hp'.2
  have h2:=compact_frame_at hn hl hb hv'.1 hv'.2
  exact ⟨h1.2.trans (by rw [←hpc];exact (compact_lock_port hb hj).1),
    h2.2.trans (by rw [←hvc];exact (compact_lock_port hb hj).2)⟩

theorem actual_normal_cut_step {n l b j : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2) (hj : j<4)
    {g : Geometry} (hg : g.rows=(periodicAtlas n).rows) :
    step g (compactIndex n l b cuts[j]!.p) (compactHeading n l b cuts[j]!.p cuts[j]!.h) =
       some (compactIndex n l b cuts[j]!.v,compactHeading n l b cuts[j]!.v cuts[j]!.vh) := by
  obtain ⟨hp,hv,hd,hvh,hD,_,hs,_,_⟩:=cut_slots hj
  have hslot:=compactR_slot hp
  have h:=compact_step_mirrored hn hl hb hslot hd (compact_D_query hslot hD) (g:=compactGeometry) (by unfold compactGeometry geometry;rfl) hg
  rwa [hs] at h

end HyperbolicBugma.GlobalTransport
