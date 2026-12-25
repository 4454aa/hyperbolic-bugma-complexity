import CutBoardData
import CarrierActions
import GaugeScan
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.DamageFrame
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.WriteFrame HyperbolicBugma.ScanFrame HyperbolicBugma.CarrierActions
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] compactGeometry compactIndex lockRows seeds clean cuts

def carrierReadCheck (r : Seed) (rev : Bool) (b : Nat) : Bool :=
  match compactTwinRoot r rev with
  | none=>false
  | some s=>match compactCarrierOf s with
    | none=>false
    | some c=>
      let g:=normalizedCompactGeometry (b==1)
      let t:=normalizedRoot b s
      decide (s.cells[c.p]! =⟨1,c.h⟩) && decide (s.cells[c.v]! =⟨103,c.vh⟩) &&
      directionTopScanCheck (normalizedCompactD (b==1)) compactR g t c.p &&
      decide (scan g t c.p=[(c.v,normalizedHeading (b==1) c.vh,103)])

theorem carrier_reads_checked : seeds.all (fun r=>(List.range 2).all (fun b=>
    carrierReadCheck r false b && carrierReadCheck r true b))=true := by native_decide
theorem carrier_reads_sound {r : Seed} (hr : r∈seeds) {b : Nat} (hb : b<2) {rev : Bool} {s : Game.State}
    {c : CompactCarrier} (hs : compactTwinRoot r rev=some s) (hc : compactCarrierOf s=some c) :
    s.cells[c.p]! =⟨1,c.h⟩ ∧ s.cells[c.v]! =⟨103,c.vh⟩ ∧
    directionTopScanCheck (normalizedCompactD (b==1)) compactR (normalizedCompactGeometry (b==1))
      (normalizedRoot b s) c.p=true ∧
    scan (normalizedCompactGeometry (b==1)) (normalizedRoot b s) c.p=[(c.v,normalizedHeading (b==1) c.vh,103)] := by
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp carrier_reads_checked r hr) b (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true] at hh
  have h : carrierReadCheck r rev b=true := by cases rev <;> simp_all
  simp only [carrierReadCheck,hs,hc,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem root_mapped_cell {n l b q : Nat} {s t : Game.State} {id h : Nat}
    (hrel : related (fun q=>compactR q=true) (compactIndex n l b) (compactOff n l b) (normalizedRoot b s) t)
    (hq : compactR q=true) (hs : q<s.cells.size) (he : s.cells[q]! =⟨id,h⟩) (hh : h<4) (hi : id≠0) :
    t.cells[compactIndex n l b q]! =⟨id,compactHeading n l b q h⟩ := by
  rw [(hrel.1 q hq).2.2,←mappedEntity_normalized hs,he]
  have hmap:=mapped_obj_entity (n:=n) (l:=l) (b:=b) (o:=(q,id,h)) hh
  simpa [CellList.objEntity,mapObject,hi] using hmap.symm

theorem TimerCutData.carrierActual {n : Nat} (hn : 3≤n) (d : TimerCutData n) :
    Carrier (timerInitialGeometry n) d.phys
      (compactIndex n d.l d.b d.c.p) (compactHeading n d.l d.b d.c.p d.c.h)
      (compactIndex n d.l d.b d.c.v) (compactHeading n d.l d.b d.c.v d.c.vh) := by
  obtain ⟨c,hc,hj,hsize,hstatus,hp,hh,hRp,hRv,hneq,hh4,hvh4,_,_⟩:=carrier_stock_sound d.seed_mem d.hroot
  have he:c=d.c:=Option.some.inj (hc.symm.trans d.hc)
  subst c
  have H:=d.related hn
  obtain ⟨hhero,hheart,hscan,hsc⟩:=carrier_reads_sound d.seed_mem d.hb d.hroot d.hc
  have hsrcp : d.c.p<d.root.cells.size := by
    rw [hsize];simp only [compactR,Bool.and_eq_true,decide_eq_true_eq] at hRp
    exact hRp.1.1
  have hsrcv : d.c.v<d.root.cells.size := by
    rw [hsize];simp only [compactR,Bool.and_eq_true,decide_eq_true_eq] at hRv
    exact hRv.1.1
  have hpair:=carrier_of_sound d.hc
  refine ⟨timerBoard_player _ _ _ _ _,timerBoard_status _ _ _ _ _,
    (H.1 _ hRp).2.1,(H.1 _ hRv).2.1,fun h=>hneq (compactIndex_inj d.hb _ _ h),
    root_mapped_cell H hRp hsrcp hhero hh4 (by decide),
    root_mapped_cell H hRv hsrcv hheart hvh4 (by decide),
    inverseGauge_lt _ _ _,inverseGauge_lt _ _ _,?_,?_⟩
  · have hD : compactD d.c.p d.c.h=true := by
      rw [hp,hh]
      cases hrev:d.rev
      · simpa [hrev] using (cut_slots hj).2.2.2.2.1
      · simpa [hrev] using (cut_slots hj).2.2.2.2.2.1
    have hslot:=compactR_slot hRp
    have hstep:=compact_step_mirrored hn d.hl d.hb hslot hh4 (compact_D_query hslot hD)
      (g:=compactGeometry) (by unfold compactGeometry geometry;rfl) (g':=timerInitialGeometry n) rfl
    rwa [hpair.2.2] at hstep
  · have hstep:=compact_direction_contract hn d.hl d.hb (g':=timerInitialGeometry n) rfl
    have hS:=directionScan_off H hstep hscan (timer_geometry_size (b:=d.b) hn)
    rw [hsc] at hS
    simpa [relabelHearts,←compact_heading_factor n d.l d.b d.c.v hvh4] using hS

end HyperbolicBugma.GlobalTransport
