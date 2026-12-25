import CutBoardCarrier
import NetworkPortIndex
import GoalInitialIndex
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.ReadAudit
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames pFrames lockRows cuts

theorem cut_neighbor_checked : (List.range 4).all (fun j=>decide
    ((neighborsOf compactFrames[cuts[j]!.p]!)[cuts[j]!.h]! = compactFrames[cuts[j]!.v]!.c0))=true := by native_decide
theorem cut_neighbor {j : Nat} (hj : j<4) :
    (neighborsOf compactFrames[cuts[j]!.p]!)[cuts[j]!.h]! = compactFrames[cuts[j]!.v]!.c0 :=
  of_decide_eq_true (List.all_eq_true.mp cut_neighbor_checked j (List.mem_range.mpr hj))

theorem compact_cut_index {n l b j : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2) (hj : j<4) :
    (periodicAtlas n).index.get? (portPoint false l (4*b+j)) =
    some (compactIndex n l b cuts[j]!.p) := by
  have hslot:=compactR_slot (cut_slots hj).1
  have hp:=compact_frame_at hn hl hb hslot.1 hslot.2
  have hc:=(compact_cut_centers hn hl hb hj).1
  obtain ⟨i,hi⟩:=Option.isSome_iff_exists.mp ((periodic_atlas_index n _).mpr
      (port_open hn hl (by omega : 4*b+j<8) false))
  have hi':(fromFrames (pFrames n)).index.get? (portPoint false l (4*b+j))=some i:=by simpa only [periodic_family_atlas] using hi
  obtain ⟨hiB,hiC,_⟩:=indexed_center hi'
  have hN : ((pFrames n).toList.map Frame.c0).Nodup := by
    simp [pFrames,periodic_centers,map_nodup]
  have hie:=array_center_inj hN hiB hp.1 (hiC.trans hc.symm)
  rwa [hie] at hi

theorem compact_cut_posePair {n l b j : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2) (hj : j<4) :
    portPosePair n l (4*b+j)=
      some (4*compactIndex n l b cuts[j]!.p+compactHeading n l b cuts[j]!.p cuts[j]!.h,
        4*compactIndex n l b cuts[j]!.p+(compactHeading n l b cuts[j]!.p cuts[j]!.h+2)%4) := by
  have hslots:=cut_slots hj
  have hslot:=compactR_slot hslots.1
  have hvslot:=compactR_slot hslots.2.1
  have hp:=compact_frame_at hn hl hb hslot.1 hslot.2
  have hv:=compact_frame_at hn hl hb hvslot.1 hvslot.2
  have hc:=(compact_cut_centers hn hl hb hj).2
  have hneigh:=compact_neigh_at hn hl hb hslot hslots.2.2.1
  rw [cut_neighbor hj,←hv.2,hc] at hneigh
  have hfind:=neighbor_find_unique (pFrames n)[compactIndex n l b cuts[j]!.p]!
      (periodic_frame_gram_at hp.1) (inverseGauge_lt _ _ _) hneigh
  have hhead : compactHeading n l b cuts[j]!.p cuts[j]!.h<4 := inverseGauge_lt _ _ _
  have hfind' : ((periodicAtlas n).rows[compactIndex n l b cuts[j]!.p]!.adjacent.findIdx?
      (fun q=>q==portPoint true l (4*b+j)))=some (compactHeading n l b cuts[j]!.p cuts[j]!.h) := by
    rw [periodic_family_atlas,row_neighbors_eq _ _ hp.1]
    exact hfind
  unfold portPosePair posesOf
  rw [compact_cut_index hn hl hb hj]
  simp only [bind,Option.bind,hfind',Pure.pure]

theorem TimerCutData.real_port_pose {n : Nat} (hn : 3≤n) (d : TimerCutData n)
    {T : Network} (hT : buildPeriodic n=some T) :
    T.ports[2*(8*d.l+4*d.b+d.j)+(if d.rev then 1 else 0)]! =
    4*compactIndex n d.l d.b d.c.p + compactHeading n d.l d.b d.c.p d.c.h := by
  have hp:=d.carrier_cut
  obtain ⟨c,hc,hport,_,_,_,hh,_,_,_,_,_,_,_⟩:=carrier_stock_sound d.seed_mem d.hroot
  have he:c=d.c:=Option.some.inj (hc.symm.trans d.hc)
  subst c
  rw [show d.seed.atPort=d.j from d.hport] at hh
  have hpair:=compact_cut_posePair hn d.hl d.hb d.hj
  have h:=periodic_ports_value hT d.hl (by have:=d.hb;have:=d.hj;omega : 4*d.b+d.j<8)
      (if d.rev then 1 else 0) (by cases d.rev <;> decide) hpair
  rw [show 8*d.l+(4*d.b+d.j)=8*d.l+4*d.b+d.j by omega] at h
  rw [h,hp,hh]
  cases d.rev
  · rfl
  · simp only [if_true,Nat.one_ne_zero,if_false]
    unfold compactHeading
    rw [inverseGauge_reverse]

end HyperbolicBugma.GlobalTransport
