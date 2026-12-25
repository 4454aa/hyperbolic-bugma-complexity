import CompactContactActual
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport HyperbolicBugma.FullState HyperbolicBugma.MirrorPorts
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] compactFrames lockFrame compactIndex

/-- The actual global lock contact list, including cell identities,
incoming push ports, ranks and exit ranks, is exactly the source list
under the same rigid placement and heading gauge as the actual step. -/
theorem compact_sweep_mirrored {n l b p d h : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    (hp : compactSlot p) (hd : d<4) (hh : h<4) (hodd : (h+d)%2=1)
    {es : List CanonicalEvent} (hes : es=events1 ∨ es=events2)
    (hqueries : ∀ e∈es,compactQuery (baseTransform (fromFrames compactFrames).rows[p]! d h e.center)) :
    HyperbolicBugma.LongLock.contacts (periodicAtlas n).rows es (compactIndex n l b p)
      (compactHeading n l b p d) (compactHeading n l b p h) =
    (HyperbolicBugma.LongLock.contacts (fromFrames compactFrames).rows es p d h).map
      (gaugeEvent (compactIndex n l b) (compactHeading n l b)) := by
  rw [long_contacts_eq,long_contacts_eq]
  dsimp only
  rw [compact_contacts_mirrored hn hl hb hp hd hh hodd hqueries,List.map_map,List.map_map]
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp_apply]
  rw [periodic_rows_as_frames]
  apply contact_event_gauge (F:=lockFrame l b) (j:=compactGauge n l b) (rev:=(b==1)) (fun _ _ he=>lockFrame_inj hb he)
  · intro i hi
    have hslot := compact_event_slot hc hqueries hi
    have hframe := compact_frame_at hn hl hb hslot.1 hslot.2
    refine ⟨hslot.1,hframe.1,compact_gauge_frame hn hl hb hslot,?_⟩
    apply List.all_eq_true.mp (periodic_gram n)
    rw [getElem!_pos (pFrames n) (compactIndex n l b i) hframe.1]
    have hm:=Array.mem_toList.mpr (Array.getElem_mem hframe.1)
    simpa [pFrames] using hm
  · intro i v hi hpred hstart
    obtain ⟨hpa,hpb⟩:=compact_slot_exclusions hp
    exact compact_pred_sound hp.1 hpa hpb hd hh hodd hes hc hi hpred hstart

end HyperbolicBugma.GlobalTransport
