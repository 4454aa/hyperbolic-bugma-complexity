import CompactBaseActual
import GaugeContactCore
import CompactSweepPred
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport HyperbolicBugma.FullState HyperbolicBugma.MirrorPorts
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] compactFrames lockFrame compactIndex

theorem compact_contacts_mirrored {n l b p d h : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    (hp : compactSlot p) (hd : d<4) (hh : h<4) (hodd : (h+d)%2=1)
    {es : List CanonicalEvent}
    (hqueries : ∀ e∈es,compactQuery (baseTransform (fromFrames compactFrames).rows[p]! d h e.center)) :
    makeContacts (periodicAtlas n).rows es (compactIndex n l b p) (compactHeading n l b p d) (compactHeading n l b p h)=
      (makeContacts (fromFrames compactFrames).rows es p d h).map
        (mapContact (chartShift (lockFrame l b) (fun _ _ he=>lockFrame_inj hb he)) (compactIndex n l b)) := by
  unfold makeContacts
  rw [List.map_map]
  apply List.map_congr_left
  intro e hem
  dsimp only [Function.comp_apply,mapContact]
  change (⟨e,baseTransform (periodicAtlas n).rows[compactIndex n l b p]! _ _ e.center,
    centerIndex (periodicAtlas n).rows (baseTransform (periodicAtlas n).rows[compactIndex n l b p]! _ _ e.center)⟩ : Contact)=_
  rw [compact_base_mirrored hn hl hb hp hd hh hodd]
  have hx:=hqueries e hem
  rw [periodic_rows_as_frames]
  rw [centerIndex_hash (pFrames_nodup n),centerIndex_hash compact_frames_nodup]
  exact congrArg (fun c=> (⟨e,shift (lockFrame l b) (baseTransform (fromFrames compactFrames).rows[p]! d h e.center),c⟩ : Contact))
    (compact_index_query hn hl hb hx)

theorem compact_event_slot {p d h i : Nat} {es : List CanonicalEvent} {c : Contact}
    (hc : c∈makeContacts (fromFrames compactFrames).rows es p d h)
    (hqueries : ∀ e∈es,compactQuery (baseTransform (fromFrames compactFrames).rows[p]! d h e.center))
    (hcell : c.cell=some i) : compactSlot i := by
  unfold makeContacts at hc
  obtain ⟨e,hem,he⟩:=List.mem_map.mp hc
  have hx := hqueries e hem
  rw [← he] at hcell
  dsimp only at hcell
  rw [centerIndex_hash compact_frames_nodup] at hcell
  exact compact_query_slot hx hcell

theorem compact_slot_exclusions {p : Nat} (hp : compactSlot p) : p≠231 ∧ p≠232 := by
  have h:=List.all_eq_true.mp compact_slot_checked p (List.mem_range.mpr hp.1)
  rw [List.contains_iff_mem.mpr hp.2] at h
  simp [bne] at h
  exact h


end HyperbolicBugma.GlobalTransport
