import ProtectedSweep
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalTransport
open HyperbolicBugma.SweepFrame
open HyperbolicBugma.PushFrame (heading)

theorem ProtectedEmbed.contact_event_rows {A : ChartMove} {fs ts : Array Frame} {Q : Vec→Prop}
    (h : ProtectedEmbed A fs ts Q) {p port hd : Nat} {es : List CanonicalEvent}
    (hp : p<fs.size) (hc : Q fs[p]!.c0)
    (he : ∀ e∈es,Q (baseTransform (fromFrames fs).rows[p]! port hd e.center)) :
    HyperbolicBugma.LongLock.contacts (fromFrames ts).rows es
      (ProtectedEmbed.slot A fs ts p) port hd =
    (HyperbolicBugma.LongLock.contacts (fromFrames fs).rows es p port hd).map
      (mapEvent (ProtectedEmbed.slot A fs ts) (fun _=>0)) := by
  rw [long_contacts_eq,long_contacts_eq]
  dsimp only
  rw [h.contacts_map hp hc he,List.map_map,List.map_map]
  apply List.map_congr_left
  intro c hm
  simp only [Function.comp_apply]
  apply contact_event_map
  intro i hi
  have hs : centerIndex (fromFrames fs).rows c.center=some i := by
    unfold makeContacts at hm
    obtain ⟨e,hem,hce⟩:=List.mem_map.mp hm
    rw [← hce] at hi ⊢
    exact hi
  have hci := centerIndex_sound hs
  have hq : Q c.center := by
    unfold makeContacts at hm
    obtain ⟨e,hem,hce⟩:=List.mem_map.mp hm
    rw [← hce]
    exact he e hem
  have hf := h.frame hci.1 (by rw [hci.2]; exact hq)
  rw [row_neighbors_eq _ _ hf.1,row_neighbors_eq _ _ hci.1,hf.2,A.neighbors]

theorem crossing_events_eq (rows : Array Row) (p port h : Nat) :
    eventsAt rows p port h=
      HyperbolicBugma.LongLock.contacts rows (canonical 1 touched1) p port h := rfl

/-- Complete crossing sweep contact correspondence. Not just the first
    intersection cell but rank, exit rank and push direction agree. -/
theorem ProtectedEmbed.crossing_events {A : ChartMove} {fs ts : Array Frame} {Q : Vec→Prop}
    (h : ProtectedEmbed A fs ts Q) {p port hd : Nat}
    (hp : p<fs.size) (hc : Q fs[p]!.c0)
    (he : ∀ e∈canonical 1 touched1,
      Q (baseTransform (fromFrames fs).rows[p]! port hd e.center)) :
    eventsAt (fromFrames ts).rows (ProtectedEmbed.slot A fs ts p) port hd=
      (eventsAt (fromFrames fs).rows p port hd).map (mapEvent (ProtectedEmbed.slot A fs ts) (fun _=>0)) := by
  rw [crossing_events_eq,crossing_events_eq]
  exact h.contact_event_rows hp hc he

end HyperbolicBugma.GlobalGeometry
