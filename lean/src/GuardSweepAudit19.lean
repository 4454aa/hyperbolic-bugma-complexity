import GuardStepAudit19
import GuardSweepAudit
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GlobalTransport HyperbolicBugma.SweepFrame

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem lock_contact119 : contactGuardCheck lockR19 lockQList19 lockFrames (canonical 1 touched1)=true := by native_decide
theorem lock_contact219 : contactGuardCheck lockR19 lockQList19 lockFrames (canonical 2 touched2)=true := by native_decide
theorem cross_contact119 : contactGuardCheck crossR19 crossQList19 crossFrames (canonical 1 touched1)=true := by native_decide

theorem lock_contacts1_match19 {A : ChartMove} {ts : Array Frame}
    (h : ProtectedEmbed A lockFrames ts lockQ19) {p port hd : Nat}
    (hp : lockR19 p=true) (hport : port<4) (hh : hd<4) :
    HyperbolicBugma.LongLock.contacts (fromFrames ts).rows (canonical 1 touched1)
      (ProtectedEmbed.slot A lockFrames ts p) port hd=
    (HyperbolicBugma.LongLock.contacts (fromFrames lockFrames).rows (canonical 1 touched1) p port hd).map
      (mapEvent (ProtectedEmbed.slot A lockFrames ts) (fun _=>0)) := by
  have hi:=lockR19_in hp
  obtain ⟨hc,_⟩:=row_guard_sound lock_row_guard19 hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact h.contact_event_rows hi hc (contact_guard_sound lock_contact119 hi hp hport hh)

theorem lock_contacts2_match19 {A : ChartMove} {ts : Array Frame}
    (h : ProtectedEmbed A lockFrames ts lockQ19) {p port hd : Nat}
    (hp : lockR19 p=true) (hport : port<4) (hh : hd<4) :
    HyperbolicBugma.LongLock.contacts (fromFrames ts).rows (canonical 2 touched2)
      (ProtectedEmbed.slot A lockFrames ts p) port hd=
    (HyperbolicBugma.LongLock.contacts (fromFrames lockFrames).rows (canonical 2 touched2) p port hd).map
      (mapEvent (ProtectedEmbed.slot A lockFrames ts) (fun _=>0)) := by
  have hi:=lockR19_in hp
  obtain ⟨hc,_⟩:=row_guard_sound lock_row_guard19 hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact h.contact_event_rows hi hc (contact_guard_sound lock_contact219 hi hp hport hh)

theorem crossing_contacts_match19 {A : ChartMove} {ts : Array Frame}
    (h : ProtectedEmbed A crossFrames ts crossQ19) {p port hd : Nat}
    (hp : crossR19 p=true) (hport : port<4) (hh : hd<4) :
    eventsAt (fromFrames ts).rows (ProtectedEmbed.slot A crossFrames ts p) port hd=
      (eventsAt (fromFrames crossFrames).rows p port hd).map (mapEvent (ProtectedEmbed.slot A crossFrames ts) (fun _=>0)) := by
  have hi:=crossR19_in hp
  obtain ⟨hc,_⟩:=row_guard_sound cross_row_guard19 hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact h.crossing_events hi hc (contact_guard_sound cross_contact119 hi hp hport hh)

end HyperbolicBugma.GuardGeometry
