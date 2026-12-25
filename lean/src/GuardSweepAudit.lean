import GuardStepAudit
import ProtectedSweepFull
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GlobalTransport HyperbolicBugma.SweepFrame

def contactGuardCheck (R : Nat→Bool) (qs : List Vec) (fs : Array Frame) (es : List CanonicalEvent) : Bool :=
  let ix:=centersSet qs
  let rows:=(fromFrames fs).rows
  (List.range fs.size).all fun p=>!R p ||
    (List.range 4).all (fun port=>
      (List.range 4).all (fun h=>es.all (fun e=>ix.contains (baseTransform rows[p]! port h e.center))))

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem lock_contact1 : contactGuardCheck lockR lockQList lockFrames (canonical 1 touched1)=true := by native_decide
theorem lock_contact2 : contactGuardCheck lockR lockQList lockFrames (canonical 2 touched2)=true := by native_decide
theorem cross_contact1 : contactGuardCheck crossR crossQList crossFrames (canonical 1 touched1)=true := by native_decide

theorem contact_guard_sound {R : Nat→Bool} {qs : List Vec} {fs : Array Frame} {es : List CanonicalEvent}
    (hc : contactGuardCheck R qs fs es=true) {p port h : Nat}
    (hp : p<fs.size) (hr : R p=true) (hd : port<4) (hh : h<4) :
    ∀ e∈es,baseTransform (fromFrames fs).rows[p]! port h e.center∈qs := by
  have hs:=List.all_eq_true.mp hc p (List.mem_range.mpr hp)
  simp only [hr,Bool.not_true,Bool.false_or] at hs
  have hd':=List.all_eq_true.mp hs port (List.mem_range.mpr hd)
  have hh':=List.all_eq_true.mp hd' h (List.mem_range.mpr hh)
  intro e he
  have hm:=List.all_eq_true.mp hh' e he
  simpa [centersSet_contains,List.contains_iff_mem] using hm

theorem lock_contacts1_match {A : ChartMove} {ts : Array Frame}
    (h : ProtectedEmbed A lockFrames ts lockQ) {p port hd : Nat}
    (hp : lockR p=true) (hport : port<4) (hh : hd<4) :
    HyperbolicBugma.LongLock.contacts (fromFrames ts).rows (canonical 1 touched1)
      (ProtectedEmbed.slot A lockFrames ts p) port hd=
    (HyperbolicBugma.LongLock.contacts (fromFrames lockFrames).rows (canonical 1 touched1) p port hd).map
      (mapEvent (ProtectedEmbed.slot A lockFrames ts) (fun _=>0)) := by
  have hi:=lockR_in hp
  obtain ⟨hc,_⟩:=row_guard_sound lock_row_guard hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact h.contact_event_rows hi hc (contact_guard_sound lock_contact1 hi hp hport hh)

theorem lock_contacts2_match {A : ChartMove} {ts : Array Frame}
    (h : ProtectedEmbed A lockFrames ts lockQ) {p port hd : Nat}
    (hp : lockR p=true) (hport : port<4) (hh : hd<4) :
    HyperbolicBugma.LongLock.contacts (fromFrames ts).rows (canonical 2 touched2)
      (ProtectedEmbed.slot A lockFrames ts p) port hd=
    (HyperbolicBugma.LongLock.contacts (fromFrames lockFrames).rows (canonical 2 touched2) p port hd).map
      (mapEvent (ProtectedEmbed.slot A lockFrames ts) (fun _=>0)) := by
  have hi:=lockR_in hp
  obtain ⟨hc,_⟩:=row_guard_sound lock_row_guard hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact h.contact_event_rows hi hc (contact_guard_sound lock_contact2 hi hp hport hh)

theorem crossing_contacts_match {A : ChartMove} {ts : Array Frame}
    (h : ProtectedEmbed A crossFrames ts crossQ) {p port hd : Nat}
    (hp : crossR p=true) (hport : port<4) (hh : hd<4) :
    eventsAt (fromFrames ts).rows (ProtectedEmbed.slot A crossFrames ts p) port hd=
      (eventsAt (fromFrames crossFrames).rows p port hd).map (mapEvent (ProtectedEmbed.slot A crossFrames ts) (fun _=>0)) := by
  have hi:=crossR_in hp
  obtain ⟨hc,_⟩:=row_guard_sound cross_row_guard hi hp (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)
  exact h.crossing_events hi hc (contact_guard_sound cross_contact1 hi hp hport hh)

end HyperbolicBugma.GuardGeometry
