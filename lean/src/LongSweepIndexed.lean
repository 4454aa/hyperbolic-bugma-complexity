import GuardSweepAudit19
import CompactNormalizedSweep
import CompactCachedMask
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.LongLock HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport
open HyperbolicBugma.SweepFrame HyperbolicBugma.ReadAudit
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem lock_contacts_indexed (es : List CanonicalEvent) (p d h : Nat) :
    makeContacts (fromFrames lockFrames).rows es p d h =
      contactsIndexed (fromFrames lockFrames) es p d h := by
  unfold makeContacts contactsIndexed
  apply List.map_congr_left
  intro e he
  dsimp only
  rw [centerIndex_hash lock_nodup]

theorem lock_indexedEvents (es : List CanonicalEvent) (p d h : Nat) :
    contacts longRows es p d h=indexedEvents (fromFrames lockFrames) es p d h := by
  have hrows : longRows=(fromFrames lockFrames).rows := lock_actual_rows
  rw [hrows,long_contacts_eq,lock_contacts_indexed]
  rfl

/-- Compare the already generated real long-lock table with a hash-indexed
exact contact oracle; all closed canonical templates are fixed constants. -/
def longSweepIndexedAudit : Bool :=
  let g:=longGeometry
  let T:=fromFrames lockFrames
  (List.range lockFrames.size).all (fun p=>!lockR19 p ||
    (List.range 4).all (fun port=>(List.range 4).all (fun h=>
      if (port+h)%2==1 && g.rows[p]!.links[port]!.isSome then
        g.sweep p port h 1==some (indexedEvents T events1 p port h) &&
        g.sweep p port h 2==some (indexedEvents T events2 p port h)
      else true)))

set_option maxHeartbeats 0 in
theorem longSweepIndexed_verified : longSweepIndexedAudit=true := by native_decide

theorem longSweepIndexed_exact {p port h : Nat} (hp : lockR19 p=true) (hd : port<4) (hh : h<4)
    (ho : (port+h)%2=1) (hl : longGeometry.rows[p]!.links[port]!.isSome=true) :
    longGeometry.sweep p port h 1=some (contacts longRows events1 p port h) ∧
    longGeometry.sweep p port h 2=some (contacts longRows events2 p port h) := by
  have h0:=List.all_eq_true.mp longSweepIndexed_verified p (List.mem_range.mpr (lockR19_in hp))
  simp only [hp,Bool.not_true,Bool.false_or] at h0
  have h1:=List.all_eq_true.mp (List.all_eq_true.mp h0 port (List.mem_range.mpr hd)) h (List.mem_range.mpr hh)
  simp only [ho,hl,beq_self_eq_true,Bool.true_and,if_true,Bool.and_eq_true,beq_iff_eq] at h1
  rw [lock_indexedEvents,lock_indexedEvents]
  exact h1

theorem longSweep_match_indexed19 {A : ChartMove} {ts : Array Frame}
    (hm : ProtectedEmbed A lockFrames ts lockQ19)
    {p port h k : Nat} (hp : lockR19 p=true) (hd : port<4) (hh : h<4)
    (ho : (port+h)%2=1) (hl : longGeometry.rows[p]!.links[port]!.isSome=true)
    (hk : k=1∨k=2) :
    some (contacts (fromFrames ts).rows (if k=1 then events1 else events2)
      (ProtectedEmbed.slot A lockFrames ts p) port h)=
    (longGeometry.sweep p port h k).map (List.map (mapEvent (ProtectedEmbed.slot A lockFrames ts) (fun _=>0))) := by
  have hrows : longRows=(fromFrames lockFrames).rows := lock_actual_rows
  obtain ⟨h1,h2⟩:=longSweepIndexed_exact hp hd hh ho hl
  rcases hk with rfl|rfl
  · rw [h1,hrows]
    simp only [if_pos rfl,Option.map_some]
    have hm' := lock_contacts1_match19 hm hp hd hh
    rw [HyperbolicBugma.EmptyFastBridge.contacts_canonical] at hm'
    exact congrArg some hm'
  · rw [h2,hrows]
    simp only [if_neg (by decide : 2≠1),Option.map_some]
    have hm' := lock_contacts2_match19 hm hp hd hh
    rw [canonicalTwo_eq] at hm'
    exact congrArg some hm'
end HyperbolicBugma.GuardGeometry
