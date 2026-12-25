import ActualInputEvents
namespace HyperbolicBugma.ActualInputStep
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedEvents HyperbolicBugma.BaseAlgebra
open HyperbolicBugma.FullGeometryShortExact HyperbolicBugma.RestrictedGroup
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem events1_sorted : events1.Pairwise (fun a b=>a.rank≤b.rank) := by native_decide
theorem events2_sorted : events2.Pairwise (fun a b=>a.rank≤b.rank) := by native_decide

theorem contacts_roundtrip (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (p : Fin (fullG fs).rows.size) (d h : Facing)
    (templates : List Frame) (es : List CanonicalEvent)
    (hT:∀ F∈templates,gramValid F=true) (H:predecessorsValid templates es=true)
    (hs:es.Pairwise (fun a b=>a.rank≤b.rank)) :
    (sortedEvents (framesVector fs) (base ((framesVector fs)[p]) d h) es).map forgetEvent =
      LongLock.contacts (fullG fs).rows es p.val d.val h.val := by
  let B:=base ((framesVector fs)[p]) d h
  let ts:=es.map (typedContact fs B)
  let rs:=es.map (rawContact fs p d h)
  have hr:ts.map eraseContact=rs:=by
    simp only [ts,rs,List.map_map]
    apply List.map_congr_left
    intro e _
    exact contact_eq fs hn p d h e
  change ((ts.map (typedOut (framesVector fs) ts)).mergeSort (fun a b=>a.rank≤b.rank)).map forgetEvent =
    rs.map (rawOut (fullG fs).rows rs)
  have Hsort : (ts.map (typedOut (framesVector fs) ts)).Pairwise (fun a b=>decide (a.rank≤b.rank)=true) := by
    unfold ts
    rw [List.pairwise_map,List.pairwise_map]
    exact hs.imp (by intro a b hh;simpa [typedOut,typedContact] using hh)
  rw [List.mergeSort_of_sorted Hsort,←hr]
  simp only [ts,List.map_map]
  apply List.map_congr_left
  intro e he
  simpa only [List.map_map,Function.comp_def] using out_roundtrip fs hg p d h templates es hT H e he

theorem sweep_short_roundtrip (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (p : Fin (fullG fs).rows.size) (d h : Facing) (k:Nat) {es:List Game.Event}
    (H:(fullG fs).sweep p.val d.val h.val k=some es) :
    (exactSweep (framesVector fs) p d h k).map forgetEvent=es := by
  have hk:k=1∨k=2:=by
    unfold fullG at H
    by_cases h1:k=1
    · exact Or.inl h1
    · by_cases h2:k=2
      · exact Or.inr h2
      · simp [h1,h2] at H
  rcases hk with rfl|rfl
  · rw [show (fullG fs).sweep p.val d.val h.val 1=some (LongLock.contacts (fullG fs).rows events1 p.val d.val h.val) from rfl] at H
    injection H with H
    subst es
    unfold exactSweep
    simp only [show (1:Nat)≤5 by decide,if_true,short1_list_exact]
    exact contacts_roundtrip fs hn hg p d h touched1 events1 touched1_valid predecessor1_valid events1_sorted
  · rw [show (fullG fs).sweep p.val d.val h.val 2=some (LongLock.contacts (fullG fs).rows events2 p.val d.val h.val) from rfl] at H
    injection H with H
    subst es
    unfold exactSweep
    simp only [show (2:Nat)≤5 by decide,if_true,short2_list_exact]
    exact contacts_roundtrip fs hn hg p d h touched2 events2 touched2_valid predecessor2_valid events2_sorted

end HyperbolicBugma.ActualInputStep
