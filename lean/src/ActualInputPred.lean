import ActualInputContacts
namespace HyperbolicBugma.ActualInputStep
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedEvents HyperbolicBugma.BaseAlgebra
open HyperbolicBugma.FullGeometryShortExact
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem predecessor_exists (templates : List Frame) (es : List CanonicalEvent)
    (H:predecessorsValid templates es=true) (e z : CanonicalEvent)
    (he:e∈es) (hc:(e.start || decide (e.rankEnd≤e.rank))=false)
    (hz:es.filter (canonicalPred e)=[z]) :
    ∃ F∈templates,F.c0=e.center ∧ z.center∈neighborsOf F := by
  have H':=List.all_eq_true.mp H e he
  change (if (e.start || decide (e.rankEnd≤e.rank)) then true else
      match es.filter (canonicalPred e) with
      | [p]=>templates.any (fun F=> F.c0==e.center && (neighborsOf F).contains p.center)
      | _=>true)=true at H'
  rw [hc,hz] at H'
  simp only [Bool.false_eq_true,if_false,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_eq_mem] at H'
  simpa using H'

theorem predecessor_global (fs : Array Frame) (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (p : Fin (fullG fs).rows.size) (d h : Facing) (q : Fin (fullG fs).rows.size)
    (templates : List Frame) (es : List CanonicalEvent)
    (hT:∀ F∈templates,gramValid F=true) (H:predecessorsValid templates es=true)
    (e z : CanonicalEvent) (he:e∈es) (hc:(e.start || decide (e.rankEnd≤e.rank))=false)
    (hz:es.filter (canonicalPred e)=[z])
    (hq:findIndex (framesVector fs) (shift (base (framesVector fs)[p] d h) e.center)=some q) :
    ∃ a, (neighborsOf fs[q.val]!).findIdx? (fun v=>v==shift (base (framesVector fs)[p] d h) z.center)=some a := by
  obtain ⟨F,hF,hcenter,hne⟩:=predecessor_exists templates es H e z he hc hz
  have hh:=findIndex_sound fs _ hq
  have hm:=frames_adjacent fs hg p d h q F z.center (hT F hF) (by rw [hcenter,hh.2]) hne
  cases hfind:(neighborsOf fs[q.val]!).findIdx? (fun v=>v==shift (base (framesVector fs)[p] d h) z.center) with
  | none =>
    have Hn:=List.findIdx?_eq_none_iff.mp hfind _ hm
    simp at Hn
  | some a=>exact ⟨a,rfl⟩
end HyperbolicBugma.ActualInputStep
