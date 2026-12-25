import CanonicalGaugeSweepBase
import ActualInputSweep
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.Periodic
open HyperbolicBugma.GramInverse HyperbolicBugma.GaugeManeuverChart HyperbolicBugma.PushFrame
open HyperbolicBugma.BaseAlgebra HyperbolicBugma.ActualInputStep
open HyperbolicBugma.FullGeometry HyperbolicBugma.FullGeometryShortExact HyperbolicBugma.SweepFrame
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem raw_out_gauge {fs ts:Array Frame} (H:SameCenters fs ts)
    (p:Fin (fullG fs).rows.size) (d h:Facing)
    (templates:List Frame) (es:List CanonicalEvent)
    (hT:∀ F∈templates,gramValid F=true) (hP:predecessorsValid templates es=true)
    (e:CanonicalEvent) (he:e∈es) :
    let B:=base (framesVector fs)[p] d h
    let t:=typedContact fs B e
    let cs:=es.map (typedContact fs B)
    rawOut (fullG ts).rows (cs.map eraseContact) (eraseContact t) =
      mapEvent id (offset fs ts) (rawOut (fullG fs).rows (cs.map eraseContact) (eraseContact t)) := by
  dsimp only
  let B:=base (framesVector fs)[p] d h
  have hp:p.val<fs.size:=by simpa [full_rows,atlas_row_size] using p.isLt
  have hB:gramValid B=true:=baseGram _ _ _ (by rw [framesVector_get];exact H.sourceGram _ hp)
  change rawOut (fullG ts).rows ((es.map (typedContact fs B)).map eraseContact) (eraseContact (typedContact fs B e)) =
    mapEvent id (offset fs ts) (rawOut (fullG fs).rows ((es.map (typedContact fs B)).map eraseContact) (eraseContact (typedContact fs B e)))
  unfold rawOut mapEvent
  rw [raw_pred_list,typed_pred_list fs B hB]
  simp only [typedContact,eraseContact]
  cases hq:findIndex (framesVector fs) (shift B e.center) with
  | none=>rfl
  | some q=>
    simp only [Option.map,bind,Option.bind,Pure.pure,id_eq]
    by_cases hc:(e.start || decide (e.rankEnd≤e.rank))=true
    · simp [hc]
    · have hc':(e.start || decide (e.rankEnd≤e.rank))=false:=Bool.eq_false_iff.mpr hc
      simp only [hc',Bool.false_eq_true,if_false]
      cases hz:es.filter (canonicalPred e) with
      | nil=>rfl
      | cons z zs=>
        cases zs with
        | cons z' zs=>rfl
        | nil=>
          simp only [List.map_cons,List.map_nil,typedContact,eraseContact]
          obtain ⟨a,ha⟩:=predecessor_global fs H.sourceGram p d h q templates es hT hP e z he hc' hz hq
          have hqr:q.val<fs.size:=by simpa [full_rows,atlas_row_size] using q.isLt
          have hqt:q.val<ts.size:=by simpa [←H.size] using hqr
          have Hrow1:(fullG fs).rows[q.val]!.adjacent=neighborsOf fs[q.val]!:=HyperbolicBugma.GlobalTransport.row_neighbors_eq fs q.val hqr
          have Hrow2:(fullG ts).rows[q.val]!.adjacent=neighborsOf ts[q.val]!:=HyperbolicBugma.GlobalTransport.row_neighbors_eq ts q.val hqt
          have ha':(neighborsOf fs[q.val]!).findIdx? (fun c=>c==shift B z.center)=some a:=ha
          have hb:=predecessor_port_gauge H hqr ha'
          rw [Hrow1,Hrow2,ha',hb]
          simp [HyperbolicBugma.PushFrame.heading]
          omega

theorem contacts_gauge {fs ts:Array Frame} (H:SameCenters fs ts)
    (p:Fin (fullG fs).rows.size) (d h:Facing) (templates:List Frame) (es:List CanonicalEvent)
    (hT:∀ F∈templates,gramValid F=true) (hP:predecessorsValid templates es=true) :
    LongLock.contacts (fullG ts).rows es p.val (HyperbolicBugma.PushFrame.heading (offset fs ts) p.val d.val) (HyperbolicBugma.PushFrame.heading (offset fs ts) p.val h.val)=
      (LongLock.contacts (fullG fs).rows es p.val d.val h.val).map (mapEvent id (offset fs ts)) := by
  let B:=base (framesVector fs)[p] d h
  let cs:=es.map (typedContact fs B)
  have hp:p.val<fs.size:=by simpa [full_rows,atlas_row_size] using p.isLt
  let r' := fun e : CanonicalEvent =>
      let c:=baseTransform (fullG ts).rows[p.val]! (HyperbolicBugma.PushFrame.heading (offset fs ts) p.val d.val) (HyperbolicBugma.PushFrame.heading (offset fs ts) p.val h.val) e.center
      (⟨e,c,centerIndex (fullG ts).rows c⟩ : Contact)
  let r:=rawContact fs p d h
  have hr1:es.map r'=es.map r:=by
    apply List.map_congr_left
    intro e _
    exact raw_contact_gauge H hp d.isLt h.isLt e
  have hr2:cs.map eraseContact=es.map r:=by
    simp only [cs,List.map_map]
    apply List.map_congr_left
    intro e _
    exact contact_eq fs H.uniqueSource p d h e
  change (es.map r').map (rawOut (fullG ts).rows (es.map r')) =
    ((es.map r).map (rawOut (fullG fs).rows (es.map r))).map (mapEvent id (offset fs ts))
  rw [hr1,←hr2]
  simp only [cs,List.map_map]
  apply List.map_congr_left
  intro e he
  simpa only [List.map_map,Function.comp_def] using raw_out_gauge H p d h templates es hT hP e he

theorem sweep_gauge {fs ts:Array Frame} (H:SameCenters fs ts)
    {p d h k : Nat} (hp:p<fs.size) (hd:d<4) (hh:h<4) :
    (fullG ts).sweep p (HyperbolicBugma.PushFrame.heading (offset fs ts) p d) (HyperbolicBugma.PushFrame.heading (offset fs ts) p h) k =
        ((fullG fs).sweep p d h k).map (List.map (mapEvent id (offset fs ts))) := by
  have hp':p<(fullG fs).rows.size:=by simpa [full_rows,atlas_row_size] using hp
  by_cases hk:k=1
  · subst k
    exact congrArg some (contacts_gauge H ⟨p,hp'⟩ ⟨d,hd⟩ ⟨h,hh⟩ touched1 events1 touched1_valid predecessor1_valid)
  · by_cases hk2:k=2
    · subst k
      exact congrArg some (contacts_gauge H ⟨p,hp'⟩ ⟨d,hd⟩ ⟨h,hh⟩ touched2 events2 touched2_valid predecessor2_valid)
    · simp [fullG,hk,hk2]

end HyperbolicBugma.CanonicalGaugeGeometry
