import ActualInputPred
namespace HyperbolicBugma.ActualInputStep
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedEvents HyperbolicBugma.BaseAlgebra
open HyperbolicBugma.FullGeometryShortExact HyperbolicBugma.RestrictedGroup
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def typedOut {n : Nat} (vf : Vector Frame n) (cs : List (GlobalContact n))
    (t : GlobalContact n) : FullRules.Event n :=
  let op : Option Facing := do
    let q ← t.cell
    if t.e.start || t.e.rankEnd≤t.e.rank then none else
    match cs.filter (typedPred t) with
    | [p] => do
      let back ← (neighborsOf vf[q]).findIdx? (fun c=>c==p.globalCenter)
      return face (back+2)
    | _=>none
  ⟨t.cell,op,t.e.rank,t.e.rankEnd⟩

def rawOut (rows : Array Row) (cs : List Contact) (t : Contact) : Game.Event :=
  let op : Option Nat := do
    let q ← t.cell
    if t.e.start || t.e.rankEnd≤t.e.rank then none else
    match cs.filter (rawPred t) with
    | [p] => pure (((rows[q]!.adjacent.findIdx? (fun c=>c==p.center)).getD 0+2)%4)
    | _=>none
  ⟨t.cell,op,t.e.rank,t.e.rankEnd⟩

theorem raw_pred_list {n:Nat} (cs:List (GlobalContact n)) (t:GlobalContact n) :
    (cs.map eraseContact).filter (rawPred (eraseContact t))=
      (cs.filter (typedPred t)).map eraseContact := by
  rw [filter_map_eq]
  rfl

theorem out_roundtrip (fs : Array Frame) (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (p : Fin (fullG fs).rows.size) (d h : Facing)
    (templates : List Frame) (es : List CanonicalEvent)
    (hT:∀ F∈templates,gramValid F=true) (H:predecessorsValid templates es=true)
    (e : CanonicalEvent) (he:e∈es) :
    let B:=base (framesVector fs)[p] d h
    let t:=typedContact fs B e
    let cs:=es.map (typedContact fs B)
    forgetEvent (typedOut (framesVector fs) cs t)=rawOut (fullG fs).rows (cs.map eraseContact) (eraseContact t) := by
  dsimp only
  let B:=base (framesVector fs)[p] d h
  have hp:p.val<fs.size:=by simpa [full_rows,atlas_row_size] using p.isLt
  have hB:gramValid B=true:=baseGram _ _ _ (by rw [framesVector_get];exact hg _ hp)
  change forgetEvent (typedOut (framesVector fs) (es.map (typedContact fs B)) (typedContact fs B e)) =
    rawOut (fullG fs).rows ((es.map (typedContact fs B)).map eraseContact) (eraseContact (typedContact fs B e))
  unfold typedOut rawOut forgetEvent
  rw [raw_pred_list,typed_pred_list fs B hB]
  simp only [typedContact,eraseContact]
  cases hq:findIndex (framesVector fs) (shift B e.center) with
  | none => rfl
  | some q =>
    try simp only [Option.map_some,Option.bind_some]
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
          have hf:=predecessor_global fs hg p d h q templates es hT H e z he hc' hz hq
          obtain ⟨a,ha⟩:=hf
          have hqr:q.val<fs.size:=by simpa [full_rows,atlas_row_size] using q.isLt
          have Hrow:(fullG fs).rows[q.val]!.adjacent=neighborsOf fs[q.val]!:=by
            change (fromFrames fs).rows[q.val]!.adjacent=_
            exact HyperbolicBugma.GlobalTransport.row_neighbors_eq fs q.val hqr
          simp only [bind,Option.bind,Option.map,Pure.pure]
          rw [framesVector_get,Hrow]
          have ha' : (neighborsOf fs[q.val]!).findIdx? (fun c=>c==shift B z.center)=some a := ha
          rw [ha']
          rfl

end HyperbolicBugma.ActualInputStep
