import PackedGoalSteps
import PackedGoalPresence
import AtlasBallSteps
namespace HyperbolicBugma.PackedGoalActualFast
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.HaloTransport
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts HyperbolicBugma.RayPaths
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.StraightFrames
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalPlacement HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.HubPacking HyperbolicBugma.GadgetSource HyperbolicBugma.PriorityAtlas
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000


open HyperbolicBugma.PackedGoalSteps HyperbolicBugma.PackedGoalPresence HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FermiStrongGridHorizontal
open HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.SweepBound HyperbolicBugma.HaloFrameAtlas

theorem goal_local_valid :
    frameValid goalEnemyFrame ∧ frameValid goalSupportFrame ∧ frameValid goalAttackFrame := by
  unfold frameValid
  native_decide

theorem goal_actual_generic {fs:Array Frame} {T:Frame}
    (hT:frameValid T) (hvalid:∀ H∈fs.toList,frameValid H)
    (hnodup:(fs.toList.map Frame.c0).Nodup)
    (heM:shift T goalEnemyFrame.c0∈fs.toList.map Frame.c0)
    (hvM:shift T goalSupportFrame.c0∈fs.toList.map Frame.c0)
    (haM:shift T goalAttackFrame.c0∈fs.toList.map Frame.c0)
    (hAbsent:∀ q∈supportOthers,shift T q∉fs.toList.map Frame.c0) :
    ∃ e v a eh vh ad ed,
      (fromFrames fs).index.get? (shift T goalEnemyFrame.c0)=some e ∧
      (fromFrames fs).index.get? (shift T goalSupportFrame.c0)=some v ∧
      (fromFrames fs).index.get? (shift T goalAttackFrame.c0)=some a ∧
      e≠v ∧
      step (fullG fs) e eh=some (v,vh) ∧
      step (fullG fs) a ad=some (e,ed) ∧
      ∀ d q td,step (fullG fs) v d=some (q,td)→q=e := by
  obtain ⟨e,he⟩:=center_index_exists heM
  obtain ⟨v,hv⟩:=center_index_exists hvM
  obtain ⟨a,ha⟩:=center_index_exists haM
  change (fromFrames fs).index.get? (shift T goalEnemyFrame.c0)=some e at he
  change (fromFrames fs).index.get? (shift T goalSupportFrame.c0)=some v at hv
  change (fromFrames fs).index.get? (shift T goalAttackFrame.c0)=some a at ha
  have E:=indexed_center he
  have V:=indexed_center hv
  have A:=indexed_center ha
  have hne:e≠v:=by
    intro h
    subst v
    exact goal_local_checked.1 ((by have H:=congrArg (inverseShift T) (E.2.1.symm.trans V.2.1); simpa only [inverseShift_shift_general _ _ hT.1] using H))
  have hv':(fromFrames fs).index.get? (nextFrame (compose T goalEnemyFrame) (1:Fin 4).val).c0=some v:=by
    rw [nextFrame_shift]
    change (fromFrames fs).index.get? (shift T (nextFrame goalEnemyFrame 1).c0)=some v
    rw [goal_local_checked.2.1]
    exact hv
  obtain ⟨eh,vh,hs⟩:=step_between (compose_valid hT goal_local_valid.1) he hv' hvalid
  have he':(fromFrames fs).index.get? (nextFrame (compose T goalAttackFrame) (2:Fin 4).val).c0=some e:=by
    rw [nextFrame_shift]
    change (fromFrames fs).index.get? (shift T (nextFrame goalAttackFrame 2).c0)=some e
    rw [goal_local_checked.2.2.2.1]
    exact he
  obtain ⟨ad,ed,ha'⟩:=step_between (compose_valid hT goal_local_valid.2.2) ha he' hvalid
  refine ⟨e,v,a,eh,vh,ad,ed,he,hv,ha,hne,hs,ha',?_⟩
  intro d q td hd
  have hget:∀ z<fs.size,frameValid fs[z]!:=
    fun z hz=>hvalid _ (by rw [getElem!_pos fs z hz]; exact Array.mem_toList.mpr (Array.getElem_mem hz))
  obtain ⟨i,hq⟩:=neighbor_of_chart (fun z hz=>(hget z hz).1)
    (fun z hz=>(hget z hz).2.1) hT.1 hT.2.1 goal_local_valid.2.1.1 goal_local_valid.2.1.2.1
    V.2.1 ((full_step fs v d).symm.trans hd)
  have Q: q<fs.size:=(full_step_semantics hd).2.2.1
  have hmem:fs[q]!.c0∈fs.toList.map Frame.c0:=List.mem_map.mpr ⟨fs[q]!,by rw [getElem!_pos fs q Q];exact Array.mem_toList.mpr (Array.getElem_mem Q),rfl⟩
  by_cases hn:(nextFrame goalSupportFrame i.val).c0=goalEnemyFrame.c0
  · apply array_center_inj hnodup Q E.1
    rw [hq,hn,E.2.1]
  · have hh:(nextFrame goalSupportFrame i.val).c0∈supportOthers:=by
      apply List.mem_filter.mpr
      refine ⟨?_,by simpa using hn⟩
      rw [←neighbor_index goalSupportFrame i]
      rw [getElem!_pos _ _ (by simpa [neighborsOf] using i.isLt)]; exact List.getElem_mem _
    exact False.elim (hAbsent _ hh (by rw [←hq];exact hmem))


theorem goal_actual {S : GridScale} (G : GridFamily S)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} (hp : p∈sites hI B) (hr : siteRole hI B p=.plain)
    (hi : (1:Fin 4)∈activeSides hI B p)
    (heta : ∀ i∈activeSides hI B p,i=(1:Fin 4)) :
    let fs:=packedAtlas G hI B
    let T:=macroFrame p.1 (S.row p.2)
    ∃ e v a eh vh ad ed,
      (fromFrames fs).index.get? (shift T goalEnemyFrame.c0)=some e ∧
      (fromFrames fs).index.get? (shift T goalSupportFrame.c0)=some v ∧
      (fromFrames fs).index.get? (shift T goalAttackFrame.c0)=some a ∧
      e≠v ∧
      step (fullG fs) e eh=some (v,vh) ∧
      step (fullG fs) a ad=some (e,ed) ∧
      ∀ d q td,step (fullG fs) v d=some (q,td)→q=e := by
  apply goal_actual_generic (macro_valid p.1 (S.row p.2)) (fun _ H=>packed_frame_valid G hI B H)
    (priority_nodup (native_base_nodup S hI B))
  · exact goal_ball_present G hI B hp hr hi goal_local_checked.2.2.2.2.1
  · exact goal_ball_present G hI B hp hr hi goal_local_checked.2.2.2.2.2.1
  · exact goal_ball_present G hI B hp hr hi goal_local_checked.2.2.2.2.2.2
  · exact fun q hq=>support_others_absent G hI B hr heta hq

end HyperbolicBugma.PackedGoalActualFast
