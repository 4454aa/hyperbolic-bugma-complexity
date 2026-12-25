import PackedGoalRayActual
import PackedGoalLookup
namespace HyperbolicBugma.PackedGoalRayFinish
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.HaloTransport
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts HyperbolicBugma.RayPaths
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualRouteFrames HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalActualFast HyperbolicBugma.PackedGoalSteps
open HyperbolicBugma.PackedGoalPresence HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.HubPacking HyperbolicBugma.GadgetSource HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.StraightFrames HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.GoalSiteFacts HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.PackedGoalRayPose
open HyperbolicBugma.PackedGoalStock HyperbolicBugma.PackedLockRegions HyperbolicBugma.StockBoardCore
open HyperbolicBugma.LockedInventory HyperbolicBugma.LongLock HyperbolicBugma.CarrierActions HyperbolicBugma.PackedGoalThreeActions
open HyperbolicBugma.FermiGridSources HyperbolicBugma.LorentzCone HyperbolicBugma.FermiFieldOrder
open HyperbolicBugma.Segments HyperbolicBugma.RealFirstCompose
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily
local instance (q:Vec) : Decidable (Future q) := by unfold Future;infer_instance
local instance (K:Int) (a b:Vec) : Decidable (closeSq K a b) := by unfold closeSq FermiFieldOrder.Le HyperbolicBugma.DistanceCoefficient.NN;infer_instance

theorem ray_small :
    (Future anchorFrame.c0 ∧ closeSq (2^77) unitK anchorFrame.c0)∧
    (Future terminalFrame.c0 ∧ closeSq (2^77) unitK terminalFrame.c0)∧
    (Future attachedFrame.c0 ∧ closeSq (2^77) unitK attachedFrame.c0):=by native_decide

def raySix : List Vec:=[goalAttackFrame.c0,anchorFrame.c0,terminalFrame.c0,attachedFrame.c0,goalEnemyFrame.c0,goalSupportFrame.c0]

theorem ray_six_nodup : raySix.Nodup:=by native_decide

theorem index_distinct {fs:Array Frame} {T:Frame} (hT:frameValid T)
    {u v:Vec} (huv:u≠v) {i j:Nat}
    (hi:(fromFrames fs).index.get? (shift T u)=some i)
    (hj:(fromFrames fs).index.get? (shift T v)=some j):i≠j:=by
  intro h
  subst j
  have H:=congrArg (inverseShift T) ((indexed_center hi).2.1.symm.trans (indexed_center hj).2.1)
  exact huv (by simpa only [HyperbolicBugma.SweepBound.inverseShift_shift_general _ _ hT.1] using H)

/-- A canonical goal-ray carrier on the exact packed board, with every other
    stationary heart stock arbitrary, has a three-action successful path. -/
theorem actual_ray_finish {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {r q p a e v rh qh h ah eh vh ed:Nat} {stocks:Nat→Stock}
    (hw:∀ i,stocks i∈inventory)
    (hR:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalAttackFrame.c0)=some r)
    (hQ:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) anchorFrame.c0)=some q)
    (hP:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) terminalFrame.c0)=some p)
    (hA:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) attachedFrame.c0)=some a)
    (hE:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hV:(fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (hr:step (fullG (packedAtlas G hI B)) r rh=some (q,qh))
    (hq:step (fullG (packedAtlas G hI B)) q qh=some (p,h))
    (he:step (fullG (packedAtlas G hI B)) r ((rh+2)%4)=some (e,ed))
    (hs:step (fullG (packedAtlas G hI B)) e eh=some (v,vh)) :
    let g:=fullG (packedAtlas G hI B)
    let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh
    let s:=make g.rows.size stock p h a ah
    Carrier g s p h a ah→
    ∃ t,Segments.Path (RawAction g) s t 3 ∧ t.status=1 := by
  dsimp only
  intro C
  let fs:=packedAtlas G hI B
  let g:=fullG fs
  let T:=macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)
  let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh
  let s:=make g.rows.size stock p h a ah
  have hT:=macro_valid (socketSite B .goal).1 (S.row (socketSite B .goal).2)
  have D {u v:Vec} (hd:u≠v) {i j:Nat} (hi:(fromFrames fs).index.get? (shift T u)=some i) (hj:(fromFrames fs).index.get? (shift T v)=some j) : i≠j := index_distinct hT hd hi hj
  have hqp:q≠p:=D (by native_decide) hQ hP
  have hqa:q≠a:=D (by native_decide) hQ hA
  have hrp:r≠p:=D (by native_decide) hR hP
  have hrq:r≠q:=D (by native_decide) hR hQ
  have hra:r≠a:=D (by native_decide) hR hA
  have hpG:p≠e∧p≠v:=⟨D (by native_decide) hP hE,D (by native_decide) hP hV⟩
  have haG:a≠e∧a≠v:=⟨D (by native_decide) hA hE,D (by native_decide) hA hV⟩
  have hqG:q≠e∧q≠v:=⟨D (by native_decide) hQ hE,D (by native_decide) hQ hV⟩
  have hrG:r≠e∧r≠v:=⟨D (by native_decide) hR hE,D (by native_decide) hR hV⟩
  have hev:e≠v:=D (by native_decide) hE hV
  have hp0:stock p=none:=by
    simp [stock,stationary,goalStock,goal_index_no_owner G hFar hI B ray_small.2.1 hP,hpG.1,hpG.2]
  have ha0:stock a=none:=by
    simp [stock,stationary,goalStock,goal_index_no_owner G hFar hI B ray_small.2.2 hA,haG.1,haG.2]
  have hq0:stock q=none:=by
    simp [stock,stationary,goalStock,goal_index_no_owner G hFar hI B ray_small.1 hQ,hqG.1,hqG.2]
  have hr0:stock r=none:=by
    simp [stock,stationary,goalStock,goal_index_no_owner G hFar hI B goalSmall.2.2 hR,hrG.1,hrG.2]
  have Hgoal:=goal_stock G hFar hI B hw hE hV hev hs
  have Hsen:RemoteSettlement.Sentinel g s e eh v vh:=make_sentinel Hgoal hp0 ha0
  have hsize:g.rows.size=fs.size:=by rw [full_rows,atlas_row_size]
  have hqB:q<g.rows.size:=hsize.symm ▸ (indexed_center hQ).1
  have hrB:r<g.rows.size:=hsize.symm ▸ (indexed_center hR).1
  have hbq:s.cells[q]!.id=0:=by rw [read_make hqB];simp [stockCell,hqp,hqa,hq0];rfl
  have hbr:s.cells[r]!.id=0:=by rw [read_make hrB];simp [stockCell,hrp,hra,hr0];rfl
  have hVld:∀ j<fs.size,frameValid fs[j]!:=
    fun j hj=>packed_frame_valid G hI B (by rw [getElem!_pos fs j hj];exact Array.mem_toList.mpr (Array.getElem_mem hj))
  have hn:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas; exact priority_nodup (native_base_nodup S hI B)
  have rec:∀ p d q td,step g p d=some (q,td)→step g q ((td+2)%4)=some (p,(d+2)%4):=
    fun _ _ _ _ H=>full_reciprocal_exact hn (fun j hj=>(hVld j hj).1) (fun j hj=>(hVld j hj).2.1) H
  exact terminal_three_actions rec C Hsen hq hr he hbq hbr
    (by rwa [make_size]) (by rwa [make_size]) hqp hqa (full_step_semantics hq).2.1 hrp hrq hra
    (full_step_semantics hr).2.1 hpG haG hqG hrG

end HyperbolicBugma.PackedGoalRayFinish
