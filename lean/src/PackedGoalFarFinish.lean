import PackedGoalFarReady
namespace HyperbolicBugma.PackedGoalFarFinish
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
open HyperbolicBugma.LockedInventory HyperbolicBugma.LongLock HyperbolicBugma.CarrierActions
open HyperbolicBugma.FermiGridSources HyperbolicBugma.LorentzCone HyperbolicBugma.FermiFieldOrder
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.FermiAllCardinals HyperbolicBugma.FermiRayContinuation
open HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.WideOrientationLift HyperbolicBugma.FullBallManeuvers
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FieldMetric HyperbolicBugma.PackedWideAt HyperbolicBugma.FermiStrongGridHorizontal
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily
local instance (q:Vec) : Decidable (Future q) := by unfold Future;infer_instance
local instance (K:Int) (a b:Vec) : Decidable (closeSq K a b) := by unfold closeSq FermiFieldOrder.Le HyperbolicBugma.DistanceCoefficient.NN;infer_instance


open HyperbolicBugma.PackedGoalFarRay HyperbolicBugma.PackedGoalFarClear HyperbolicBugma.PackedGoalRayFinish
open HyperbolicBugma.PackedGoalRetreatChain HyperbolicBugma.FullAtlasStepLaws
open HyperbolicBugma.Segments HyperbolicBugma.RealFirstCompose HyperbolicBugma.BoardTransport


open HyperbolicBugma.PackedGoalFarReady
theorem far_to_win {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {idx:Fin 18→Nat} {head:Fin 18→Fin 4}
    (Hi:∀ n:Fin 18,(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) (rayFrame n.val).c0)=some (idx n))
    (Hs:∀ n:Fin 17,step (fullG (packedAtlas G hI B)) (idx ⟨n.val,by omega⟩) (head ⟨n.val,by omega⟩).val=
      some (idx ⟨n.val+1,by omega⟩,(head ⟨n.val+1,by omega⟩).val))
    (Hw:WideAt (packedAtlas G hI B) (idx 16))
    {r e eh v vh h a ah:Nat} {stocks:Nat→Stock} (hInv:∀ i,stocks i∈inventory)
    (hr:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalAttackFrame.c0)=some r)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (hes:step (fullG (packedAtlas G hI B)) e eh=some (v,vh)):
    let fs:=packedAtlas G hI B
    let g:=fullG fs
    let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh
    Carrier g (make g.rows.size stock (idx 16) h a ah) (idx 16) h a ah→
    (stock (idx 16)=none∧stock a=none)→
    ∃ u n,n≤28 ∧ Segments.Path (RawAction g)
      (make g.rows.size stock (idx 16) h a ah) u n ∧ u.status=1 := by
  dsimp only
  intro C Hfree
  let fs:=packedAtlas G hI B
  let g:=fullG fs
  let T:=macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)
  let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh
  have hT:=macro_valid (socketSite B .goal).1 (S.row (socketSite B .goal).2)
  have hN:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have hVld:∀ j<fs.size,frameValid fs[j]!:=fun j hj=>packed_frame_valid G hI B (by rw [getElem!_pos fs j hj];exact Array.mem_toList.mpr (Array.getElem_mem hj))
  have hL:=full_step_laws (by change 0<(packedAtlas G hI B).size;have :=Hw.1;omega : 0<fs.size) hN
    (fun j hj=>(hVld j hj).1) (fun j hj=>(hVld j hj).2.1)
  obtain ⟨n,hn,P,HC⟩:=ray_ready_from_far G hFar hI B Hi Hs Hw hInv he hv hes C Hfree
  have hQ:(fromFrames fs).index.get? (shift T anchorFrame.c0)=some (idx 0):=Hi 0
  have hP:(fromFrames fs).index.get? (shift T terminalFrame.c0)=some (idx 1):=Hi 1
  have hA:(fromFrames fs).index.get? (shift T attachedFrame.c0)=some (idx 2):=Hi 2
  obtain ⟨rh,qh,h',ah',ed,H1,H2,H3,H4⟩:=ray_poses_generic hT
    (fun _ H=>packed_frame_valid G hI B H) hr hQ hP hA he
  have H2':step g (idx 0) (head 0).val=some (idx 1,(head 1).val):=Hs 0
  have H3':step g (idx 1) (head 1).val=some (idx 2,(head 2).val):=Hs 1
  have hqh:qh.val=(head 0).val:=hL.injectPorts _ _ _ _ _ _ qh.isLt (head 0).isLt H2 H2'
  have hhh:h'.val=(head 1).val:=by rw [hqh,H2'] at H2;exact (Prod.mk.inj (Option.some.inj H2)).2.symm
  have hah:ah'.val=(head 2).val:=by rw [hhh,H3'] at H3;exact (Prod.mk.inj (Option.some.inj H3)).2.symm
  rw [hqh] at H1
  obtain ⟨u,Q,hu⟩:=actual_ray_finish G hFar hI B hInv hr hQ hP hA he hv H1 H2' H4 hes HC
  exact ⟨u,n+3,by omega,path_append P Q,hu⟩

end HyperbolicBugma.PackedGoalFarFinish
