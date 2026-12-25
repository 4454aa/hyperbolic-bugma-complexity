import PackedGoalFarClear
import PackedGoalRetreatChain
import FullAtlasStepLaws
namespace HyperbolicBugma.PackedGoalFarReady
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

theorem ray_ready_from_far {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {idx:Fin 18→Nat} {head:Fin 18→Fin 4}
    (Hi:∀ n:Fin 18,(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) (rayFrame n.val).c0)=some (idx n))
    (Hs:∀ n:Fin 17,step (fullG (packedAtlas G hI B)) (idx ⟨n.val,by omega⟩) (head ⟨n.val,by omega⟩).val=
      some (idx ⟨n.val+1,by omega⟩,(head ⟨n.val+1,by omega⟩).val))
    (Hw:WideAt (packedAtlas G hI B) (idx 16))
    {e eh v vh h a ah:Nat} {stocks:Nat→Stock} (hInv:∀ i,stocks i∈inventory)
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
    ∃ n,n≤25 ∧ Segments.Path (RawAction g)
      (make g.rows.size stock (idx 16) h a ah)
      (make g.rows.size stock (idx 1) (head 1).val (idx 2) (head 2).val) n ∧
      Carrier g (make g.rows.size stock (idx 1) (head 1).val (idx 2) (head 2).val)
        (idx 1) (head 1).val (idx 2) (head 2).val := by
  dsimp only
  intro C Hfree
  let fs:=packedAtlas G hI B
  let g:=fullG fs
  let t:=socketSite B .goal
  let T:=macroFrame t.1 (S.row t.2)
  let stock:=stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh
  have hT:=macro_valid t.1 (S.row t.2)
  have hN:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have hVld:∀ j<fs.size,frameValid fs[j]!:=fun j hj=>packed_frame_valid G hI B (by rw [getElem!_pos fs j hj]; exact Array.mem_toList.mpr (Array.getElem_mem hj))
  have hg:∀ j<fs.size,gramValid fs[j]! =true:=fun j hj=>(hVld j hj).1
  have ho:∀ j<fs.size,det fs[j]! =Phi.one:=fun j hj=>(hVld j hj).2.1
  have hL:=full_step_laws (by change 0<(packedAtlas G hI B).size;have :=Hw.1;omega : 0<fs.size) hN hg ho
  have hrec:∀ p d q td,step g p d=some (q,td)→step g q ((td+2)%4)=some (p,(d+2)%4):=
    fun _ _ _ _ H=>full_reciprocal_exact hN hg ho H
  have hS:WellStock stock:=stationary_well _ _ _ _ _ _ _
  have hev:e≠v:=index_distinct hT goal_local_checked.1 he hv
  have hG:=goal_stock G hFar hI B hInv he hv hev hes
  have Hclear:=ray16_clear (stocks:=stocks) (eh:=eh) (vh:=vh) G hFar hI B (Hi 16) he hv
  obtain ⟨b,bh,n,hn,HP,HC,HB⟩:=wide_orientation_transport Hw hN hg ho hL hS hG Hclear (head 16).isLt C Hfree
  have hs16:step g (idx 16) (head 16).val=some (idx 17,(head 17).val):=Hs 16
  have hh16:=Option.some.inj (HC.stepAhead.symm.trans hs16)
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj hh16
  let ix:Nat→Nat:=fun n=>idx ⟨n%18,by omega⟩
  let hd:Nat→Nat:=fun n=>(head ⟨n%18,by omega⟩).val
  have hiB:(∀ n:Fin 18,idx n<g.rows.size):=by
    intro n;rw [full_rows,atlas_row_size];exact (indexed_center (Hi n)).1
  have hremote:∀ n:Fin 18,idx n≠e∧idx n≠v:=fun n=>
    ⟨index_distinct hT (ray_remote n).1 (Hi n) he,index_distinct hT (ray_remote n).2 (Hi n) hv⟩
  have hstk:∀ n:Fin 18,stock (idx n)=none:=by
    intro n
    have hf:Future (rayFrame n.val).c0:=(ray_local_checked n).2.1
    have Hsmall:Future (rayFrame n.val).c0 ∧ closeSq (2^77) unitK (rayFrame n.val).c0:=
      ⟨hf,close_mono unitK_future hf (by decide) (by decide : (2^44:Int)≤2^77) (ray_local_checked n).2.2⟩
    have ho:=goal_index_no_owner G hFar hI B Hsmall (Hi n)
    simp [stock,stationary,ho,goalStock,(hremote n).1,(hremote n).2]
  have hdis:∀ i j:Fin 18,i≠j→idx i≠idx j:=by
    intro i j h
    exact index_distinct hT (fun h'=>h (ray_distinct i j h')) (Hi i) (Hi j)
  have hiB':∀ i<18,ix i<g.rows.size:=fun i hi=>hiB _
  have hh':∀ i<18,hd i<4:=fun i hi=>(head ⟨i%18,by omega⟩).isLt
  have hstock':∀ i<18,stock (ix i)=none ∧ ix i≠e∧ix i≠v:=fun i hi=>⟨hstk _,hremote _⟩
  have hdis':∀ i j,i<18→j<18→i≠j→ix i≠ix j:=by
    intro i j hi hj hh
    apply hdis
    intro H
    apply hh
    simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val H
  have hstep':∀ i<17,step g (ix i) (hd i)=some (ix (i+1),hd (i+1)):=by
    intro i hi
    have hi':i<18:=by omega
    have hj':i+1<18:=by omega
    simpa only [ix,hd,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] using Hs ⟨i,hi⟩
  obtain ⟨Q,CQ⟩:=retreat_chain hrec hG hiB' hh' hstock' hdis' hstep' 15 (by decide) HC
  exact ⟨n+15,by omega,path_append HP Q,CQ⟩

end HyperbolicBugma.PackedGoalFarReady
