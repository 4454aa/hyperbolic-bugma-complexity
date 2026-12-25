import PackedAtCenterPrefix
namespace HyperbolicBugma.PackedAtCenterEnter
open HyperbolicBugma.Physical HyperbolicBugma.Game HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.PackedLockRegions HyperbolicBugma.StripStockCore
open HyperbolicBugma.LongLock HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.HaloTransport HyperbolicBugma.StockBoardCore HyperbolicBugma.BoardTransport
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.MetricDiscretization HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.SampleMargins HyperbolicBugma.WideRouteLift HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.FermiGridSides
open HyperbolicBugma.LockedInventory HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas HyperbolicBugma.GramInverse
open HyperbolicBugma.FullAtlasStepLaws HyperbolicBugma.CarrierActions HyperbolicBugma.Segments
open HyperbolicBugma.LocalGeometry HyperbolicBugma.ActualRouteFrames HyperbolicBugma.PackedAtCenterTransport
open HyperbolicBugma.PackedPrefixStraight HyperbolicBugma.PackedPrefixPose HyperbolicBugma.PackedPrefixPath
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.CompleteCutArms HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedSiteOrientation HyperbolicBugma.StraightCarrierLift HyperbolicBugma.StraightCarrierBackward
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.WideOrientationLift HyperbolicBugma.CarrierProjection
open HyperbolicBugma.PackedWideRouteData HyperbolicBugma.PackedWideAt HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.Periodic HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.GaugeManeuverSweep
set_option maxHeartbeats 250000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas lockFamily

theorem prefix_length_long : ∀ lock:Bool,∀ i:Fin 4,17<(cutPrefix lock i).length :=by native_decide

theorem wide_step_exists {fs:Array Frame} {p h:Nat} (hw:WideAt fs p)
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ i<fs.size,gramValid fs[i]! =true)
    (hd:∀ i<fs.size,det fs[i]! =Phi.one) (hh:h<4):
    ∃ q j,step (fullG fs) p h=some (q,j):=by
  obtain ⟨q,j,H⟩:=wide_move hw hn hg hd hh (show 0<4 by decide)
  obtain ⟨a,ah,_,_,ha,_⟩:=pose_initial_steps H
  exact ⟨a,ah,ha⟩

open HyperbolicBugma.PackedAtCenterPrefix
theorem prefix_enter {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {P:Point} (hP:P∈sites hI B) {lock:Bool} (hr:siteRole hI B P=roleOf lock) (i:Fin 4) (hng:P≠socketSite B .goal)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ k,stocks k∈inventory)
    (Hwell:WellStock (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh))
    (Hgoal:StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    {s:State}
    (H:AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s
      (shift (macroFrame P.1 (S.row P.2)) (cutCell lock i))):
    ∃ t n p,∃ k:Fin 4,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t
      (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock i 16).c0)∧
      Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n ∧
      (fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock i 16).c0)=some p∧
      poseFrame (packedAtlas G hI B) p (compose (macroFrame P.1 (S.row P.2)) (outwardFrame lock i 16)) k ∧
      t.cells[t.player]!.h=(k.val+2)%4:=by
  let fs:=packedAtlas G hI B
  let L:=(lockFamily G hFar hI B).layout
  let st:=stationary L Stock.entities stocks e eh v vh
  let T:=macroFrame P.1 (S.row P.2)
  let N:=(cutPrefix lock i).length
  have hL:17<N:=prefix_length_long lock i
  let a:Fin N:=⟨16,by omega⟩
  let b:Fin N:=⟨N-1,by omega⟩
  obtain ⟨ix,hd,Hix,Hpose,Hstep,Hstraight⟩:=packed_prefix_straight_family G hFar hI B hP hr i Hw (eh:=eh) (vh:=vh) he hv
  have Hpath:ClearStraight fs st e v (ix a,(hd a).val) (ix b,(hd b).val) (N-1-16):=by
    have Hpath:=Hstraight 16 (N-1-16) (by omega) (by change 16+(N-1-16)<N;omega)
    have Hf:(⟨16+(N-1-16),by omega⟩:Fin N)=b:=Fin.ext (by change 16+(N-1-16)=N-1;omega)
    rw [Hf] at Hpath;exact Hpath
  have hbidx:(fromFrames fs).index.get? (shift T (cutCell lock i))=some (ix b):=by rw [←prefix_end_center];exact Hix b
  obtain ⟨p,h,c,ch,rfl,hp,C,Hfree,Hfree'⟩:=make_at H
  have hpb:p=ix b:=Option.some.inj (hp.symm.trans hbidx)
  subst p
  obtain ⟨hn,hg,hdv,HL⟩:=packed_valid_laws G hI B (by have :=(indexed_center (Hix b)).1;omega)
  obtain ⟨q,hq,hqc,Hwide⟩:=prefix_outer_end_wide G hI B hP hr i
  have hqb:q=ix b:=array_center_inj hn hq (indexed_center (Hix b)).1 (hqc.trans (indexed_center (Hix b)).2.1.symm)
  subst q
  have hmem:cutCell lock i∈(G.device P.2 lock).arms i:=route_head_mem ((G.device P.2 lock).route i)
  have Hclear:=@arm_orientation_clear S G hFar I w hI B P hP hng lock hr i (cutCell lock i) hmem stocks Hw (ix b) e eh v vh hbidx he hv
  obtain ⟨r,rh,m,Hm,Hturn,Hcar,Hr,Hr'⟩:=wide_orientation_transport Hwide hn hg hdv HL Hwell Hgoal Hclear (k:=((hd b).val+2)%4) (by omega) C ⟨Hfree,Hfree'⟩
  have Hrev:=straight_reverse HL Hpath
  have Hlast:step (fullG fs) (ix ⟨15,by omega⟩) (hd ⟨15,by omega⟩).val=some (ix a,(hd a).val):=Hstep 15 (by omega)
  have Hback:=reciprocal_heading HL (hd ⟨15,by omega⟩).isLt Hlast
  have Hend:∃ q j,step (fullG fs) (ix a) (((hd a).val+2)%4)=some (q,j):=⟨_,_,Hback⟩
  obtain ⟨d,dh,Htravel,HendCar,Hd,Hd'⟩:=straight_route_lift hg hdv HL Hwell Hgoal Hrev Hend Hcar ⟨Hr,Hr'⟩
  let t:=make (fullG fs).rows.size st (ix a) (((hd a).val+2)%4) d dh
  have HC:Carrier (fullG fs) t (ix a) (((hd a).val+2)%4) d dh:=HendCar
  have hheading:t.cells[t.player]!.h=((hd a).val+2)%4:=by
    rw [HC.player,HC.hero]
  exact ⟨t,m+(N-1-16),ix a,hd a,⟨ix a,_,d,dh,rfl,Hix a,HendCar,Hd,Hd'⟩,path_append Hturn Htravel,Hix a,Hpose a,hheading⟩

end HyperbolicBugma.PackedAtCenterEnter
