import PackedAtCenterTransport
namespace HyperbolicBugma.PackedAtCenterPrefix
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

theorem prefix_exit {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {P:Point} (hP:P∈sites hI B) {lock:Bool} (hr:siteRole hI B P=roleOf lock) (i:Fin 4)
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
      (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock i 16).c0))
    (Haxis:∀ p h:Nat,∀ k:Fin 4,
      (fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame P.1 (S.row P.2)) (prefixFrame lock i 16).c0)=some p→
      poseFrame (packedAtlas G hI B) p (compose (macroFrame P.1 (S.row P.2)) (outwardFrame lock i 16)) k→
      s.cells[s.player]!.h=h→h=k.val∨h=(k.val+2)%4):
    ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t
      (shift (macroFrame P.1 (S.row P.2)) (cutCell lock i))∧
      Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n:=by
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
  obtain ⟨p,h,c,ch,hstate,hp,C,Hfree,Hfree'⟩:=make_at H
  have hpa:p=ix a:=Option.some.inj (hp.symm.trans (Hix a))
  subst p
  have hh:s.cells[s.player]!.h=h:=by rw [C.player,C.hero]
  have Hcases:=Haxis (ix a) h (hd a) (Hix a) (Hpose a) hh
  subst s
  obtain ⟨hn,hg,hdv,HL⟩:=packed_valid_laws G hI B (by have :=(indexed_center (Hix a)).1;omega)
  obtain ⟨q,hq,hqc,Hwide⟩:=prefix_outer_end_wide G hI B hP hr i
  have hqb:q=ix b:=array_center_inj hn hq (indexed_center (Hix b)).1 (hqc.trans (indexed_center (Hix b)).2.1.symm)
  subst q
  have Hend:=wide_step_exists Hwide hn hg hdv (hd b).isLt
  have hbidx:(fromFrames fs).index.get? (shift T (cutCell lock i))=some (ix b):=by rw [←prefix_end_center];exact Hix b
  rcases Hcases with h|h
  · subst h
    obtain ⟨r,rh,Htravel,Hcar,Hr,Hr'⟩:=straight_route_lift hg hdv HL Hwell Hgoal Hpath Hend C ⟨Hfree,Hfree'⟩
    exact ⟨_,_,⟨ix b,(hd b).val,r,rh,rfl,hbidx,Hcar,Hr,Hr'⟩,Htravel⟩
  · subst h
    obtain ⟨r,rh,Htravel,Hcar,Hr,Hr'⟩:=straight_backward_lift hg hdv HL Hwell Hgoal Hpath C ⟨Hfree,Hfree'⟩
    exact ⟨_,_,⟨ix b,((hd b).val+2)%4,r,rh,rfl,hbidx,Hcar,Hr,Hr'⟩,Htravel⟩

end HyperbolicBugma.PackedAtCenterPrefix
