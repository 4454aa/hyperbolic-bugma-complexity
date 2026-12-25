import PackedTransportDispatch
import PackedOpenCover
import PackedActiveTagContact
import PackedGoalGap
import PackedInitialRep
import FullAtlasStepLaws
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore HyperbolicBugma.RouteContraction
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.GlobalNoError HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore
open HyperbolicBugma.HaloTransport HyperbolicBugma.BoardTransport HyperbolicBugma.CarrierActions
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.LocalGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.SafeUntilGoal
open HyperbolicBugma.PackedLabels HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.PackedTagGeometry HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.GlobalGeometry HyperbolicBugma.PackedOpenCover
open HyperbolicBugma.PackedActiveTagContact HyperbolicBugma.PackedGoalGap HyperbolicBugma.PackedGoalLocal
open HyperbolicBugma.PackedTransportDispatch HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedOpenClassification
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.PackedGridPlan HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.FermiStrip HyperbolicBugma.FermiFieldOrder HyperbolicBugma.LorentzCone
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas HyperbolicBugma.FullAtlasStepLaws
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.ActualCenterRoute HyperbolicBugma.PackedStartPose
open HyperbolicBugma.LockedInventory HyperbolicBugma.StripRoutes HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedNoncutNoTags
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily fullG labelRecords

theorem record_has_node {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w) {q:Nat} (hq:q<(packedAtlas G hI B).size)
    {z:Node} (H:((packedAtlas G hI B)[q]!.c0,z)∈labelRecords G hI B):
    ∀ nh,∃ z',nodeAt G hI B q nh=some z':=by
  intro nh
  unfold nodeAt
  rw [if_pos hq]
  have hfind:((labelRecords G hI B).find? (fun t=>t.1==(packedAtlas G hI B)[q]!.c0)).isSome=true:=by
    apply List.find?_isSome.mpr
    exact ⟨_,H,by simp⟩
  obtain ⟨z',hz'⟩:=Option.isSome_iff_exists.mp hfind
  exact ⟨z'.2,by rw [hz'];rfl⟩

/-- The geometry proves every untagged next cell must be on one of the
    three verified native portal/gap contacts, not an arbitrary room. -/
theorem dispatch_classified {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat}
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:∀ stocks,(∀ i,stocks i∈inventory)→StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (Hboundary:∀ s c d q td p lock k,
      NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c→
      c.pos≠loc B .goal→d<4→
      step (fullG (packedAtlas G hI B)) s.player ((s.cells[s.player]!.h+d)%4)=some (q,td)→
      p∈sites hI B→siteRole hI B p=roleOf lock→activeR19 lock k=true→
      (packedAtlas G hI B)[q]!.c0=(queryChart S p).pt (sourceFrames lock)[k]!.c0→
      ActiveBoundary S hI B p lock (packedAtlas G hI B)[s.player]!.c0 c.pos (sourceFrames lock)[k]!.c0→
      LocalUntil B (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout
        (nodeAt G hI B) e eh v vh s c d):
    DispatchUntil B (fullG (packedAtlas G hI B)) (cut (nodeAt G hI B))
       (NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh):=by
  let fs:=packedAtlas G hI B
  have Hnd:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas; exact priority_nodup (native_base_nodup S hI B)
  have hvalid:∀ i<fs.size,frameValid fs[i]!:=by
    intro i hi;apply packed_frame_valid G hI B
    rw [getElem!_pos fs i hi];exact Array.mem_toList.mpr (Array.getElem_mem hi)
  have Hg:∀ i<fs.size,gramValid fs[i]! =true:=fun i hi=>(hvalid i hi).1
  have Ho:∀ i<fs.size,det fs[i]! =Phi.one:=fun i hi=>(hvalid i hi).2.1
  apply dispatch_until_of_cases B (packed_layout_size G hFar hI B) Hgoal
  intro s c d Hrep Hno hd
  have Hnode:nodeAt G hI B s.player s.cells[s.player]!.h=some c.pos:=by
    obtain ⟨_,p,h,a,ah,Hn,_,C,_,_⟩:=Hrep
    rw [C.player,C.hero]
    exact Hn
  obtain ⟨hs,Htag⟩:=nodeAt_record G hI B Hnode
  have hpos:s.player<fs.size:=hs
  have Laws:=full_step_laws (by omega :0<fs.size) Hnd Hg Ho
  have HgoalClear:∀ j,InBall fs s.player j→j≠e∧j≠v:=fun j Hj=>non_goal_ball G hI B Hnode Hno Hj he hv
  rcases Hstep:step (fullG fs) s.player ((s.cells[s.player]!.h+d)%4) with _|⟨q,td⟩
  · exact .blocked Hstep
  have hq: q<fs.size:=(full_step_semantics Hstep).2.2.1
  have hf:fs[q]!∈fs.toList:=by rw [getElem!_pos fs q hq];exact Array.mem_toList.mpr (Array.getElem_mem hq)
  rcases tagged_or_native_active G hI B hf with ⟨z,hz⟩|⟨p,hp,lock,hr,k,hk,hqeq⟩
  · apply tagged_transport_case G hFar hI B Hrep Hg Ho Laws HgoalClear
    intro j jh Hj nh
    rw [Hstep] at Hj
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj Hj.symm)
    exact record_has_node G hI B hq hz nh
  · have Hedge:originalEdge fs[s.player]!.c0 fs[q]!.c0:=by
      rw [(full_step_semantics Hstep).2.2.2.2.2]
      exact frame_neighbor_edge fs[s.player]! (hvalid s.player hs) ⟨_,by omega⟩
    have Hedge':originalEdge fs[s.player]!.c0 (shift (macroFrame p.1 (S.row p.2)) (sourceFrames lock)[k]!.c0):=by
      rw [hqeq] at Hedge
      exact Hedge
    have Hab:=exterior_active_contact G hFar hI B hr hk Htag Hedge'
    exact Hboundary s c d q td p lock k Hrep Hno hd Hstep hp hr hk hqeq Hab
#print axioms dispatch_classified
end HyperbolicBugma.PackedReduction
