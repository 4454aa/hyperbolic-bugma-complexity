import PackedSeedAlgorithm
import PackedInitialRep
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.HaloTransport
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiStrip HyperbolicBugma.FermiFieldOrder HyperbolicBugma.LorentzCone
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.GadgetSource HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.HubPacking
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.LongLock HyperbolicBugma.AtlasRegionRecords
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.StripStockCore
open HyperbolicBugma.StockBoardCore HyperbolicBugma.LockedInventory HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.CarrierActions HyperbolicBugma.PackedLabels
open HyperbolicBugma.PackedStartPose HyperbolicBugma.FullAtlasStepLaws HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.PriorityAtlas
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily fullG

theorem packed_seed_correct {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh p h a ah:Nat} {init:Game.State}
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (heStep:step (fullG (packedAtlas G hI B)) e eh=some (v,vh))
    (hp:(packedAtlas G hI B)[p]!.c0=(chartFrame S (socketSite B .start) terminalFrame).c0)
    (ha:(packedAtlas G hI B)[a]!.c0=(chartFrame S (socketSite B .start) attachedFrame).c0)
    (C:Carrier (fullG (packedAtlas G hI B)) init p h a ah)
    (HR:NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout
       (nodeAt G hI B) e eh v vh init (initialPhysical actualLongContract B)):
    seedFromFrames S (packedAtlas G hI B) B=some init:=by
  let fs:=packedAtlas G hI B
  have Hnd:(fs.toList.map Frame.c0).Nodup:=by
    unfold fs packedAtlas
    exact priority_nodup (native_base_nodup S hI B)
  have hvalid:∀ i<fs.size, frameValid fs[i]!:=by
    intro i hi; apply packed_frame_valid G hI B
    rw [getElem!_pos fs i hi];exact Array.mem_toList.mpr (Array.getElem_mem hi)
  have hsem:=full_step_semantics C.stepAhead
  have pos:p<fs.size:=hsem.1
  have Laws:=full_step_laws (by omega :0<fs.size) Hnd
    (fun i hi=>(hvalid i hi).1) (fun i hi=>(hvalid i hi).2.1)
  have hpi:=index_at Hnd hsem.1
  have hai:=index_at Hnd hsem.2.2.1
  rw [hp] at hpi
  rw [ha] at hai
  change (fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .start).1 (S.row (socketSite B .start).2)) terminalFrame.c0)=some p at hpi
  change (fromFrames (packedAtlas G hI B)).index.get? (shift (macroFrame (socketSite B .start).1 (S.row (socketSite B .start).2)) attachedFrame.c0)=some a at hai
  have head1:=toward_eq Laws (full_step_semantics heStep).2.1 heStep
  have head2:=toward_eq Laws C.headingBound C.stepAhead
  obtain ⟨_,p',h',a',ah',_,Hboard,C',_,_⟩:=HR
  have eqp:p'=p:=C'.player.symm.trans C.player
  subst p'
  have eqh:h'=h:=congrArg Entity.h (C'.hero.symm.trans C.hero)
  subst h'
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj (C'.stepAhead.symm.trans C.stepAhead))
  have Hsz:(lockFamily G hFar hI B).layout.size=fs.size:=
    (packed_layout_size G hFar hI B).trans (by rw [full_rows,atlas_row_size])
  unfold seedFromFrames
  dsimp only
  rw [he,hv]
  try simp only [Option.bind_some]
  rw [hpi,hai]
  try simp only [Option.bind_some]
  simp only [Bind.bind,Option.bind]
  change toward (fullG (packedAtlas G hI B)) e v=some (eh,vh) at head1
  change toward (fullG (packedAtlas G hI B)) p a'=some (h,ah') at head2
  rw [head1]
  simp only [Bind.bind,Option.bind]
  rw [head2]
  simp only [Bind.bind,Option.bind,Pure.pure]
  rw [seed_stock_eq G hFar hI B,Hboard]
  unfold board
  rw [Hsz]
#print axioms packed_seed_correct
end HyperbolicBugma.PackedReduction
