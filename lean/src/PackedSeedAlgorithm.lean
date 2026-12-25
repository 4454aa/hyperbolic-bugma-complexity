import PackedEndpointInitial
import PackedFiniteTable
import AtlasRegionRecords
import LockedBoardReturns
import FullAtlasStepLaws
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
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.CarrierActions
set_option maxHeartbeats 150000
set_option maxRecDepth 3000
attribute [local irreducible] packedAtlas lockFrames

def toward (g:Geometry) (p q:Nat):Option (Nat×Nat):=
  (List.range 4).findSome? fun d=>match step g p d with
    | some (a,ah)=>if a=q then some (d,ah) else none
    | none=>none

theorem toward_eq {g:Geometry} (L:StepLaws g) {p q h ah:Nat} (hh:h<4)
    (hs:step g p h=some (q,ah)):toward g p q=some (h,ah):=by
  let f:=fun d=>match step g p d with
    | some (a,ah)=>if a=q then some (d,ah) else none
    | none=>none
  have hm:h∈List.range 4:=List.mem_range.mpr hh
  have H:f h=some (h,ah):=by simp [f,hs]
  have Hex:((List.range 4).findSome? f).isSome=true:=List.findSome?_isSome_iff.mpr ⟨h,hm,by rw [H];rfl⟩
  obtain ⟨⟨d,bh⟩,hd⟩:=Option.isSome_iff_exists.mp Hex
  obtain ⟨k,hk,hf⟩:=List.exists_of_findSome?_eq_some hd
  have hbound:k<4:=List.mem_range.mp hk
  unfold f at hf
  cases he:step g p k with
  | none=>simp [he] at hf
  | some z=>
    rcases z with ⟨a,b⟩
    by_cases ha:a=q
    · subst a
      simp [he] at hf
      obtain ⟨rfl,rfl⟩:=hf
      have heq:=L.injectPorts p k h q b ah hbound hh he hs
      subst k
      have hh':b=ah:= (Prod.mk.inj (Option.some.inj (he.symm.trans hs))).2
      subst b
      exact hd
    · simp [he,ha] at hf

def seedOwner (S:GridScale) (fs:Array Frame) {I:Instance} {w:Nat} (B:Bandwidth I w) (q:Nat):Option (Nat×Nat):=
  ownerFromList (records I.devices.size (fun _=>lockFrames.size) (lockRegion I)
    (fun i r=>ProtectedEmbed.slot (queryChart S (lockSite B i)) lockFrames fs r)) q

def seedStock (S:GridScale) (fs:Array Frame) {I:Instance} {w:Nat} (B:Bandwidth I w)
    (e eh v vh q:Nat):Option Entity:=
  match seedOwner S fs B q with
  | none=>goalStock e eh v vh q
  | some (i,r)=>normalizedOption (parked (Stock.entities ((initialPhysical actualLongContract B).inventory i)) r)

def seedFromFrames (S:GridScale) (fs:Array Frame) {I:Instance} {w:Nat} (B:Bandwidth I w):Option Game.State := do
  let g:=fullG fs
  let t:=macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)
  let u:=macroFrame (socketSite B .start).1 (S.row (socketSite B .start).2)
  let e←(fromFrames fs).index.get? (shift t goalEnemyFrame.c0)
  let v←(fromFrames fs).index.get? (shift t goalSupportFrame.c0)
  let p←(fromFrames fs).index.get? (shift u terminalFrame.c0)
  let a←(fromFrames fs).index.get? (shift u attachedFrame.c0)
  let (eh,vh)←toward g e v
  let (h,ah)←toward g p a
  pure (StockBoardCore.make fs.size (seedStock S fs B e eh v vh) p h a ah)

theorem seed_owner_eq {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (q:Nat):
    seedOwner S (packedAtlas G hI B) B q=(lockFamily G hFar hI B).layout.owner q:=by
  rw [RegionFamily.layout_owner]
  unfold seedOwner lockFamily RegionFamily.data lockAddress
  rfl

theorem seed_stock_eq {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (e eh v vh:Nat):
    seedStock S (packedAtlas G hI B) B e eh v vh=
      stationary (lockFamily G hFar hI B).layout Stock.entities (initialPhysical actualLongContract B).inventory e eh v vh:=by
  funext q
  unfold seedStock stationary
  rw [seed_owner_eq G hFar hI B]
  cases (lockFamily G hFar hI B).layout.owner q <;> rfl

theorem index_at {fs:Array Frame} (hn:(fs.toList.map Frame.c0).Nodup) {p:Nat} (hp:p<fs.size):
    (fromFrames fs).index.get? fs[p]!.c0=some p:=by
  have hm:=Array.mem_toList.mpr (Array.getElem_mem hp)
  have hm':fs[p]!∈fs.toList:=by rw [getElem!_pos fs p hp];exact hm
  obtain ⟨q,hq,hf⟩:=indexed_frame hn hm'
  have Q:=indexed_center hq
  have he:q=p:=array_center_inj hn Q.1 hp Q.2.1
  simpa [he] using hq

#print axioms seed_owner_eq
#print axioms toward_eq
end HyperbolicBugma.PackedReduction
