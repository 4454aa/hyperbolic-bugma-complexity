import PackedProtectedEmbed
import AtlasRegionRecords
import WirePathTopology
import NativeFourPointGap
namespace HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.AtlasRegionRecords
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedSiteBox HyperbolicBugma.NativePrefixFrames
open HyperbolicBugma.LongLock HyperbolicBugma.FermiHalfspaceRoute HyperbolicBugma.CutArmRay
open HyperbolicBugma.SampleMargins HyperbolicBugma.RegionalSnapshot
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
attribute [local irreducible] lockFrames packedAtlas lockR19

def lockSite {I:Instance} {w:Nat} (B:Bandwidth I w) (i:Nat):Point :=
  socketSite B (.device ⟨i,0⟩)

theorem lockSite_mem {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {i:Nat}
    (hi:isLock I i):lockSite B i∈sites hI B:=by
  let p:Port:=⟨i,0⟩
  have hp:validPort I p:=Or.inl hi
  let h:=Connector.spokeOut p hp
  let u:PackedWire B:=⟨connectorWire hI B h,connectorWire_witness hI B h⟩
  have hu:=packed_mem hI B u
  apply unique_mem.mpr
  unfold allSites
  refine List.mem_flatMap.mpr ⟨u,hu,?_⟩
  rcases connectorWire_endpoints hI B h with ⟨hl,hh⟩|⟨hl,hh⟩
  · have he:lockSite B i=center u.val.lo:=by simp [lockSite,socketSite,u,hl,p]
    rw [he]
    exact route_head_mem (wire_route u.val)
  · have he:lockSite B i=center u.val.hi:=by simp [lockSite,socketSite,u,hh,p]
    rw [he]
    exact endpoint_mem (wire_route u.val)

theorem lockSite_role {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {i:Nat}
    (hi:isLock I i):siteRole hI B (lockSite B i)=.lock:=by
  obtain ⟨a,ha⟩:=hi
  have ht:lockSiteB B (lockSite B i)=true:=by
    unfold lockSiteB
    apply List.any_eq_true.mpr
    refine ⟨⟨i,0⟩,ports_spec.mpr (Or.inl ⟨a,ha⟩),?_⟩
    simp [lockSite,ha]
  simp [siteRole,ht]

theorem lockSite_injective {I:Instance} {w:Nat} (B:Bandwidth I w) {i j:Nat}
    (hi:isLock I i) (hj:isLock I j) (he:lockSite B i=lockSite B j):i=j:=by
  have hx:=congrArg Prod.fst he
  change 6*(socketPort B (.device ⟨i,0⟩)).block+2=6*(socketPort B (.device ⟨j,0⟩)).block+2 at hx
  have hblock:(socketPort B (.device ⟨i,0⟩)).block=(socketPort B (.device ⟨j,0⟩)).block:=by omega
  have hr:=PlainSiteLabels.same_block_descriptor B (show (Socket.device ⟨i,0⟩).valid I from Or.inl hi)
    (show (Socket.device ⟨j,0⟩).valid I from Or.inl hj) hblock
  exact hr.1

def lockRegion (I:Instance) (i q:Nat):Bool :=
  (match I.devices[i]? with | some (.lock _)=>true | _=>false) && lockR19 q

theorem lock_region_spec {I:Instance} {i q:Nat}:lockRegion I i q=true↔isLock I i∧lockR19 q=true:=by
  unfold lockRegion isLock
  cases he:I.devices[i]? with
  | none=>simp [he]
  | some d=>cases d <;> simp [he]

noncomputable def lockAddress {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    (i q:Nat):Nat := ProtectedEmbed.slot (queryChart S (lockSite B i)) lockFrames (packedAtlas G hI B) q

theorem lock_embed {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {i:Nat} (hi:isLock I i):
    ProtectedEmbed (queryChart S (lockSite B i)) lockFrames (packedAtlas G hI B) lockQ19:=
  packed_protected_embed G hFar hI B (lock:=true) (lockSite_mem hI B hi) (lockSite_role hI B hi)

theorem lock_region_frame {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {i q:Nat} (hr:lockRegion I i q=true):
    let fs:=packedAtlas G hI B
    let j:=lockAddress G hI B i q
    j<fs.size ∧ fs[j]!∈install S (lockSite B i) (nativeLocal .lock):=by
  obtain ⟨hi,hq⟩:=lock_region_spec.mp hr
  have H:=lock_embed G hFar hI B hi
  have hqB:=lockR19_in hq
  have hquery:lockQ19 lockFrames[q]!.c0:=
    (row_guard_sound lock_row_guard19 hqB hq (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)).1
  obtain ⟨hj,hframe⟩:=H.frame hqB hquery
  refine ⟨hj,?_⟩
  change (packedAtlas G hI B)[ProtectedEmbed.slot (queryChart S (lockSite B i)) lockFrames (packedAtlas G hI B) q]!∈_
  rw [hframe]
  apply List.mem_map.mpr
  have hF:lockFrames[q]!∈lockFrames.toList:=by rw [getElem!_pos lockFrames q hqB];exact Array.mem_toList.mpr (Array.getElem_mem _)
  exact ⟨lockFrames[q]!,source_frame_query (lock:=true) hF hquery,rfl⟩

noncomputable def lockFamily {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):RegionFamily := by
  refine ⟨(packedAtlas G hI B).size,I.devices.size,fun _=>lockFrames.size,lockRegion I,lockAddress G hI B,?_,?_⟩
  · intro i q hr
    obtain ⟨hi,hq⟩:=lock_region_spec.mp hr
    obtain ⟨a,ha⟩:=hi
    have hi':i<I.devices.size:=by
      by_cases he:i<I.devices.size
      · exact he
      · rw [Array.getElem?_eq_none (by omega)] at ha;contradiction
    exact ⟨hi',lockR19_in hq,(lock_region_frame G hFar hI B hr).1⟩
  · intro i p j q hp hq he
    obtain ⟨hi,hp'⟩:=lock_region_spec.mp hp
    obtain ⟨hj,hq'⟩:=lock_region_spec.mp hq
    by_cases heq:i=j
    · subst j
      exact ⟨rfl,(lock_embed G hFar hI B hi).injective _ _ he⟩
    · have hFp:=(lock_region_frame G hFar hI B hp).2
      have hFq:=(lock_region_frame G hFar hI B hq).2
      have hsep:=installed_native_disjoint (S:=S) (fun h=>heq (lockSite_injective B hi hj h)) hFp hFq
      exact False.elim (hsep (congrArg (fun idx=>(packedAtlas G hI B)[idx]!.c0) he))

#print axioms lockFamily
end HyperbolicBugma.PackedLockRegions
