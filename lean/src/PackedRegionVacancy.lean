import PackedLockRegions
namespace HyperbolicBugma.PackedRegionVacancy
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.AtlasRegionRecords
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedSiteBox HyperbolicBugma.NativePrefixFrames
open HyperbolicBugma.LongLock HyperbolicBugma.SampleMargins HyperbolicBugma.RegionalSnapshot
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.FreeChartBoard HyperbolicBugma.LockedInventory
open HyperbolicBugma.ModuleTailFacts HyperbolicBugma.LocalGeometry HyperbolicBugma.FullAtlasGeometry
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
attribute [local irreducible] lockFrames crossFrames packedAtlas lockR19 crossR19

theorem query_slot_native {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} (hp:p∈sites hI B) {lock:Bool} (hr:siteRole hI B p=roleOf lock)
    {q:Nat} (hq:q<(sourceFrames lock).size) (hquery:queryLocal lock (sourceFrames lock)[q]!.c0) :
    let fs:=packedAtlas G hI B
    let idx:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) fs q
    idx<fs.size ∧ fs[idx]!∈install S p (nativeLocal (roleOf lock)):=by
  have H:=packed_protected_embed G hFar hI B hp hr
  obtain ⟨hj,hframe⟩:=H.frame hq hquery
  refine ⟨hj,?_⟩
  change (packedAtlas G hI B)[ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B) q]!∈_
  rw [hframe]
  apply List.mem_map.mpr
  have hF:(sourceFrames lock)[q]!∈(sourceFrames lock).toList:=by
    rw [getElem!_pos (sourceFrames lock) q hq];exact Array.mem_toList.mpr (Array.getElem_mem _)
  rw [native_role]
  exact ⟨_,source_frame_query hF hquery,rfl⟩

theorem native_foreign_no_owner {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {r:SiteRole} {idx:Nat}
    (H:(packedAtlas G hI B)[idx]!∈install S p (nativeLocal r))
    (Hforeign:∀ i,isLock I i→p≠lockSite B i):
    (lockFamily G hFar hI B).layout.owner idx=none:=by
  apply RegionFamily.no_owner
  intro i q hr
  intro he
  change lockRegion I i q=true at hr
  change lockAddress G hI B i q=idx at he
  have Hi:=(lock_region_spec.mp hr).1
  have hF:=(lock_region_frame G hFar hI B hr).2
  have hh:=installed_native_disjoint (Hforeign i Hi) H hF
  exact hh (congrArg (fun t=>(packedAtlas G hI B)[t]!.c0) he.symm)

theorem cross_chart_free {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} (hp:p∈sites hI B) (hr:siteRole hI B p=.cross) {e v:Nat}
    (Hgoal:∀ q,crossR19 q=true→
      let idx:=ProtectedEmbed.slot (queryChart S p) crossFrames (packedAtlas G hI B) q
      idx≠e ∧ idx≠v):
    FreeChart (lockFamily G hFar hI B).layout crossR19
      (ProtectedEmbed.slot (queryChart S p) crossFrames (packedAtlas G hI B)) e v:=by
  have E:ProtectedEmbed (queryChart S p) crossFrames (packedAtlas G hI B) crossQ19:=
    packed_protected_embed G hFar hI B hp (lock:=false) hr
  have hlocal (q:Nat) (hq:crossR19 q=true):crossQ19 crossFrames[q]!.c0:=
    (row_guard_sound cross_row_guard19 (crossR19_in hq) hq (fun x hx=>by simpa [centersSet_contains,List.contains_iff_mem] using hx)).1
  refine ⟨?_,fun _ _ he=>E.injective _ _ he,?_,Hgoal⟩
  · intro q hq
    exact (E.frame (crossR19_in hq) (hlocal q hq)).1
  · intro q hq
    have hn:∀ i,isLock I i→p≠lockSite B i:=by
      intro i hi he
      rw [he,lockSite_role hI B hi] at hr
      contradiction
    have hF:=(query_slot_native G hFar hI B hp (lock:=false) hr (crossR19_in hq) (hlocal q hq)).2
    exact native_foreign_no_owner G hFar hI B hF hn

theorem lock_slot_owner {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {i q:Nat} (hi:isLock I i) (hq:q<lockFrames.size) (Hquery:lockQ19 lockFrames[q]!.c0):
    let F:=lockFamily G hFar hI B
    F.layout.owner (lockAddress G hI B i q)=none ∨ F.layout.owner (lockAddress G hI B i q)=some (i,q):=by
  let F:=lockFamily G hFar hI B
  have E:=lock_embed G hFar hI B hi
  cases he:F.layout.owner (lockAddress G hI B i q) with
  | none=>exact Or.inl he
  | some r=>
    rcases r with ⟨j,k⟩
    have hh:=F.layout.owner_sound he
    have hR:lockRegion I j k=true:=hh.2.1
    have Haddr:lockAddress G hI B j k=lockAddress G hI B i q:=hh.2.2
    have hj:=(lock_region_spec.mp hR).1
    have hj':j=i:=by
      by_cases he:j=i
      · exact he
      · have hF:=(lock_region_frame G hFar hI B hR).2
        have hF':=(query_slot_native G hFar hI B (lockSite_mem hI B hi) (lock:=true)
          (lockSite_role hI B hi) hq Hquery).2
        have hs:=installed_native_disjoint (fun hn=>he (lockSite_injective B hj hi hn)) hF hF'
        exact False.elim (hs (congrArg (fun t=>(packedAtlas G hI B)[t]!.c0) Haddr))
    subst j
    have heq:k=q:=E.injective _ _ Haddr
    subst k
    exact Or.inr he

#print axioms cross_chart_free
#print axioms lock_slot_owner
end HyperbolicBugma.PackedRegionVacancy
