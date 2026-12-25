import PackedLabels
namespace HyperbolicBugma.PackedCutLabels
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout
open HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.NativePrefixFrames HyperbolicBugma.LongLock
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions HyperbolicBugma.StripRoutes
open HyperbolicBugma.StripStockCore HyperbolicBugma.StripCrossingView HyperbolicBugma.CutArmRay
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.PackedLabels HyperbolicBugma.NativeGapAudit
open HyperbolicBugma.NativeGapBall HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
attribute [local irreducible] lockFrames crossFrames packedAtlas lockR19 crossR19

theorem device_site_same {I:Instance} {w:Nat} (B:Bandwidth I w) (i:Nat) (d:Fin 4):
    socketSite B (.device ⟨i,d⟩)=lockSite B i:=rfl

theorem lock_side_label {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {i:Nat}
    (hi:isLock I i) (d:Fin 4):
    sideLabel hI B (lockSite B i) (cutSector true d)=some (loc B (.device ⟨i,d⟩)):=by
  unfold sideLabel
  rw [lockSite_role hI B hi]
  simp only [show SiteRole.lock≠SiteRole.cross by decide,if_false]
  have H:=socketAt_complete hI B (s:=.device ⟨i,d⟩) (Or.inl hi)
  rw [device_site_same] at H
  change socketAt B (lockSite B i) (cutSector true d)=some (Socket.device ⟨i,d⟩) at H
  rw [H]

theorem cross_port_parity : ∀ i:Fin 4,
    (roomSide (cutSector false (portOrder false i))).val%2=i.val%2:=by decide

theorem cross_side_label {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point}
    (hr:siteRole hI B p=.cross) (i:Fin 4):
    sideLabel hI B p (cutSector false (portOrder false i))=some (channelNode p i):=by
  simp [sideLabel,hr,(channel_same_iff _ _ _).mpr (cross_port_parity i)]

theorem cut_local_mem : ∀ lock:Bool,∀ i:Fin 4,cutLocal lock i∈nativeFrames lock:=by native_decide
theorem cut_local_distinct : ∀ lock:Bool,∀ i j:Fin 4,
    (cutLocal lock i).c0=(cutLocal lock j).c0→i=j:=by native_decide

theorem cut_tag_mem {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} {i:Fin 4} {z:Node}
    (H:sideLabel hI B p (cutSector lock (if lock then i else portOrder false i))=some z):
    ((chartFrame S p (cutLocal lock i)).c0,z)∈cutTags (S:=S) hI B p lock:=by
  unfold cutTags
  refine List.mem_flatMap.mpr ⟨i,(by decide : ∀ d:Fin 4,d∈List.finRange 4) i,?_⟩
  simp [tagFrames,H]

theorem cut_tag_view {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} {v:Vec} {z:Node}
    (H:(v,z)∈cutTags (S:=S) hI B p lock):
    ∃ j:Fin 4,v=(chartFrame S p (cutLocal lock j)).c0∧
      sideLabel hI B p (cutSector lock (if lock then j else portOrder false j))=some z:=by
  unfold cutTags at H
  obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp H
  cases he:sideLabel hI B p (cutSector lock (if lock then j else portOrder false j)) with
  | none=>simp [tagFrames,he] at hj
  | some y=>
    simp [tagFrames,he] at hj
    exact ⟨j,hj.1,he.trans (congrArg some hj.2.symm)⟩

theorem cut_installed_native {S:GridScale} (p:Point) (lock:Bool) (i:Fin 4):
    chartFrame S p (cutLocal lock i)∈install S p (nativeLocal (roleOf lock)):=by
  rw [native_role]
  exact List.mem_map.mpr ⟨_,cut_local_mem lock i,rfl⟩

theorem cut_tag_unique {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p q:Point} {lock lock':Bool} {i:Fin 4} {z z':Node}
    (hr:siteRole hI B p=roleOf lock) (hr':siteRole hI B q=roleOf lock')
    (Hz:sideLabel hI B p (cutSector lock (if lock then i else portOrder false i))=some z)
    (H:((chartFrame S p (cutLocal lock i)).c0,z')∈cutTags (S:=S) hI B q lock'):
    z'=z:=by
  obtain ⟨j,hv,hz⟩:=cut_tag_view hI B H
  have he:p=q:=by
    by_cases he:p=q
    · exact he
    · exact False.elim ((installed_native_disjoint he (cut_installed_native p lock i) (cut_installed_native q lock' j)) hv)
  subst q
  have hl:lock=lock':=by
    cases lock <;> cases lock' <;> simp_all [roleOf]
  subst lock'
  have hj:i=j:=by
    apply cut_local_distinct lock i j
    exact (queryChart S p).inj _ _ hv
  subst j
  exact Option.some.inj (hz.symm.trans Hz)

#print axioms cut_tag_unique
end HyperbolicBugma.PackedCutLabels
