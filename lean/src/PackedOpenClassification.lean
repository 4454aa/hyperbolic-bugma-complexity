import PackedNoncutNoTags
import PackedCutLabels
import IncidentLabels
namespace HyperbolicBugma.PackedOpenClassification
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedLabels HyperbolicBugma.PackedTagGeometry
open HyperbolicBugma.PackedNativeCover HyperbolicBugma.PackedPrefixSeparation HyperbolicBugma.PackedArmQueryGap
open HyperbolicBugma.PackedSameSiteGap HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedContactTransport
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualCenterRoute HyperbolicBugma.CutArmRay
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.StripRoutes HyperbolicBugma.PackedProtectedEmbed
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedRegionVacancy HyperbolicBugma.PackedNoncutNoTags
open HyperbolicBugma.PackedCutLabels HyperbolicBugma.PackedLockRegions HyperbolicBugma.IncidentLabels
open HyperbolicBugma.PackedWireList HyperbolicBugma.StripLayout HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.PriorityAtlas HyperbolicBugma.PackedTemplateBounds HyperbolicBugma.FermiEmptyModule
set_option maxHeartbeats 100000
set_option maxRecDepth 10000
attribute [local irreducible] lockFrames crossFrames lockR19 crossR19 labelRecords sites allEdges siteTags

def activeCenters (lock : Bool) : List Vec :=
  (((List.range (sourceFrames lock).size).filter (activeR19 lock)).map fun q=>(sourceFrames lock)[q]!.c0)

def active_cover_check (lock : Bool) : Bool :=
  let ss:=centersSet (activeCenters lock ++ ((List.finRange 4).flatMap fun i=>(outerFrames lock i).map Frame.c0))
  (nativeFrames lock).all fun F=>ss.contains F.c0

def prefix_active_check (lock : Bool) (i : Fin 4) : Bool :=
  let ss:=centersSet (activeCenters lock)
  ((allPrefixFrames lock i).take 19).all fun F=>ss.contains F.c0

theorem active_cover_checked : ∀ lock : Bool,active_cover_check lock=true := by native_decide
theorem prefix_active_checked : ∀ lock : Bool,∀ i : Fin 4,prefix_active_check lock i=true := by native_decide

theorem active_center_spec {lock : Bool} {v : Vec} (h:v∈activeCenters lock) :
    ∃ q,activeR19 lock q=true ∧ v=(sourceFrames lock)[q]!.c0 := by
  obtain ⟨q,hq,he⟩:=List.mem_map.mp h
  exact ⟨q,(List.mem_filter.mp hq).2,he.symm⟩

theorem native_active_or_outer {lock : Bool} {F : Frame} (hf:F∈nativeFrames lock) :
    F.c0∈activeCenters lock∨∃ i : Fin 4,∃ H∈outerFrames lock i,F.c0=H.c0 := by
  have H:=active_cover_checked lock
  unfold active_cover_check at H
  have h:=List.all_eq_true.mp H F hf
  rw [centersSet_contains,List.contains_iff_mem] at h
  rcases List.mem_append.mp h with h|h
  · exact Or.inl h
  · obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp h
    obtain ⟨D,hD,he⟩:=List.mem_map.mp hi
    exact Or.inr ⟨i,D,hD,he.symm⟩

theorem prefix_active_or_outer {lock : Bool} {i : Fin 4} {F : Frame} (hf:F∈allPrefixFrames lock i) :
    F.c0∈activeCenters lock∨F∈outerFrames lock i := by
  have h : F∈(allPrefixFrames lock i).take 19 ++ (allPrefixFrames lock i).drop 19:=by
    rwa [List.take_append_drop]
  rcases List.mem_append.mp h with ht|ht
  · have H:=prefix_active_checked lock i
    unfold prefix_active_check at H
    have h:=List.all_eq_true.mp H F ht
    rw [centersSet_contains,List.contains_iff_mem] at h
    exact Or.inl h
  · exact Or.inr ht

theorem lock_role_exists {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} (hr:siteRole hI B p=.lock) : ∃ i,isLock I i ∧ p=lockSite B i := by
  have hb:lockSiteB B p=true:=by unfold siteRole at hr; split at hr <;> simp_all; split at hr <;> contradiction
  obtain ⟨q,_,hq⟩:=List.any_eq_true.mp hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hq
  have he:socketSite B (.device q)=p:=hq.1
  have hi:isLock I q.block:=by
    cases hh:I.devices[q.block]? with
    | none=>simp [hh] at hq
    | some d=>cases d <;> simp [hh,isLock] at hq ⊢ <;> assumption
  exact ⟨q.block,hi,he.symm.trans (device_site_same B q.block q.side)⟩

theorem device_side_some {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} {lock : Bool} (hr:siteRole hI B p=roleOf lock) (i : Fin 4) :
    ∃ z,sideLabel hI B p (cutSector lock i)=some z := by
  cases lock
  · have he:siteRole hI B p=.cross:=hr
    have hp : ∀ d : Fin 4,portOrder false (portOrder false d)=d:=by decide
    rw [←hp i]
    exact ⟨_,cross_side_label hI B he (portOrder false i)⟩
  · obtain ⟨k,hk,rfl⟩:=lock_role_exists hI B hr
    exact ⟨_,lock_side_label hI B hk i⟩

theorem active_side_some {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} {d : Fin 4} (hd:d∈activeSides hI B p) :
    ∃ z,sideLabel hI B p d=some z := by
  unfold sideLabel
  split
  · exact ⟨_,rfl⟩
  · cases he:socketAt B p d with
    | some s=>exact ⟨_,rfl⟩
    | none=>
      have hh:incidentB hI B p d=true:=(List.mem_filter.mp hd).2
      obtain ⟨e,heMem,hcond⟩:=List.any_eq_true.mp hh
      have H : (e.src=p∧dirOf e.src e.dst=d)∨(e.dst=p∧reverseDir (dirOf e.src e.dst)=d):=by
        simpa only [Bool.or_eq_true,decide_eq_true_eq] using hcond
      rcases H with ⟨hr,hd'⟩|⟨hr,hd'⟩
      · subst p; subst d
        rw [incident_owner_exact hI B heMem (Or.inl ⟨rfl,rfl⟩)]
        exact ⟨_,rfl⟩
      · subst p
        have H:=incident_owner_exact hI B heMem (p:=e.dst) (q:=e.src) (Or.inr ⟨rfl,rfl⟩)
        rw [dirOf_reverse e.adjacent,hd'] at H
        rw [H]; exact ⟨_,rfl⟩

end HyperbolicBugma.PackedOpenClassification
