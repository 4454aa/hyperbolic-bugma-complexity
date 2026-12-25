import PackedRouteGap
namespace HyperbolicBugma.PackedSameSiteGap
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedRouteGap HyperbolicBugma.TailData
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualCenterRoute HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.CutArmRay HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.ActualArmTransport HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FieldMetric
open HyperbolicBugma.LorentzCone HyperbolicBugma.SampleMargins HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.NativePrefixFrames HyperbolicBugma.GuardGeometry
open HyperbolicBugma.OldPrefixRadiusBound HyperbolicBugma.StrongOriginGuard
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

def coreLocal (lock : Bool) : List Vec := if lock then lockGadget.core else crossGadget.core

def nativePrefixCenters (lock : Bool) (i : Fin 4) : List Vec := (allPrefixFrames lock i).map Frame.c0

def prefixOuter (lock : Bool) (i : Fin 4) : List Vec := (nativePrefixCenters lock i).drop 16

def noContactB (u v : Vec) : Bool := !(u==v) && !computedAdj u v

theorem edgeLocal_reverse {S : GridScale} (G : GridFamily S) {p q : Point} (hp:GridEdge p q) :
    edgeLocal G p q=edgeLocal G q p := by
  rcases p with ⟨i,j⟩; rcases q with ⟨k,r⟩
  rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · change k=i+1 at h1; change r=j at h2; subst k; subst r
    simp [edgeLocal,show ¬i=i+1+1 by omega]
  · change i=k+1 at h1; change j=r at h2; subst i; subst j
    simp [edgeLocal,show ¬k=k+1+1 by omega]
  · change k=i at h1; change r=j+1 at h2; subst k; subst r
    simp [edgeLocal,show ¬j=j+1+1 by omega]
  · change i=k at h1; change j=r+1 at h2; subst i; subst j
    simp [edgeLocal,show ¬r=r+1+1 by omega]

theorem different_arm_halos {S : GridScale} (G : GridFamily S) (j : Nat) (lock : Bool)
    {i k : Fin 4} (hd:i≠k) {A B : Frame}
    (ha:A∈widen ((G.device j lock).arms i)) (hb:B∈widen ((G.device j lock).arms k)) :
    A.c0≠B.c0 ∧ ¬originalEdge A.c0 B.c0 := by
  let D:=G.device j lock
  obtain ⟨u,hu,m,hm,hw⟩:=widen_near (fun u h=>⟨(D.armBound i u h).1,(D.armBound i u h).2.1⟩) ha
  obtain ⟨v,hv,n,hn,hz⟩:=widen_near (fun v h=>⟨(D.armBound k v h).1,(D.armBound k v h).2.1⟩) hb
  exact halo_no_contact (D.armClear i k hd u hu v hv) hw hz (by omega)

theorem arm_foreign_prefix_no_contact {S : GridScale} (G : GridFamily S) (j : Nat) (lock : Bool)
    {i k : Fin 4} (hd:i≠k) {A : Frame}
    (ha:A∈widen ((G.device j lock).arms k)) {v : Vec} (hv:v∈nativePrefixCenters lock i) :
    A.c0≠v ∧ ¬originalEdge A.c0 v := by
  let D:=G.device j lock
  obtain ⟨u,hu,n,hn,hw⟩:=widen_near (fun u h=>⟨(D.armBound k u h).1,(D.armBound k u h).2.1⟩) ha
  obtain ⟨F,hF,rfl⟩:=List.mem_map.mp hv
  obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hF
  have hM:=List.mem_range.mp hm
  rw [prefix_frame_center]
  exact halo_no_contact (D.prefixClear i k hd m hM u hu) hw (Walk.nil (old_guard_bound lock i hM).1) (by omega)

theorem arm_core_no_contact {S : GridScale} (G : GridFamily S) (j : Nat) (lock : Bool) (i : Fin 4)
    {A : Frame} (ha:A∈widen ((G.device j lock).arms i)) {v : Vec} (hv:v∈coreLocal lock) :
    A.c0≠v ∧ ¬originalEdge A.c0 v := by
  let D:=G.device j lock
  obtain ⟨u,hu,n,hn,hw⟩:=widen_near (fun u h=>⟨(D.armBound i u h).1,(D.armBound i u h).2.1⟩) ha
  have hvg : v∈(if lock then lockGadget.core++lockGadget.walls else crossGadget.core++crossGadget.walls):=by
    cases lock
    · exact List.mem_append.mpr (Or.inl hv)
    · exact List.mem_append.mpr (Or.inl hv)
  have hGap:=D.guardClear i u hu v hvg
  -- Only need v's future sheet for nil walk. Native core vectors checked.
  have hV : guardChecked69 v=true:=by
    cases lock
    · exact List.all_eq_true.mp cross_guard_radius69 v hvg
    · exact List.all_eq_true.mp lock_guard_radius69 v hvg
  have hF:=(guard_checked69_close hV).1
  exact halo_no_contact (fun hc=>hGap (close_symm hc)) hw (Walk.nil hF) (by omega)

end HyperbolicBugma.PackedSameSiteGap
