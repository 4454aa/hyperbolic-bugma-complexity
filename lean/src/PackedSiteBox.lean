import PackedNativeSeparation
import GuardMembership
namespace HyperbolicBugma.PackedSiteBox
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.LorentzCone HyperbolicBugma.FieldMetric
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.FermiStrip HyperbolicBugma.ActualArmTransport HyperbolicBugma.SampleMargins
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.ActualRoomSeparation
open HyperbolicBugma.OldPrefixRadiusBound HyperbolicBugma.PhiInequalities
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.ComputedEdges
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ProtectedQueryCoverage HyperbolicBugma.FermiQueryFamily HyperbolicBugma.WideHaloSeparation
set_option maxRecDepth 10000
set_option maxHeartbeats 50000
set_option maxRecDepth 1024

theorem prefix_bound {lock : Bool} {F : Frame} (h : F∈(List.finRange 4).flatMap (allPrefixFrames lock)) :
    Future F.c0 ∧ closeSq (2^110) unitK F.c0 := by
  obtain ⟨i,_,hp⟩:=List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hp
  rw [prefix_frame_center]
  exact old_guard_bound lock i (List.mem_range.mp hj)

theorem prefixLocal_bound {r : SiteRole} {F : Frame} (h : F∈prefixLocal r) :
    Future F.c0 ∧ closeSq (2^110) unitK F.c0 := by
  cases r
  · exact prefix_bound h
  · exact prefix_bound h
  · simp [prefixLocal] at h

theorem install_box {S : GridScale} {p : Point} {F : Frame}
    (hf : Future F.c0) (hb : closeSq ((2^64)*S.R) unitK F.c0) :
    BoxTube S p.1 p.2 (compose (macroFrame p.1 (S.row p.2)) F).c0 := by
  let T:=macroFrame p.1 (S.row p.2)
  have hT:=macro_valid p.1 (S.row p.2)
  refine ⟨shift_future T hT.1 hT.2.2 hf,?_⟩
  have hh:=(shift_close T hT.1 unitK F.c0 _).mpr hb
  change closeSq ((2^64)*S.R) (anchor p.1 (S.row p.2)) (shift T F.c0)
  rw [shift_unit_center,macro_center] at hh
  exact hh

theorem installed_prefix_box {S : GridScale} {p : Point} {r : SiteRole}
    {F : Frame} (h : F∈install S p (prefixLocal r)) :
    BoxTube S p.1 p.2 F.c0 := by
  obtain ⟨H,hH,rfl⟩:=List.mem_map.mp h
  obtain ⟨hf,hb⟩:=prefixLocal_bound hH
  have hP : (2^110:Int)≤(2^64)*S.R:=by have :=S.hRT; have :=S.hT; omega
  exact install_box hf (close_mono unitK_future hf (by decide) hP hb)

theorem armLocal_bound {S : GridScale} (G : GridFamily S) (p : Point) (r : SiteRole)
    (ds : List (Fin 4)) {F : Frame} (hF : F∈armLocal G p r ds) :
    Future F.c0 ∧ closeSq ((2^64)*S.R) unitK F.c0 := by
  have h : ∃ vs : List Vec,F∈widen vs ∧ ∀ v∈vs,Future v ∧ dot v v=Phi.one ∧
      closeSq (6144*(2^39)*S.R) unitK v := by
    cases r
    · refine ⟨(List.finRange 4).flatMap (G.device p.2 true).arms,hF,?_⟩
      intro v hv; obtain ⟨i,_,hm⟩:=List.mem_flatMap.mp hv
      exact (G.device p.2 true).armBound i v hm
    · refine ⟨(List.finRange 4).flatMap (G.device p.2 false).arms,hF,?_⟩
      intro v hv; obtain ⟨i,_,hm⟩:=List.mem_flatMap.mp hv
      exact (G.device p.2 false).armBound i v hm
    · refine ⟨ds.flatMap (emptySpoke (G.horiz p.2)),hF,?_⟩
      intro v hv; obtain ⟨i,_,hm⟩:=List.mem_flatMap.mp hv
      obtain ⟨a,b,c,_⟩:=empty_spoke_cell (G.horiz p.2) i hm
      exact ⟨a,b,c⟩
  obtain ⟨vs,hm,hvs⟩:=h
  obtain ⟨v,hv,n,hn,hw⟩:=widen_near (fun v h=>⟨(hvs v h).1,(hvs v h).2.1⟩) hm
  obtain ⟨hvf,hFf,hgap⟩:=walk_close hw
  have hbound :=(hvs v hv).2.2
  have hpow : ∀ k : Fin 4,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^3:=by decide
  have hgap':=close_mono hvf hFf (hpow ⟨n,by omega⟩).1 (hpow ⟨n,by omega⟩).2 hgap
  have hc:=close_triangle unitK_future hvf hFf hbound hgap'
  have hP : 2*(6144*(2^39)*S.R)*(4^3)≤(2^64)*S.R:=by have :=S.hRT; have :=S.hT; omega
  have hpos : 0≤2*(6144*(2^39)*S.R)*(4^3):=by have :=S.hRT; have :=S.hT; omega
  exact ⟨hFf,close_mono unitK_future hFf hpos hP hc⟩

theorem installed_arm_box {S : GridScale} (G : GridFamily S) (p : Point) (r : SiteRole) (ds : List (Fin 4))
    {F : Frame} (h : F∈install S p (armLocal G p r ds)) :
    BoxTube S p.1 p.2 F.c0 := by
  obtain ⟨H,hH,rfl⟩:=List.mem_map.mp h
  obtain ⟨hf,hb⟩:=armLocal_bound G p r ds hH
  exact install_box hf hb

def queryLocal (lock : Bool) (q : Vec) : Prop := if lock then lockQ19 q else crossQ19 q

theorem query_local_bound {lock : Bool} {q : Vec} (hq : queryLocal lock q) :
    Future q ∧ closeSq (2^77) unitK q := by
  cases lock
  · exact cross_query_bound (by simpa only [queryLocal, Bool.false_eq_true, if_false] using hq)
  · exact lock_query_bound (by simpa only [queryLocal, if_true] using hq)

theorem query_box {S : GridScale} {p : Point} {lock : Bool} {q : Vec} (hq : queryLocal lock q) :
    BoxTube S p.1 p.2 (shift (macroFrame p.1 (S.row p.2)) q) := by
  obtain ⟨hf,hb⟩:=query_local_bound hq
  have hT:=macro_valid p.1 (S.row p.2)
  have hP : (2^77:Int)≤(2^64)*S.R:=by have :=S.hRT; have :=S.hT; omega
  refine ⟨shift_future _ hT.1 hT.2.2 hf,?_⟩
  have hh:=(shift_close (macroFrame p.1 (S.row p.2)) hT.1 unitK q _).mpr
    (close_mono unitK_future hf (by decide) hP hb)
  rw [shift_unit_center,macro_center] at hh
  exact hh

/-- Exact native query preservation for its own narrow radial continuation. -/
theorem own_prefix_query {lock : Bool} {q : Vec} (hq : queryLocal lock q)
    {F : Frame} (hF : F∈(List.finRange 4).flatMap (allPrefixFrames lock))
    (he : F.c0=q) : q∈(nativeFrames lock).map Frame.c0 := by
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hF
  have hh:=List.all_eq_true.mp (prefix_preserves_queries lock i) F hi
  rw [he] at hh
  have hq':(nativeQuerySet lock).contains q=true:=by
    unfold nativeQuerySet
    rw [centersSet_contains,List.contains_iff_mem]
    cases lock
    · simpa only [queryLocal, Bool.false_eq_true, if_false, crossQ19] using hq
    · simpa only [queryLocal, if_true, lockQ19] using hq
  simp [hq',nativeOpenSet,centersSet_contains,List.contains_iff_mem] at hh
  exact List.mem_map.mpr hh

theorem own_arms_query_clear {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    (j : Nat) (lock : Bool) {q : Vec} (hq : queryLocal lock q)
    {F : Frame} (hF : F∈widen ((List.finRange 4).flatMap (G.device j lock).arms)) :
    q≠F.c0 := by
  obtain ⟨v,hv,n,hn,hw⟩:=widen_near (fun v hm=>by
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hm
    exact ⟨((G.device j lock).armBound i v hi).1,((G.device j lock).armBound i v hi).2.1⟩) hF
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hv
  exact no_query_open (query_clear_of_radial (query_local_bound hq)
    ((G.device j lock).armBound i v hi).1 (hFar j lock i v hi)) hw (by omega)

end HyperbolicBugma.PackedSiteBox
