import PackedGoalLocal
namespace HyperbolicBugma.PackedGoalPlacement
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
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedEdgeQuery HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.SweepBound
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

open HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedWideAt
theorem foreign_small {S : GridScale} {p t : Point} (hd : p≠t) {q v : Vec}
    (hq : PackedSmallQuery.SmallQuery q) (hv : BoxTube S t.1 t.2 v) :
    (queryChart S p).pt q≠v := by
  have hgap:=box_pair_clear (show p.1≠t.1∨p.2≠t.2 from by
      rcases p with ⟨p1,p2⟩;rcases t with ⟨t1,t2⟩; simp_all [Prod.mk.injEq]; omega)
      (PackedSmallQuery.query_box (S:=S) (p:=p) hq) hv
  intro he
  change shift (macroFrame p.1 (S.row p.2)) q=v at he
  rw [he] at hgap
  exact hgap (close_mono hv.1 hv.1 (by decide) (by decide : (1:Int)≤4^9) (close_self _))

theorem edge_small {S : GridScale} (G : GridFamily S) (p t u : Point) {q : Vec}
    (hq : PackedSmallQuery.SmallQuery q) {F : Frame} (hf : F∈edgeLocal G t u) :
    (queryChart S p).pt q≠F.c0 := by
  unfold edgeLocal at hf
  split at hf
  · exact PackedSmallQuery.widened_horizontal_query (G.horiz t.2) (i:=t.1) (p:=p) hq hf
  · split at hf
    · exact PackedSmallQuery.widened_vertical_query G t.1 t.2 (p:=p) hq hf
    · split at hf
      · exact PackedSmallQuery.widened_horizontal_query (G.horiz u.2) (i:=u.1) (p:=p) hq hf
      · exact PackedSmallQuery.widened_vertical_query G u.1 u.2 (p:=p) hq hf


theorem support_others_absent {S : GridScale} (G : GridFamily S)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} (hr : siteRole hI B p=.plain)
    (heta : ∀ i ∈ activeSides hI B p,i=(1:Fin 4))
    {q : Vec} (hq : q∈supportOthers) :
    (queryChart S p).pt q∉(packedAtlas G hI B).toList.map Frame.c0 := by
  intro h
  have hs:=goal_support_small hq
  rcases priority_centers.mp h with hn|he
  · obtain ⟨F,hF,hEq⟩:=List.mem_map.mp hn
    obtain ⟨t,_,ht⟩:=List.mem_flatMap.mp hF
    by_cases hpt:p=t
    · subst t
      simp [hr,nativeLocal,install] at ht
    · exact foreign_small hpt hs (installed_native_box ht) hEq.symm
  · obtain ⟨F,hF,hEq⟩:=List.mem_map.mp he
    simp only [List.flatten_append,List.mem_append] at hF
    rcases hF with (hF|hF)|hF
    · obtain ⟨fs,hfs,hFt⟩:=List.mem_flatten.mp hF
      obtain ⟨t,_,rfl⟩:=List.mem_map.mp hfs
      by_cases hpt:p=t
      · subst t
        simp [hr,prefixLocal,install] at hFt
      · exact foreign_small hpt hs (installed_prefix_box hFt) hEq.symm
    · obtain ⟨fs,hfs,hFt⟩:=List.mem_flatten.mp hF
      obtain ⟨t,_,rfl⟩:=List.mem_map.mp hfs
      by_cases hpt:p=t
      · subst t
        rw [hr,armLocal] at hFt
        obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hFt
        apply support_not_wide_positive hq _ _ hD ((queryChart S p).inj _ _ hEq)
        · intro v hv
          obtain ⟨i,hi,hv⟩:=List.mem_flatMap.mp hv
          rw [heta i hi] at hv
          exact (empty_spoke_cell (G.horiz p.2) 1 hv).2.2.2
        · intro v hv
          obtain ⟨i,_,hv⟩:=List.mem_flatMap.mp hv
          exact ⟨(empty_spoke_cell (G.horiz p.2) i hv).1,(empty_spoke_cell (G.horiz p.2) i hv).2.1⟩
      · exact foreign_small hpt hs (installed_arm_box G t _ _ hFt) hEq.symm
    · obtain ⟨fs,hfs,hFt⟩:=List.mem_flatten.mp hF
      obtain ⟨e,_,rfl⟩:=List.mem_map.mp hfs
      exact edge_small G p e.src e.dst hs hFt hEq.symm



end HyperbolicBugma.PackedGoalPlacement
