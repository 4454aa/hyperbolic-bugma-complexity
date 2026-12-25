import PackedEdgeQuery
import ProtectedRows
namespace HyperbolicBugma.PackedQueryExact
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

def queryChart (S : GridScale) (p : Point) : ChartMove :=
  chartShift (macroFrame p.1 (S.row p.2)) (fun x y he=>by
    have hh:=congrArg (inverseShift (macroFrame p.1 (S.row p.2))) he
    simpa only [inverseShift_shift_general _ _ (macro_valid p.1 (S.row p.2)).1] using hh)

def roleOf (lock : Bool) : SiteRole := if lock then .lock else .cross

theorem native_role (lock : Bool) : nativeLocal (roleOf lock)=nativeFrames lock := by cases lock <;> rfl

theorem prefix_role (lock : Bool) : prefixLocal (roleOf lock)=(List.finRange 4).flatMap (allPrefixFrames lock) := by cases lock <;> rfl

theorem arm_role {S : GridScale} (G : GridFamily S) (p : Point) (lock : Bool) (ds : List (Fin 4)) :
    armLocal G p (roleOf lock) ds=widen ((List.finRange 4).flatMap (G.device p.2 lock).arms) := by cases lock <;> rfl

theorem foreign_query_point {S : GridScale} {p t : Point} (hd : p≠t) {lock : Bool} {q v : Vec}
    (hq : queryLocal lock q) (hv : BoxTube S t.1 t.2 v) :
    (queryChart S p).pt q≠v := by
  have hgap:=box_pair_clear (show p.1≠t.1∨p.2≠t.2 from by
      rcases p with ⟨p1,p2⟩;rcases t with ⟨t1,t2⟩; simp_all [Prod.mk.injEq]; omega)
      (query_box (S:=S) (p:=p) hq) hv
  intro he
  change shift (macroFrame p.1 (S.row p.2)) q=v at he
  rw [he] at hgap
  exact hgap (close_mono hv.1 hv.1 (by decide) (by decide : (1:Int)≤4^9) (close_self _))

theorem edge_query_free {S : GridScale} (G : GridFamily S) (p t u : Point) {lock : Bool} {q : Vec}
    (hq : queryLocal lock q) {F : Frame} (hf : F∈edgeLocal G t u) :
    (queryChart S p).pt q≠F.c0 := by
  unfold edgeLocal at hf
  split at hf
  · exact widened_horizontal_query (G.horiz t.2) (i:=t.1) (p:=p) hq hf
  · split at hf
    · exact widened_vertical_query G t.1 t.2 (p:=p) hq hf
    · split at hf
      · exact widened_horizontal_query (G.horiz u.2) (i:=u.1) (p:=p) hq hf
      · exact widened_vertical_query G u.1 u.2 (p:=p) hq hf

theorem query_native_member {S : GridScale} {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} (hp : p∈sites hI B) {lock : Bool} (hrole : siteRole hI B p=roleOf lock)
    {F : Frame} (hf : F∈nativeFrames lock) :
    (queryChart S p).frm F∈nativeBase S hI B := by
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,?_⟩
  rw [hrole,native_role]
  exact List.mem_map.mpr ⟨F,hf,rfl⟩

theorem packed_query_exact {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} (hp : p∈sites hI B) {lock : Bool} (hrole : siteRole hI B p=roleOf lock)
    {q : Vec} (hq : queryLocal lock q) :
    q∈(nativeFrames lock).map Frame.c0 ↔
       (queryChart S p).pt q∈(packedAtlas G hI B).toList.map Frame.c0 := by
  constructor
  · intro h
    obtain ⟨F,hF,rfl⟩:=List.mem_map.mp h
    apply priority_centers.mpr
    exact Or.inl (List.mem_map.mpr ⟨(queryChart S p).frm F,query_native_member hI B hp hrole hF,rfl⟩)
  · intro h
    have hh:=priority_centers.mp h
    rcases hh with hn|he
    · obtain ⟨F,hF,hEq⟩:=List.mem_map.mp hn
      obtain ⟨t,_,ht⟩:=List.mem_flatMap.mp hF
      by_cases hpt:p=t
      · subst t
        rw [hrole,native_role] at ht
        obtain ⟨D,hD,rfl⟩:=List.mem_map.mp ht
        exact List.mem_map.mpr ⟨D,hD,(queryChart S p).inj _ _ hEq⟩
      · exact False.elim (foreign_query_point hpt hq (installed_native_box ht) hEq.symm)
    · obtain ⟨F,hF,hEq⟩:=List.mem_map.mp he
      simp only [List.flatten_append,List.mem_append] at hF
      rcases hF with (hF|hF)|hF
      · obtain ⟨fs,hfs,hFt⟩:=List.mem_flatten.mp hF
        obtain ⟨t,_,rfl⟩:=List.mem_map.mp hfs
        by_cases hpt:p=t
        · subst t
          rw [hrole,prefix_role] at hFt
          obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hFt
          exact own_prefix_query hq hD ((queryChart S p).inj _ _ hEq)
        · exact False.elim (foreign_query_point hpt hq (installed_prefix_box hFt) hEq.symm)
      · obtain ⟨fs,hfs,hFt⟩:=List.mem_flatten.mp hF
        obtain ⟨t,_,rfl⟩:=List.mem_map.mp hfs
        by_cases hpt:p=t
        · subst t
          rw [hrole,arm_role] at hFt
          obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hFt
          exact False.elim (own_arms_query_clear G hFar p.2 lock hq hD ((queryChart S p).inj _ _ hEq.symm))
        · exact False.elim (foreign_query_point hpt hq (installed_arm_box G t _ _ hFt) hEq.symm)
      · obtain ⟨fs,hfs,hFt⟩:=List.mem_flatten.mp hF
        obtain ⟨e,_,rfl⟩:=List.mem_map.mp hfs
        exact False.elim (edge_query_free G p e.src e.dst hq hFt hEq.symm)

end HyperbolicBugma.PackedQueryExact
