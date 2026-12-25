import PackedTemplateBounds
namespace HyperbolicBugma.PackedOutputBound
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.PackedWireList HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedStripSize HyperbolicBugma.PackedTemplateBounds
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.Periodic
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.CoefficientBound
open HyperbolicBugma.ReductionEncoding HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FermiStrongGridHorizontal
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.NativePrefixFrames HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.GramInverse HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.PackedLegalCenters HyperbolicBugma.CanonicalGaugeGeometry HyperbolicBugma.InputResolve
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.InputLength
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
attribute [local irreducible] templatePool nativeBase prefixExtras armExtras edgeExtras packedAtlas

theorem flatten_map {A D : Type} (xs : List A) (f:A→List D) :
    (xs.map f).flatten=xs.flatMap f := by induction xs <;> simp_all

theorem seven_arith (L M : Nat) : (7*L)*M = L*M+(L*M+4*L*M+L*M) := by
  rw [show (7:Nat)=1+1+4+1 by decide]
  simp only [Nat.add_mul,Nat.one_mul]
  ac_rfl

theorem atlas_size_bound {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) :
    (packedAtlas G hI B).size≤(7*(templatePool G w).length*(4*pathMax w))*(GadgetEncoding.encode I).length := by
  let L:=(templatePool G w).length
  let M:=(4*pathMax w)*(GadgetEncoding.encode I).length
  have hSites:=packed_sites_count hI B
  have hEdges:=packed_edges_count hI B
  have hBase : (nativeBase S hI B).length≤L*M := by
    unfold nativeBase
    apply Nat.le_trans (flatMap_length_bound (sites hI B) _ L (fun p hp=>?_)) (Nat.mul_le_mul_left L hSites)
    unfold install
    rw [List.length_map]
    exact local_native_length G w (packed_site_coords hI B hp).2 _
  have hPref : (prefixExtras S hI B).flatten.length≤L*M := by
    unfold prefixExtras
    rw [flatten_map]
    apply Nat.le_trans (flatMap_length_bound (sites hI B) _ L (fun p hp=>?_)) (Nat.mul_le_mul_left L hSites)
    unfold install
    rw [List.length_map]
    exact local_prefix_length G w (packed_site_coords hI B hp).2 _
  have hArm : (armExtras G hI B).flatten.length≤(4*L)*M := by
    unfold armExtras
    rw [flatten_map]
    apply Nat.le_trans (flatMap_length_bound (sites hI B) _ (4*L) (fun p hp=>?_)) (Nat.mul_le_mul_left (4*L) hSites)
    unfold install
    rw [List.length_map]
    exact local_arm_length G w (packed_site_coords hI B hp).2 _ _
      (by unfold activeSides; exact Nat.le_trans (List.length_filter_le _ _) (by decide))
  have hEdge : (edgeExtras G hI B).flatten.length≤L*M := by
    unfold edgeExtras
    rw [flatten_map]
    apply Nat.le_trans (flatMap_length_bound (allEdges hI B) _ L (fun e he=>?_)) (Nat.mul_le_mul_left L hEdges)
    obtain ⟨hp,hq⟩:=all_edges_at_sites hI B he
    exact local_edge_length G w (packed_site_coords hI B (unique_mem.mpr hp)).2 (packed_site_coords hI B (unique_mem.mpr hq)).2
  unfold packedAtlas
  have hh:=priority_bound (nativeBase S hI B) (prefixExtras S hI B ++ armExtras G hI B ++ edgeExtras G hI B)
  simp only [List.flatten_append,List.length_append] at hh
  have h7:=seven_arith L M
  change _≤(7*L*(4*pathMax w))*(GadgetEncoding.encode I).length
  rw [show (7*L*(4*pathMax w))*(GadgetEncoding.encode I).length=(7*L)*M by
    unfold M; rw [Nat.mul_assoc (7*L) (4*pathMax w) _]]
  rw [h7]
  exact Nat.le_trans hh (Nat.add_le_add hBase (Nat.add_le_add (Nat.add_le_add hPref hArm) hEdge))

theorem template_norm_bound (xs : List Frame) {F : Frame} (hf:F∈xs) :
    vn F.c0≤(xs.map (fun f=>vn f.c0)).sum := by
  induction xs with
  | nil=>simp at hf
  | cons H xs ih=>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hf with rfl|hf
    · omega
    · have hh:=ih hf; omega

noncomputable def localBits {S : GridScale} (G : GridFamily S) (w : Nat) : Nat :=
    ((templatePool G w).map (fun f=>vn f.c0)).sum+1

theorem template_bit_bound {S : GridScale} (G : GridFamily S) (w : Nat) {F : Frame} (hf:F∈templatePool G w) :
    vn F.c0<2^(localBits G w) := by
  have hh:=template_norm_bound _ hf
  unfold localBits
  have h : ∀ n:Nat,n<2^(n+1) := by
    intro n; induction n with
    | zero=>decide
    | succ n ih=>rw [Nat.pow_succ]; omega
  exact Nat.lt_of_le_of_lt hh (h _)

theorem macro_zero (i : Nat) : macroFrame i 0=eastFrame i := by
  unfold macroFrame
  exact compose_unit_right _

theorem packed_frame_repr {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {F : Frame} (hf:F∈(packedAtlas G hI B).toList) :
    ∃ i j D, i<168*I.devices.size ∧ j≤S.row (rowMax w) ∧
      D∈templatePool G w ∧ F=compose (macroFrame i j) D := by
  have rowMono : ∀ {a b : Nat},a≤b→S.row a≤S.row b := by
    intro a b h; unfold GridScale.row
    exact Nat.add_le_add_left (Nat.mul_le_mul_right S.step h) _
  unfold packedAtlas at hf
  rcases priority_subset hf with hn|he
  · unfold nativeBase at hn
    obtain ⟨p,hp,hF⟩:=List.mem_flatMap.mp hn
    obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hF
    obtain ⟨hi,hj⟩:=packed_site_coords hI B hp
    rcases local_native_template G p.2 (siteRole hI B p) with h|h
    · rw [h] at hD; simp at hD
    · exact ⟨p.1,S.row p.2,D,hi,rowMono hj,template_subset G w hj h hD,rfl⟩
  · simp only [List.flatten_append,List.mem_append] at he
    rcases he with (he|he)|he
    · obtain ⟨fs,hm,hF⟩:=List.mem_flatten.mp he
      unfold prefixExtras at hm
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
      obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hF
      obtain ⟨hi,hj⟩:=packed_site_coords hI B hp
      rcases local_prefix_template G p.2 (siteRole hI B p) with h|h
      · rw [h] at hD; simp at hD
      · exact ⟨p.1,S.row p.2,D,hi,rowMono hj,template_subset G w hj h hD,rfl⟩
    · obtain ⟨fs,hm,hF⟩:=List.mem_flatten.mp he
      unfold armExtras at hm
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
      obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hF
      obtain ⟨hi,hj⟩:=packed_site_coords hI B hp
      exact ⟨p.1,S.row p.2,D,hi,rowMono hj,local_arm_subset G w hj _ _ hD,rfl⟩
    · obtain ⟨fs,hm,hF⟩:=List.mem_flatten.mp he
      unfold edgeExtras at hm
      obtain ⟨e,he,rfl⟩:=List.mem_map.mp hm
      obtain ⟨hp,hq⟩:=all_edges_at_sites hI B he
      obtain ⟨hpi,hpj⟩:=packed_site_coords hI B (unique_mem.mpr hp)
      obtain ⟨hqi,hqj⟩:=packed_site_coords hI B (unique_mem.mpr hq)
      obtain ⟨i,D,hi,hd,heq⟩:=local_edge_repr G w hpj hqj hF
      refine ⟨i,0,D,by rcases hi with rfl|rfl <;> assumption,by omega,hd,?_⟩
      rw [macro_zero]; exact heq

theorem packed_coordinate_repr {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {F : Frame} (hf:F∈(packedAtlas G hI B).toList) :
    ∃ i j v, i+j≤(168+S.row (rowMax w))*((GadgetEncoding.encode I).length+1) ∧
      vn v<2^(localBits G w) ∧ F.c0=shift (macroFrame i j) v := by
  obtain ⟨i,j,D,hi,hj,hD,hF⟩:=packed_frame_repr G hI B hf
  have hN: I.devices.size≤(GadgetEncoding.encode I).length:=by
    have h:=(GadgetEncoding.encode_length_bounds hI).1; rw [GadgetEncoding.words_length] at h; omega
  refine ⟨i,j,D.c0,?_,template_bit_bound G w hD,congrArg Frame.c0 hF⟩
  have hrow : S.row (rowMax w)≤S.row (rowMax w)*((GadgetEncoding.encode I).length+1):=by
    have h:=Nat.mul_le_mul_left (S.row (rowMax w)) (show 1≤(GadgetEncoding.encode I).length+1 by omega)
    simpa only [Nat.mul_one] using h
  simp only [Nat.add_mul]
  omega

end HyperbolicBugma.PackedOutputBound
