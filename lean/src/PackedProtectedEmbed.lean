import PackedQueryExact
namespace HyperbolicBugma.PackedProtectedEmbed
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.AtlasAssembly HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.ProtectedQueryCoverage
open HyperbolicBugma.GuardGeometry HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.SampleMargins
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan HyperbolicBugma.MacroWireRoute
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

def sourceFrames (lock : Bool) : Array Frame := if lock then lockFrames else crossFrames
def sentinels : List Frame := [HyperbolicBugma.CrossingTransport.sentinel,HyperbolicBugma.CrossingTransport.sentinelHeart]

theorem source_eq (lock : Bool) : (sourceFrames lock).toList=unionFrames (nativeFrames lock) sentinels := by cases lock <;> simp [sourceFrames,lockFrames,crossFrames,nativeFrames,sentinels]

theorem source_nodup (lock : Bool) : ((sourceFrames lock).toList.map Frame.c0).Nodup := by
  cases lock
  · exact crossing_nodup
  · exact lock_nodup

theorem sentinels_query_free {lock : Bool} {F : Frame} (hf : F∈sentinels) : ¬queryLocal lock F.c0 := by
  have h : ∀ lock : Bool, ∀ i : Fin 2,
      !( (if lock then lockQList19 else crossQList19).contains sentinels[i.val]!.c0)=true := by native_decide
  simp [sentinels] at hf
  rcases hf with rfl|rfl
  · intro hq
    have hh:=h lock 0
    have hmem : (if lock then lockQList19 else crossQList19).contains HyperbolicBugma.CrossingTransport.sentinel.c0=true:=by
      rw [List.contains_iff_mem]
      cases lock <;> simpa only [queryLocal,if_true,Bool.false_eq_true,if_false,lockQ19,crossQ19] using hq
    change !((if lock then lockQList19 else crossQList19).contains HyperbolicBugma.CrossingTransport.sentinel.c0)=true at hh
    simp [hmem] at hh
    exact hh (List.contains_iff_mem.mp hmem)
  · intro hq
    have hh:=h lock 1
    have hmem : (if lock then lockQList19 else crossQList19).contains HyperbolicBugma.CrossingTransport.sentinelHeart.c0=true:=by
      rw [List.contains_iff_mem]
      cases lock <;> simpa only [queryLocal,if_true,Bool.false_eq_true,if_false,lockQ19,crossQ19] using hq
    change !((if lock then lockQList19 else crossQList19).contains HyperbolicBugma.CrossingTransport.sentinelHeart.c0)=true at hh
    simp [hmem] at hh
    exact hh (List.contains_iff_mem.mp hmem)

theorem source_frame_query {lock : Bool} {F : Frame} (hF : F∈(sourceFrames lock).toList)
    (hq : queryLocal lock F.c0) : F∈nativeFrames lock := by
  rw [source_eq] at hF
  rcases union_subset hF with h|h
  · exact h
  · exact False.elim (sentinels_query_free h hq)

theorem source_query_iff {lock : Bool} {q : Vec} (hq : queryLocal lock q) :
    q∈(sourceFrames lock).toList.map Frame.c0 ↔ q∈(nativeFrames lock).map Frame.c0 := by
  constructor
  · intro h
    obtain ⟨F,hF,rfl⟩:=List.mem_map.mp h
    exact List.mem_map.mpr ⟨F,source_frame_query hF hq,rfl⟩
  · intro h
    rw [source_eq,union_centers]
    exact Or.inl h

/-- The concrete global packed strip, not a hypothetical assembly, is a
protected embedding of every lock and crossing query chart. -/
theorem packed_protected_embed {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} (hp : p∈sites hI B) {lock : Bool} (hr : siteRole hI B p=roleOf lock) :
    ProtectedEmbed (queryChart S p) (sourceFrames lock) (packedAtlas G hI B) (queryLocal lock) := by
  refine ⟨source_nodup lock,priority_nodup (native_base_nodup S hI B),?_,?_⟩
  · intro q hq
    exact (source_query_iff hq).trans (packed_query_exact G hFar hI B hp hr hq)
  · intro F hf hq
    apply priority_preserves
    exact query_native_member hI B hp hr (source_frame_query hf hq)

end HyperbolicBugma.PackedProtectedEmbed
