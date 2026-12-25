import PackedGoalNativeGap
import PackedGoalActualFast
namespace HyperbolicBugma.PackedModuleSizeLower
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedProtectedEmbed
open HyperbolicBugma.PackedGoalNativeGap HyperbolicBugma.PackedGoalLocal HyperbolicBugma.GoalSiteFacts
open HyperbolicBugma.PackedGoalPresence HyperbolicBugma.PackedGoalActualFast HyperbolicBugma.PackedGoalStock
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.SweepBound
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
attribute [local irreducible] packedAtlas nativeBase sourceFrames
attribute [local irreducible] HyperbolicBugma.LongLock.longGeometry HyperbolicBugma.CrossingTransport.crossingGeometry lockFrames crossFrames

theorem nodup_subset_length {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    {xs ys : List A} (hx:xs.Nodup) (hy:ys.Nodup) (hs:∀ x∈xs,x∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil=>simp
  | cons a xs ih=>
    obtain ⟨ha,hxt⟩:=List.nodup_cons.mp hx
    have hm:a∈ys:=hs a (by simp)
    have hyd:=List.Nodup.sublist (List.erase_sublist (a:=a) (l:=ys)) hy
    have hst : ∀ x∈xs,x∈ys.erase a := by
      intro x hx
      apply (List.Nodup.mem_erase_iff hy).mpr
      exact ⟨fun he=>ha (he ▸ hx),hs x (List.mem_cons_of_mem _ hx)⟩
    have h:=ih hxt hyd hst
    rw [List.length_erase_of_mem hm] at h
    have hpos:0<ys.length:=List.length_pos.mpr (fun he=>List.not_mem_nil (he ▸ hm))
    simp; omega

theorem native_source_length (lock : Bool) :
    (sourceFrames lock).size=(nativeFrames lock).length+2 := by
  cases lock <;> native_decide

theorem module_size_lower {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w)
    {p : Point} (hp:p∈sites hI B) {lock : Bool} (hr:siteRole hI B p=roleOf lock) :
    (sourceFrames lock).size≤(packedAtlas G hI B).size := by
  let xs:=install S p (nativeLocal (siteRole hI B p))
  let T:=macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)
  let e:=shift T goalEnemyFrame.c0
  let v:=shift T goalSupportFrame.c0
  have hn:(xs.map Frame.c0).Nodup:=by unfold xs; exact installed_native_nodup S p _
  have hev:e≠v:=by
    intro h
    have ht:=macro_valid (socketSite B .goal).1 (S.row (socketSite B .goal).2)
    have h':=congrArg (inverseShift T) h
    exact goal_local_checked.1 (by simpa only [e,v,inverseShift_shift_general T _ ht.1] using h')
  have nd : ((xs.map Frame.c0)++[e,v]).Nodup:=by
    change List.Pairwise (fun a b=>a≠b) _
    apply List.pairwise_append.mpr
    refine ⟨hn,by simp [hev],?_⟩
    intro a ha b hb
    obtain ⟨F,hF,rfl⟩:=List.mem_map.mp ha
    simp at hb
    rcases hb with rfl|rfl
    · exact native_no_goal hI B hF goalSmall.1
    · exact native_no_goal hI B hF goalSmall.2.1
  have hE: e∈(packedAtlas G hI B).toList.map Frame.c0:=
    goal_ball_present G hI B (goal_site_mem hI B) (goal_site_plain hI B) (goal_active hI B) goal_local_checked.2.2.2.2.1
  have hV: v∈(packedAtlas G hI B).toList.map Frame.c0:=
    goal_ball_present G hI B (goal_site_mem hI B) (goal_site_plain hI B) (goal_active hI B) goal_local_checked.2.2.2.2.2.1
  have hsub : ∀ x∈(xs.map Frame.c0)++[e,v],x∈(packedAtlas G hI B).toList.map Frame.c0 := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨F,hF,rfl⟩:=List.mem_map.mp hx
      unfold packedAtlas
      apply priority_centers.mpr
      left
      apply List.mem_map.mpr
      refine ⟨F,?_,rfl⟩
      unfold nativeBase
      exact List.mem_flatMap.mpr ⟨p,hp,hF⟩
    · simp at hx
      rcases hx with rfl|rfl
      · exact hE
      · exact hV
  have ht:((packedAtlas G hI B).toList.map Frame.c0).Nodup:=by
    unfold packedAtlas
    exact priority_nodup (native_base_nodup S hI B)
  have hh:=nodup_subset_length nd ht hsub
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,Array.length_toList] at hh
  unfold xs install at hh
  rw [List.length_map,hr,native_role] at hh
  rw [native_source_length]
  omega

theorem lock_module_size {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B) (hr:siteRole hI B p=.lock) :
    HyperbolicBugma.LongLock.longGeometry.rows.size≤(fullG (packedAtlas G hI B)).rows.size := by
  have h:=module_size_lower G hI B hp (lock:=true) hr
  rw [HyperbolicBugma.GlobalGeometry.lock_actual_rows,atlas_row_size,full_rows,atlas_row_size]
  change lockFrames.size≤(packedAtlas G hI B).size
  unfold sourceFrames at h
  simpa only [if_true,if_false,Bool.false_eq_true] using h

theorem cross_module_size {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p : Point} (hp:p∈sites hI B) (hr:siteRole hI B p=.cross) :
    HyperbolicBugma.CrossingTransport.crossingGeometry.rows.size≤(fullG (packedAtlas G hI B)).rows.size := by
  have h:=module_size_lower G hI B hp (lock:=false) hr
  rw [HyperbolicBugma.GlobalGeometry.crossing_actual_rows,atlas_row_size,full_rows,atlas_row_size]
  change crossFrames.size≤(packedAtlas G hI B).size
  unfold sourceFrames at h
  simpa only [if_true,if_false,Bool.false_eq_true] using h

end HyperbolicBugma.PackedModuleSizeLower
