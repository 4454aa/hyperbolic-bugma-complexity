import GuardGeometry
namespace HyperbolicBugma.GuardGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep

theorem centersSet_eq (xs : List Vec) :
    centersSet xs=xs.foldl (fun h x=>h.insert x) ({} : Std.HashSet Vec) := by
  simp [centersSet,← List.forIn_eq_foldlM,Id.run]

theorem contains_fold (xs : List Vec) (m : Std.HashSet Vec) (x : Vec) :
    (xs.foldl (fun h z=>h.insert z) m).contains x=(m.contains x || xs.contains x) := by
  induction xs generalizing m with
  | nil=>simp
  | cons z zs ih =>
    rw [List.foldl_cons,ih]
    simp only [Std.HashSet.contains_insert,List.contains_cons]
    have hcomm : (z==x)=(x==z) := by
      by_cases h : z=x
      · simp [h]
      · have h' : x≠z := Ne.symm h
        have a : (z==x)=false := by simpa using h
        have b : (x==z)=false := by simpa using h'
        rw [a,b]
    rw [hcomm]
    cases (m.contains x) <;> cases (x==z) <;> simp

theorem centersSet_contains (xs : List Vec) (x : Vec) :
    (centersSet xs).contains x=xs.contains x := by
  rw [centersSet_eq,contains_fold]
  simp

theorem centersSet_toList (xs : List Vec) (x : Vec) :
    x∈(centersSet xs).toList ↔ x∈xs := by
  rw [← List.contains_iff_mem,Std.HashSet.contains_toList,centersSet_contains,List.contains_iff_mem]

theorem query_member {fs : List Frame} {rad : Nat} {F : Frame} (hF : F∈fs)
    {v : Vec} (hv : v∈(ball origin rad).map Frame.c0) :
    shift F v∈queryPoints fs rad := by
  unfold queryPoints
  apply (centersSet_toList _ _).mpr
  exact List.mem_flatMap.mpr ⟨F,hF,List.mem_map.mpr ⟨v,hv,rfl⟩⟩

theorem wall_member {fs : List Frame} {tails : List (List Frame)} {cutoff rad : Nat}
    {z : Vec} (hz : z∈queryPoints (activeFrames fs tails cutoff) rad)
    (hw : z∉fs.map Frame.c0) : z∈wallPoints fs tails cutoff rad := by
  unfold wallPoints
  apply List.mem_filter.mpr
  refine ⟨hz,?_⟩
  rw [centersSet_contains]
  simp [List.contains_iff_mem,hw]

end HyperbolicBugma.GuardGeometry
