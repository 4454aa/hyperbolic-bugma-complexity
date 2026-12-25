import AtlasAssembly
namespace HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.AtlasAssembly

theorem insert_preserves {xs : List Frame} {f z:Frame} (H:z∈xs) : z∈insertFrame xs f := by
  unfold insertFrame
  split
  · exact H
  · exact List.mem_append.mpr (Or.inl H)

theorem union_preserves {xs ys:List Frame} {z:Frame} (H:z∈xs) : z∈unionFrames xs ys := by
  rw [unionFrames_eq]
  induction ys generalizing xs with
  | nil=>exact H
  | cons y ys ih=>
    simp only [List.foldl_cons]
    exact ih (insert_preserves H)

/-- Native device charts are placed before widening the corridors.
Their exact oriented frames are retained; an overlapping wide ball
may use any other gauge without changing the original protected chart. -/
def priorityAtlas (base:List Frame) (extras:List (List Frame)) : Array Frame :=
  (unionFrames base extras.flatten).toArray

theorem priority_nodup {base:List Frame} {extras:List (List Frame)}
    (H:(base.map Frame.c0).Nodup) : ((priorityAtlas base extras).toList.map Frame.c0).Nodup := by
  simpa only [priorityAtlas,List.toList_toArray] using (union_nodup H : ((unionFrames base extras.flatten).map Frame.c0).Nodup)

theorem priority_centers {base:List Frame} {extras:List (List Frame)} {v:Vec} :
    v∈(priorityAtlas base extras).toList.map Frame.c0↔v∈base.map Frame.c0∨v∈extras.flatten.map Frame.c0 := by
  simp only [priorityAtlas,List.toList_toArray,union_centers]

theorem priority_bound (base:List Frame) (extras:List (List Frame)) :
    (priorityAtlas base extras).size≤base.length+extras.flatten.length := by
  simpa only [priorityAtlas,List.size_toArray] using union_size base extras.flatten

theorem priority_subset {base:List Frame} {extras:List (List Frame)} {f:Frame}
    (H:f∈(priorityAtlas base extras).toList) : f∈base∨f∈extras.flatten := by
  exact union_subset (by simpa only [priorityAtlas,List.toList_toArray] using H)

theorem priority_preserves {base:List Frame} {extras:List (List Frame)} {f:Frame} (H:f∈base) :
    f∈(priorityAtlas base extras).toList := by
  simpa only [priorityAtlas,List.toList_toArray] using (union_preserves (ys:=extras.flatten) H)

/-- The geometric assembly only has to verify exact open-center
membership on each protected query set. It need not align local
gauges of the added empty overlap balls. -/
theorem priority_embed {base:List Frame} {extras:List (List Frame)}
    {A:ChartMove} {fs:Array Frame} {Q:Vec→Prop}
    (Hb:(base.map Frame.c0).Nodup)
    (Hs:(fs.toList.map Frame.c0).Nodup)
    (Hmem:∀ x,Q x→(x∈fs.toList.map Frame.c0↔A.pt x∈base.map Frame.c0∨A.pt x∈extras.flatten.map Frame.c0))
    (Hcopy:∀ F∈fs.toList,Q F.c0→A.frm F∈base) :
    ProtectedEmbed A fs (priorityAtlas base extras) Q := by
  refine ⟨Hs,priority_nodup Hb,?_,?_⟩
  · intro x hx
    exact (Hmem x hx).trans priority_centers.symm
  · intro F hf hq
    exact priority_preserves (Hcopy F hf hq)

end HyperbolicBugma.PriorityAtlas
