import FullAtlasStepLaws
import FermiWindowAtlas
namespace HyperbolicBugma.AtlasAssembly
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.GramInverse HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasStepLaws
open HyperbolicBugma.Game HyperbolicBugma.HaloTransport HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep

theorem frameIndex_iff {xs:List Frame} {v:Vec} :
    (frameIndex xs v).isSome=true↔v∈xs.map Frame.c0 := by
  unfold frameIndex
  constructor
  · intro H
    obtain ⟨j,hj⟩:=Option.isSome_iff_exists.mp H
    obtain ⟨hj,hx,_⟩:=List.findIdx?_eq_some_iff_getElem.mp hj
    exact List.mem_map.mpr ⟨xs[j],List.getElem_mem hj,of_decide_eq_true hx⟩
  · intro H
    obtain ⟨x,hx,he⟩:=List.mem_map.mp H
    cases hf:xs.findIdx? (fun f=>decide (f.c0=v)) with
    | none=>
      have hn:=List.findIdx?_eq_none_iff.mp hf x hx
      simp [he] at hn
    | some j=>rfl

def insertFrame (xs:List Frame) (f:Frame) : List Frame :=
  if (frameIndex xs f.c0).isSome then xs else xs++[f]

theorem insert_mem_center {xs:List Frame} {f:Frame} {v:Vec} :
    v∈(insertFrame xs f).map Frame.c0 ↔ v∈xs.map Frame.c0∨v=f.c0 := by
  unfold insertFrame
  split
  · rename_i H
    constructor
    · exact Or.inl
    · rintro (h|rfl)
      · exact h
      · exact frameIndex_iff.mp H
  · simp

theorem insert_subset {xs:List Frame} {f z:Frame}
    (h:z∈insertFrame xs f) : z∈xs∨z=f := by
  unfold insertFrame at h
  split at h
  · exact Or.inl h
  · simpa using h

theorem insert_nodup {xs:List Frame} {f:Frame}
    (H:(xs.map Frame.c0).Nodup) : ((insertFrame xs f).map Frame.c0).Nodup := by
  unfold insertFrame
  split
  · exact H
  · rename_i hf
    have hn: f.c0∉xs.map Frame.c0:=fun h=>hf (frameIndex_iff.mpr h)
    rw [List.map_append,List.map_singleton]
    generalize hxs:xs.map Frame.c0=ys at H hn ⊢
    clear hxs
    induction ys with
    | nil=>simp
    | cons a as ih=>
      rw [List.nodup_cons] at H
      rw [List.mem_cons] at hn
      have hn1 : f.c0≠a := fun he=>hn (Or.inl he)
      have hn2 : f.c0∉as := fun he=>hn (Or.inr he)
      simp only [List.cons_append,List.nodup_cons,List.mem_append,List.mem_singleton]
      exact ⟨fun h=>h.elim H.1 (fun he=>hn1 he.symm),ih H.2 hn2⟩

theorem insert_size (xs:List Frame) (f:Frame) : (insertFrame xs f).length≤xs.length+1 := by
  unfold insertFrame
  split <;> simp

theorem unionFrames_eq (xs ys:List Frame) : unionFrames xs ys=ys.foldl insertFrame xs := rfl

theorem union_centers {xs ys:List Frame} {v:Vec} :
    v∈(unionFrames xs ys).map Frame.c0↔v∈xs.map Frame.c0∨v∈ys.map Frame.c0 := by
  rw [unionFrames_eq]
  induction ys generalizing xs with
  | nil=>simp
  | cons y ys ih=>
    simp only [List.foldl_cons,ih,insert_mem_center,List.map_cons,List.mem_cons]
    exact or_assoc

theorem union_subset {xs ys:List Frame} {z:Frame}
    (h:z∈unionFrames xs ys) : z∈xs∨z∈ys := by
  rw [unionFrames_eq] at h
  induction ys generalizing xs with
  | nil=>exact Or.inl h
  | cons y ys ih=>
    rcases ih h with h|h
    · rcases insert_subset h with h|rfl
      · exact Or.inl h
      · exact Or.inr (by simp)
    · exact Or.inr (by simp [h])

theorem union_nodup {xs ys:List Frame} (H:(xs.map Frame.c0).Nodup) :
    ((unionFrames xs ys).map Frame.c0).Nodup := by
  rw [unionFrames_eq]
  induction ys generalizing xs with
  | nil=>exact H
  | cons y ys ih=>exact ih (insert_nodup H)

theorem union_size (xs ys:List Frame) : (unionFrames xs ys).length≤xs.length+ys.length := by
  rw [unionFrames_eq]
  induction ys generalizing xs with
  | nil=>simp
  | cons y ys ih=>
    simp only [List.foldl_cons,List.length_cons]
    have h:=ih (insertFrame xs y)
    have he:=insert_size xs y
    omega

def assembled (chunks:List (List Frame)) : Array Frame := (unionFrames [] chunks.flatten).toArray

theorem assembled_bound (chunks:List (List Frame)) :
    (assembled chunks).size≤chunks.flatten.length := by
  simpa [assembled] using union_size [] chunks.flatten

theorem assembled_nodup (chunks:List (List Frame)) :
    ((assembled chunks).toList.map Frame.c0).Nodup := by
  simpa [assembled] using union_nodup (ys:=chunks.flatten) (xs:=[]) (by simp)

theorem assembled_centers {chunks:List (List Frame)} {v:Vec} :
    v∈(assembled chunks).toList.map Frame.c0↔v∈chunks.flatten.map Frame.c0 := by
  simpa [assembled] using (union_centers (xs:=[]) (ys:=chunks.flatten) (v:=v))

theorem assembled_gram {chunks:List (List Frame)}
    (H:∀ F∈chunks.flatten,gramValid F=true) {p:Nat} (hp:p<(assembled chunks).size) :
    gramValid (assembled chunks)[p]! = true := by
  have hm:(assembled chunks)[p]!∈(assembled chunks).toList:=by
    rw [getElem!_pos (assembled chunks) p hp]
    exact Array.getElem_mem_toList _
  have hm':(assembled chunks)[p]!∈unionFrames [] chunks.flatten:=by simpa [assembled] using hm
  exact H _ ((union_subset hm').resolve_left (by simp))

theorem assembled_det {chunks:List (List Frame)}
    (H:∀ F∈chunks.flatten,det F=Phi.one) {p:Nat} (hp:p<(assembled chunks).size) :
    det (assembled chunks)[p]! = Phi.one := by
  have hm:(assembled chunks)[p]!∈(assembled chunks).toList:=by
    rw [getElem!_pos (assembled chunks) p hp]
    exact Array.getElem_mem_toList _
  have hm':(assembled chunks)[p]!∈unionFrames [] chunks.flatten:=by simpa [assembled] using hm
  exact H _ ((union_subset hm').resolve_left (by simp))

/-- Actual full map geometry of the union of all chosen local frame
chunks satisfies the original input geometry laws by construction.
Deduplication uses exact centers and retains a genuine oriented frame;
it is never a geometric approximation. -/
theorem assembled_step_laws {chunks:List (List Frame)}
    (Hpos:0<(assembled chunks).size)
    (Hg:∀ F∈chunks.flatten,gramValid F=true)
    (Hd:∀ F∈chunks.flatten,det F=Phi.one) :
    StepLaws (fullG (assembled chunks)) :=
  full_step_laws Hpos (assembled_nodup chunks) (fun p hp=>assembled_gram Hg hp) (fun p hp=>assembled_det Hd hp)

end HyperbolicBugma.AtlasAssembly

namespace HyperbolicBugma.AtlasAssembly
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.GlobalGeometry

theorem assembled_subset {chunks:List (List Frame)} {F:Frame}
    (H:F∈(assembled chunks).toList) : F∈chunks.flatten := by
  have H':F∈unionFrames [] chunks.flatten:=by simpa [assembled] using H
  exact (union_subset H').resolve_left (by simp)

/-- An exact protected local window is embedded in the deterministic
global union. The global geometric argument only has to supply finite
membership and consistent frame orientation on its protected centers. -/
theorem assembled_embed {chunks:List (List Frame)} {A:ChartMove} {fs:Array Frame}
    {Q:Vec→Prop} (Hnd:(fs.toList.map Frame.c0).Nodup)
    (Hmem:∀ x,Q x→(x∈fs.toList.map Frame.c0 ↔ A.pt x∈chunks.flatten.map Frame.c0))
    (Hcopy:∀ F∈fs.toList,Q F.c0→A.frm F∈chunks.flatten)
    (Hunique:∀ F∈fs.toList,Q F.c0→∀ T∈chunks.flatten,T.c0=(A.frm F).c0→T=A.frm F) :
    ProtectedEmbed A fs (assembled chunks) Q := by
  refine ⟨Hnd,assembled_nodup chunks,?_,?_⟩
  · intro x hq
    exact (Hmem x hq).trans assembled_centers.symm
  · intro F hf hq
    have hf':(A.frm F).c0∈chunks.flatten.map Frame.c0:=List.mem_map.mpr ⟨A.frm F,Hcopy F hf hq,rfl⟩
    obtain ⟨T,hT,hEq⟩:=List.mem_map.mp (assembled_centers.mpr hf')
    have he:=Hunique F hf hq T (assembled_subset hT) hEq
    exact he ▸ hT

end HyperbolicBugma.AtlasAssembly
