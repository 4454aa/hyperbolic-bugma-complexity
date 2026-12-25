import AtlasLookup
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomTransport

theorem list_index_unique {α : Type} {xs : List α} (hn : xs.Nodup) {i j : Nat} {x : α}
    (hi : xs[i]?=some x) (hj : xs[j]?=some x) : i=j := by
  induction xs generalizing i j with
  | nil=>simp at hi
  | cons a xs ih=>
    rw [List.nodup_cons] at hn
    cases i with
    | zero=>
      simp at hi
      subst a
      cases j with
      | zero=>rfl
      | succ j=>
        rw [List.getElem?_cons_succ] at hj
        exact False.elim (hn.1 (List.mem_of_getElem? hj))
    | succ i=>
      rw [List.getElem?_cons_succ] at hi
      cases j with
      | zero=>
        simp at hj
        subst a
        exact False.elim (hn.1 (List.mem_of_getElem? hi))
      | succ j=>
        rw [List.getElem?_cons_succ] at hj
        exact congrArg Nat.succ (ih hn.2 hi hj)

theorem array_center_inj {fs : Array Frame} (hn : (fs.toList.map Frame.c0).Nodup)
    {i j : Nat} (hi : i<fs.size) (hj : j<fs.size) (h : fs[i]!.c0=fs[j]!.c0) : i=j := by
  have hi' : (fs.toList.map Frame.c0)[i]?=some fs[i]!.c0 := by
    rw [List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hi]
    simp [getElem!_pos fs i hi]
  have hj' : (fs.toList.map Frame.c0)[j]?=some fs[j]!.c0 := by
    rw [List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hj]
    simp [getElem!_pos fs j hj]
  rw [← h] at hj'
  exact list_index_unique hn hi' hj'

/-- Reindex a cell by its transformed exact address. Every unmatched
source slot is assigned a distinct out-of-range code, so the map is a
true total injection on Nat even when only a local region is embedded. -/
def reindex (fs ts : Array Frame) (g : Vec→Vec) (i : Nat) : Nat :=
  if i<fs.size then ((fromFrames ts).index.get? (g fs[i]!.c0)).getD (ts.size+i)
  else ts.size+i

theorem reindex_cases (fs ts : Array Frame) (g : Vec→Vec) (i : Nat) :
    reindex fs ts g i=ts.size+i ∨
    ∃ j, i<fs.size ∧ j<ts.size ∧ reindex fs ts g i=j ∧ ts[j]!.c0=g fs[i]!.c0 := by
  unfold reindex
  by_cases hi : i<fs.size
  · simp only [hi,if_true]
    cases hh : (fromFrames ts).index.get? (g fs[i]!.c0) with
    | none=>exact Or.inl rfl
    | some j=>
      have h := indexed_center hh
      exact Or.inr ⟨j,True.intro,h.1,rfl,h.2.1⟩
  · simp [hi]

theorem reindex_injective {fs ts : Array Frame} {g : Vec→Vec}
    (hn : (fs.toList.map Frame.c0).Nodup) (hg : ∀ x y,g x=g y→x=y) :
    ∀ i j,reindex fs ts g i=reindex fs ts g j→i=j := by
  intro i j he
  rcases reindex_cases fs ts g i with hi|⟨a,hi,ha,hia,hac⟩
  · rcases reindex_cases fs ts g j with hj|⟨b,hj,hb,hjb,hbc⟩
    · omega
    · omega
  · rcases reindex_cases fs ts g j with hj|⟨b,hj,hb,hjb,hbc⟩
    · omega
    · have hab : a=b := by omega
      have hh : g fs[i]!.c0=g fs[j]!.c0 := by rw [← hac,← hbc,hab]
      exact array_center_inj hn hi hj (hg _ _ hh)

theorem reindex_hit {fs ts : Array Frame} {g : Vec→Vec} {x : Vec} {i : Nat}
    (hi : (fromFrames fs).index.get? x=some i) {j : Nat}
    (hj : (fromFrames ts).index.get? (g x)=some j) : reindex fs ts g i=j := by
  have h:=indexed_center hi
  unfold reindex
  rw [if_pos h.1,h.2.1,hj]
  rfl

/-- A transported open-cell query is either missing on both sides or
returns the image of the unique original index. -/
theorem reindex_query {fs ts : Array Frame} {g : Vec→Vec} {x : Vec}
    (h : x∈fs.toList.map Frame.c0 ↔ g x∈ts.toList.map Frame.c0) :
    (fromFrames ts).index.get? (g x)=((fromFrames fs).index.get? x).map (reindex fs ts g) := by
  cases hs : (fromFrames fs).index.get? x with
  | none=>
    cases ht : (fromFrames ts).index.get? (g x) with
    | none=>rfl
    | some j=>
      have hm : g x∈ts.toList.map Frame.c0 := (fromFrames_index ts _).mp (by rw [ht];rfl)
      have hh := (fromFrames_index fs x).mpr (h.mpr hm)
      rw [hs] at hh
      contradiction
  | some i=>
    have hm : x∈fs.toList.map Frame.c0 := (fromFrames_index fs _).mp (by rw [hs];rfl)
    have hh := (fromFrames_index ts (g x)).mpr (h.mp hm)
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp hh
    rw [hj]
    change some j=some (reindex fs ts g i)
    rw [reindex_hit hs hj]

theorem reindex_frame {fs ts : Array Frame} {g : Vec→Vec} {mapF : Frame→Frame} {i : Nat}
    (hn : (ts.toList.map Frame.c0).Nodup) (hi : i<fs.size)
    (hc : (mapF fs[i]!).c0=g fs[i]!.c0)
    (hm : mapF fs[i]!∈ts.toList) :
    reindex fs ts g i<ts.size ∧ ts[reindex fs ts g i]! = mapF fs[i]! := by
  obtain ⟨j,hj,he⟩ := indexed_frame hn hm
  rw [hc] at hj
  have hj' := indexed_center hj
  have hr : reindex fs ts g i=j := by unfold reindex; rw [if_pos hi,hj]; rfl
  simpa [hr] using And.intro hj'.1 he

/-- The array row at an in-range slot is exactly the fast-row construction
from that slot's ordered frame and the atlas hash index. -/
theorem fastRow_at (fs : Array Frame) (i : Nat) (hi : i<fs.size) :
    (fromFrames fs).rows[i]! = fastRow fs (fromFrames fs).index i fs[i]! := by
  have hj : i<(fromFrames fs).rows.size := by simp [fromFrames]; exact hi
  rw [getElem!_pos (fromFrames fs).rows i hj,getElem!_pos fs i hi]
  simp [fromFrames,Array.getElem_map,Array.getElem_zipIdx]

end HyperbolicBugma.GlobalGeometry
