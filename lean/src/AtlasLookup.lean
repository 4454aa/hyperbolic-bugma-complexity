import PeriodicAtlas
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.RoomTransport

theorem frame_unique {fs : List Frame} (hn : (fs.map Frame.c0).Nodup)
    {F H : Frame} (hF : F∈fs) (hH : H∈fs) (hc : F.c0=H.c0) : F=H := by
  induction fs with
  | nil => simp at hF
  | cons a fs ih =>
    simp only [List.map_cons,List.nodup_cons] at hn
    rcases List.mem_cons.mp hF with hFa|hFm
    · subst F
      rcases List.mem_cons.mp hH with hHa|hHm
      · exact hHa.symm
      · exact False.elim (hn.1 (List.mem_map.mpr ⟨H,hHm,hc.symm⟩))
    · rcases List.mem_cons.mp hH with hHa|hHm
      · subst H
        exact False.elim (hn.1 (List.mem_map.mpr ⟨F,hFm,hc⟩))
      · exact ih hn.2 hFm hHm

theorem indexed_center {fs : Array Frame} {x : Vec} {i : Nat}
    (h : (fromFrames fs).index.get? x=some i) :
    i<fs.size ∧ fs[i]!.c0=x ∧ fs[i]!∈fs.toList := by
  have hpair : (x,i)∈(fs.map Frame.c0).toList.zipIdx := index_sound h
  have hn : i<(fs.map Frame.c0).toList.length := by
    have hh:=List.snd_lt_of_mem_zipIdx hpair
    simpa using hh
  have hi : i<fs.size := by simpa using hn
  have hp := List.mk_mem_zipIdx_iff_getElem?.mp hpair
  have hs : (fs.toList.map Frame.c0)[i]?=some x := by simpa using hp
  have hc : fs[i]!.c0=x := by
    simp only [List.getElem?_map,List.getElem?_eq_getElem (by simpa using hi),Option.map_some,Option.some.injEq] at hs
    simpa [getElem!_pos fs i hi] using hs
  refine ⟨hi,hc,?_⟩
  rw [getElem!_pos fs i hi]
  exact Array.mem_toList.mpr (Array.getElem_mem hi)

theorem indexed_frame {fs : Array Frame} (hn : (fs.toList.map Frame.c0).Nodup)
    {F : Frame} (hF : F∈fs.toList) :
    ∃ i, (fromFrames fs).index.get? F.c0=some i ∧ fs[i]! = F := by
  have hp := (fromFrames_index fs F.c0).mpr (List.mem_map.mpr ⟨F,hF,rfl⟩)
  cases hi : (fromFrames fs).index.get? F.c0 with
  | none => rw [hi] at hp; contradiction
  | some i =>
    have hh := indexed_center hi
    exact ⟨i,rfl,frame_unique hn hh.2.2 hF hh.2.1⟩

/-- For the explicit periodic atlas all frame lookups resolve to the unique
frame from the symbolic slab list, not merely a coordinate with the right
center. -/
theorem periodic_indexed_frame (n : Nat) {F : Frame} (hF : F∈periodicFrames n) :
    ∃ i,(periodicAtlas n).index.get? F.c0=some i ∧ (periodicAtlas n).frames[i]! = F := by
  have hn : ((periodicFrames n).toArray.toList.map Frame.c0).Nodup := by
    simp only [List.toList_toArray,periodic_centers,map_nodup]
  exact indexed_frame hn (by simpa using hF)

end HyperbolicBugma.GlobalGeometry
