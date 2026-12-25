import CompactIndexCore
namespace HyperbolicBugma.GlobalTransport
set_option maxRecDepth 10000
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.RoomSweep
theorem compact_frame_at {n l b p : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    (hp : p<compactFrames.size) (hx : compactFrames[p]!.c0∈compactCore) :
    compactIndex n l b p<(pFrames n).size ∧
      (pFrames n)[compactIndex n l b p]!.c0=shift (lockFrame l b) compactFrames[p]!.c0 := by
  have hmem:=compact_lock_open hn hl hb hx
  have hsome:=(periodic_atlas_index n _).mpr hmem
  obtain ⟨i,he⟩:=Option.isSome_iff_exists.mp hsome
  have hix : compactIndex n l b p=i := by
    unfold compactIndex reindex
    rw [if_pos hp]
    change ((periodicAtlas n).index.get? (shift (lockFrame l b) compactFrames[p]!.c0)).getD _=_
    rw [he]
    rfl
  rw [hix]
  have hh:=indexed_center (fs:=pFrames n) he
  exact ⟨hh.1,hh.2.1⟩

/-- The real cell at every compact-lock slot exists in every periodic
depth; its actual four heading directions differ from the transformed
template headings by exactly one of eight dihedral reindexings. -/
theorem compact_frame_gauge {n l b p : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    (hp : p<compactFrames.size) (hx : compactFrames[p]!.c0∈compactCore) :
    ∃ j : Fin 4, ∃ rev : Bool,∀ d<4,
      (neighborsOf (pFrames n)[compactIndex n l b p]!)[d]! =
        shift (lockFrame l b) ((neighborsOf compactFrames[p]!)[gaugeDir j rev d]!) := by
  have h:=compact_frame_at hn hl hb hp hx
  have hsrc : gramValid compactFrames[p]! = true := by
    apply List.all_eq_true.mp compact_frames_gram
    rw [getElem!_pos compactFrames p hp]
    exact Array.mem_toList.mpr (Array.getElem_mem hp)
  have htgt : gramValid (pFrames n)[compactIndex n l b p]! = true := by
    apply List.all_eq_true.mp (periodic_gram n)
    rw [getElem!_pos (pFrames n) (compactIndex n l b p) h.1]
    have hh:=Array.mem_toList.mpr (Array.getElem_mem h.1)
    simpa [pFrames] using hh
  have hcomp:=compose_gram (F:=lockFrame l b) (H:=compactFrames[p]!) (lockFrame_gram (l:=l) hb) hsrc
  obtain ⟨j,rev,hg⟩:=dihedral_frame_neighbors (compose (lockFrame l b) compactFrames[p]!)
    (pFrames n)[compactIndex n l b p]! hcomp htgt h.2.symm
  refine ⟨j,rev,?_⟩
  intro d hd
  rw [hg d hd,neighbors_shift]
  have hlen : gaugeDir j rev d<(neighborsOf compactFrames[p]!).length := by simp [gaugeDir,neighborsOf]; omega
  rw [getElem!_pos ((neighborsOf compactFrames[p]!).map (shift (lockFrame l b))) (gaugeDir j rev d) (by simpa using hlen),
    List.getElem_map,getElem!_pos (neighborsOf compactFrames[p]!) (gaugeDir j rev d) hlen]

end HyperbolicBugma.GlobalTransport
