import MoveChoicesChart
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic

theorem move_member {A : Atlas} {goal p h w d v : Nat}
    (hm : (d,v)∈moveChoices A goal p h w) :
    d<4 ∧ (fastStep A p h d=some v ∨ v=w) := by
  unfold moveChoices at hm
  obtain ⟨e,he,hb⟩:=List.mem_flatMap.mp hm
  have he4 := List.mem_range.mp he
  cases hs : fastStep A p h e <;> by_cases hg : A.rows[p]!.links[(h+e)%4]! = some goal
  · simp [hs,hg,Option.map,Option.toList] at hb
    exact ⟨by omega,Or.inr hb.2⟩
  · simp [hs,hg,Option.map,Option.toList] at hb
    exact ⟨by omega,Or.inr hb.2.2⟩
  · rename_i i
    simp [hs,hg,Option.map,Option.toList] at hb
    rcases hb with heq|heq
    · obtain ⟨rfl,rfl⟩:=heq
      exact ⟨he4,Or.inl hs⟩
    · exact ⟨by omega,Or.inr heq.2⟩
  · rename_i i
    simp [hs,hg,Option.map,Option.toList] at hb
    rcases hb with heq|heq
    · obtain ⟨rfl,rfl⟩:=heq
      exact ⟨he4,Or.inl hs⟩
    · exact ⟨by omega,Or.inr heq.2.2⟩

theorem fastStep_target_window {kind : WindowKind} {p h d v : Nat}
    (hp : p<(pFrames 4).size) (hh : h<4) (hd : d<4)
    (hq : ∀ x∈queries refAtlas (4*p+h),kind.query x)
    (hs : fastStep refAtlas p h d=some v) :
    v/4<(pFrames 4).size ∧ kind.query (pFrames 4)[v/4]!.c0 := by
  obtain ⟨q,he,hv,hq'⟩:=fastStep_source_target (fs:=pFrames 4) hp hs
  rw [hv]
  refine ⟨hq',?_⟩
  have hi : (h+d)%4<refAtlas.rows[p]!.adjacent.length := by
    change (h+d)%4<(fromFrames (pFrames 4)).rows[p]!.adjacent.length
    rw [row_adj_len (pFrames 4) p hp];omega
  have hlink := row_link_lookup (pFrames 4) p hp (show (h+d)%4<4 by omega)
  rw [he] at hlink
  have hc:=indexed_center (fs:=pFrames 4) hlink.symm
  rw [hc.2.1]
  exact hq _ (query_adjacent refAtlas p h hh (by
    change refAtlas.rows[p]!.adjacent[(h+d)%4]!∈refAtlas.rows[p]!.adjacent
    rw [getElem!_pos refAtlas.rows[p]!.adjacent ((h+d)%4) hi]
    exact List.getElem_mem hi))

theorem move_member_window {kind : WindowKind} {T : Network} (hT : periodicReference=some T)
    {u d v : Nat} (hu : u<special T) (hquery : ∀ x∈queries refAtlas u,kind.query x)
    (hm : (d,v)∈T.base[u]!) :
    v=win T ∨ (v<special T ∧ kind.query (pFrames 4)[v/4]!.c0) := by
  rw [periodic_special (buildPeriodic_reference hT)] at hu
  have hp : u/4<(pFrames 4).size := by omega
  have hh : u%4<4 := by omega
  have he : 4*(u/4)+u%4=u := by omega
  have hb := periodic_base (buildPeriodic_reference hT) hp hh
  rw [he] at hb
  rw [hb] at hm
  obtain ⟨hd,hs⟩:=move_member hm
  rcases hs with hs|hs
  · have hw:=fastStep_target_window hp hh hd (by simpa only [he] using hquery) hs
    right
    rw [periodic_special (buildPeriodic_reference hT)]
    exact ⟨by omega,hw.2⟩
  · exact Or.inl hs

end HyperbolicBugma.GlobalTransport
