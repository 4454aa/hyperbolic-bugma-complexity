import CenteredTransport

namespace HyperbolicBugma.CenteredBalls
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.StraightFrames HyperbolicBugma.GramInverse
open HyperbolicBugma.CoefficientBound HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness HyperbolicBugma.BoundedCenterSearch HyperbolicBugma.CenterLattice HyperbolicBugma.AllCenters

/-- The actual finite ball in the game lattice centered on a word
    frame. Its cardinality bound is uniform in the word itself. -/
def ballAt (ds : List (Fin 4)) (M : Nat) : List Vec :=
  (candidates M).map (shift (follow origin ds))

theorem ballAt_spec {ds : List (Fin 4)} {M : Nat} {v : Vec} :
    v∈ballAt ds M ↔ dot v v=Phi.one ∧ v.k.positive=true ∧
      ((dot (follow origin ds).c0 v).sub ⟨M,0⟩).positive=false := by
  unfold ballAt
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
    obtain ⟨hn,hp,hM⟩:=candidate_spec.mp hu
    obtain ⟨hn',hp'⟩:=shift_word_sheet ds hn hp
    refine ⟨hn',hp',?_⟩
    have hEq : invWords ds (shift (follow origin ds) u)=u := by
      have hg := (follow_frame_valid origin ds origin_gram origin_det).1
      apply shift_inj_frame _ hg
      rw [invWords_right]
    rw [←invWords_time,hEq]
    exact hM
  · rintro ⟨hn,hp,hM⟩
    have hs:=inv_word_sheet ds v hn hp
    have hm : invWords ds v∈candidates M := by
      apply candidate_spec.mpr
      exact ⟨hs.1,hs.2,by rwa [invWords_time]⟩
    exact List.mem_map.mpr ⟨_,hm,invWords_right ds v⟩

theorem ballAt_length (ds : List (Fin 4)) (M : Nat) :
    (ballAt ds M).length≤(2*bound M+1)^6 := by
  simp [ballAt,candidate_length]

end HyperbolicBugma.CenteredBalls
