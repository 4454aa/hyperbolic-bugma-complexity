import CoefficientBound

/-! Space-bounded coordinate resolution by depth-first enumeration. This
replaces the greedy resolver in the upper-bound argument if necessary:
time may be exponential, but only the currently explored direction word
and frames are stored. The geometric word-length versus input-bit-length
statement remains a separate theorem about the actual regular tiling. -/
namespace HyperbolicBugma.AddressSearch
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport
open HyperbolicBugma.CoefficientBound

def explore (target : Vec) : Nat → Frame → Option Frame
  | 0,f => if f.c0==target then some f else none
  | fuel+1,f => if f.c0==target then some f else
    (List.finRange 4).findSome? (fun d => explore target fuel (nextFrame f d.val))

theorem explore_sound {target : Vec} {fuel : Nat} {f q : Frame}
    (h : explore target fuel f=some q) :
    ∃ ds : List (Fin 4), ds.length≤fuel ∧ follow f ds=q ∧ q.c0=target := by
  induction fuel generalizing f q with
  | zero =>
    simp [explore] at h
    exact ⟨[],by simp,h.2,h.2.symm ▸ h.1⟩
  | succ k ih =>
    simp [explore] at h
    split at h
    · rename_i he
      have hq : f=q := Option.some.inj h
      exact ⟨[],by simp,hq,hq.symm ▸ he⟩
    · obtain ⟨d,_,hd⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨ds,hlen,hf,ht⟩ := ih hd
      exact ⟨d::ds,by simp; omega,hf,ht⟩

theorem explore_complete {target : Vec} {fuel : Nat} {f : Frame}
    (ds : List (Fin 4)) (hds : ds.length≤fuel) (ht : (follow f ds).c0=target) :
    (explore target fuel f).isSome=true := by
  induction fuel generalizing f ds with
  | zero =>
    cases ds with
    | nil => simp [follow] at ht; simp [explore,ht]
    | cons d ds => simp at hds
  | succ k ih =>
    unfold explore
    split
    · rfl
    · rename_i hn
      cases ds with
      | nil => simp [follow] at ht; exact False.elim (hn (by simp [ht]))
      | cons d ds =>
        have hlen : ds.length≤k := by simp at hds; omega
        have H := ih (f:=nextFrame f d.val) ds hlen ht
        apply List.findSome?_isSome_iff.mpr
        have hm : ∀ d : Fin 4, d∈List.finRange 4 := by decide
        exact ⟨d,hm d,H⟩

theorem explore_correct (target : Vec) (fuel : Nat) :
    (explore target fuel origin).isSome=true ↔
      ∃ ds : List (Fin 4), ds.length≤fuel ∧ (follow origin ds).c0=target := by
  constructor
  · intro h
    cases he : explore target fuel origin with
    | none => simp [he] at h
    | some q =>
      obtain ⟨ds,hlen,hf,hq⟩ := explore_sound he
      exact ⟨ds,hlen,hf ▸ hq⟩
  · rintro ⟨ds,hlen,hq⟩
    exact explore_complete ds hlen hq

theorem explore_coefficient_bound {target : Vec} {fuel : Nat} {f : Frame}
    (h : explore target fuel origin=some f) :
    fn f < 2^(4*fuel+2) := by
  obtain ⟨ds,hlen,he,_⟩ := explore_sound h
  subst f
  exact Nat.lt_of_lt_of_le (follow_binary_growth ds) (Nat.pow_le_pow_right (by decide) (by omega))

end HyperbolicBugma.AddressSearch
