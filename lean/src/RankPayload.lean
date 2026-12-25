import EdgeScratchSharp

namespace HyperbolicBugma.RankPayload
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep HyperbolicBugma.FullGeometry
open HyperbolicBugma.ContactBound HyperbolicBugma.EdgeScratch HyperbolicBugma.EdgeScratchSharp
open HyperbolicBugma.FullState HyperbolicBugma.FullRules

theorem findRank_bound (xs : List Root) (p : Root→Bool) :
    (xs.findIdx? p).getD xs.length≤xs.length := by
  cases h : xs.findIdx? p with
  | none => simp
  | some i =>
    obtain ⟨hi,_,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simpa using Nat.le_of_lt hi

theorem root_pair_count (xs : List (Vec×Root×Root)) :
    (xs.flatMap (fun (_,a,b)=>[a,b])).length=2*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => rcases x with ⟨v,a,b⟩; simp [ih]; omega

theorem ranked_payload (xs : List (Vec×Root×Root)) (e : CanonicalEvent)
    (he : e∈ranked xs) : e.rank≤2*xs.length ∧ e.rankEnd≤2*xs.length := by
  let cuts := sortRoots (xs.flatMap (fun (_,a,b)=>[a,b]))
  have hc := Nat.le_trans (sortRoots_length _) (Nat.le_of_eq (root_pair_count xs))
  change cuts.length≤2*xs.length at hc
  unfold ranked at he
  dsimp only at he
  obtain ⟨r,hr,he⟩ := List.mem_map.mp he
  rcases r with ⟨v,a,b⟩
  subst e
  exact ⟨Nat.le_trans (findRank_bound cuts (fun r=>cmp r a=0)) hc,
    Nat.le_trans (findRank_bound cuts (fun r=>cmp r b=0)) hc⟩

theorem sorted_preserves_ranks {n : Nat} (fs : Vector Frame n) (F : Frame)
    (xs : List CanonicalEvent) (e : Event n) (he : e∈sortedEvents fs F xs) :
    ∃ r∈xs, e.rank=r.rank ∧ e.rankEnd=r.rankEnd := by
  unfold sortedEvents at he
  dsimp only at he
  have he' := List.mem_mergeSort.mp he
  obtain ⟨r,hr,heq⟩ := List.mem_map.mp he'
  subst e
  obtain ⟨x,hx,hxr⟩ := List.mem_map.mp hr
  refine ⟨x,hx,?_⟩
  subst r
  exact ⟨rfl,rfl⟩

def maxEvents (n : Nat) := max 144 (20*(4*n+1))

theorem exactSweep_rank_bound {n : Nat} (fs : Vector Frame n) (p : Fin n)
    (d h : Facing) (k : Nat) (e : Event n) (he : e∈exactSweep fs p d h k) :
    e.rank≤2*maxEvents n ∧ e.rankEnd≤2*maxEvents n := by
  unfold exactSweep at he
  dsimp only at he
  split at he
  · rename_i hk
    obtain ⟨r,hr,h1,h2⟩ := sorted_preserves_ranks fs _ _ e he
    have H := ranked_payload (shortWork k).items r hr
    have H' := short_bound_sharp ⟨k,by omega⟩
    unfold shortEvents at H'
    rw [ranked_length] at H'
    change (shortWork k).items.length≤144 at H'
    have Hmax : 144≤maxEvents n := Nat.le_max_left ..
    omega
  · obtain ⟨r,hr,h1,h2⟩ := sorted_preserves_ranks fs _ _ e he
    have H := ranked_payload (longWork fs (base fs[p] d h) k).items r hr
    have H' := long_items_bound fs (base fs[p] d h) k
    have Hmax : 20*(4*n+1)≤maxEvents n := Nat.le_max_right ..
    omega

end HyperbolicBugma.RankPayload
