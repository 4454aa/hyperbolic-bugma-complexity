import GuardedScanSound
namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game HyperbolicBugma.ScanFrame

theorem accepted_id_nonzero {a : Entity} {h : Nat} {color : Option Nat}
    (ha : accepted a h color=true) : a.id≠0 := by
  intro he
  simp [accepted,heart,he] at ha

theorem scanAux_nonzero (s : State) (xs : List (Nat×Nat)) (color : Option Nat) :
    ∀ z∈scanAux s xs color,z.2.2≠0 := by
  induction xs generalizing color with
  | nil=>simp [scanAux]
  | cons p ps ih=>
    rcases p with ⟨q,h⟩
    rw [scanAux_unfold]
    by_cases ha : accepted s.cells[q]! h color=true
    · simp only [ha,if_true,List.mem_cons]
      intro z hz
      rcases hz with he|he
      · subst z; exact accepted_id_nonzero ha
      · by_cases ht : continues s.cells[q]! =true
        · simp only [ht,if_true] at he
          exact ih _ z he
        · simp [ht] at he
    · simp [ha]

theorem scan_nonzero (g : Geometry) (s : State) (p : Nat) :
    ∀ z∈scan g s p,z.2.2≠0 := by
  unfold scan
  dsimp only
  split
  · exact scanAux_nonzero _ _ _
  · simp

theorem stack_checked {R : Nat→Bool} {g : Geometry} {s : State} {p : Nat}
    (h : topScanCheck R g s p=true) :
    ∀ z∈scan g s p,z.2.1<4 ∧ z.2.2≠0 :=
  fun z hz=>⟨(top_support h z hz).2,scan_nonzero g s p z hz⟩

end HyperbolicBugma.GuardedScan
