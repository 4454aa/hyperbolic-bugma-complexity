import HaloGraph
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.CarrierProjection HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions
/-- Only the cells consumed by the chosen action, with the initial two
carrier roles retained. In particular a possible enemy in an unchosen
move does not prevent this action from having a clean lift. -/
def actionFootprint (g : Geometry) (p h d : Nat) : List Nat :=
  p::(step g p h).toList.map Prod.fst++(if d=0 then stepFootprint g p h else movedFootprint g p h d)

theorem actionFootprint_subset {g : Geometry} {p h d j : Nat} (hd : d<4)
    (hm : j∈actionFootprint g p h d) : j∈footprint g p h := by
  unfold actionFootprint at hm
  simp only [List.mem_cons,List.mem_append] at hm
  rcases hm with (rfl|ha)|hm
  · simp [footprint]
  · obtain ⟨⟨a,ah⟩,ha',he⟩:=List.mem_map.mp ha
    simp only [Prod.fst] at he
    subst j
    exact (footprint_forward (by simpa using ha' : step g p h=some (a,ah))).1
  · by_cases hd0 : d=0
    · simp [hd0] at hm; exact by simp [footprint,hm]
    · simp only [hd0,if_false] at hm
      have hdM : d∈([1,2,3]:List Nat) := by simp;omega
      simp only [footprint,List.mem_cons,List.mem_append,List.mem_flatMap]
      exact Or.inr ⟨d,by simpa using hdM,hm⟩

end HyperbolicBugma.HaloTransport
