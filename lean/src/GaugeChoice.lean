import GaugeDirections
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic

def chooseGauge (F G : Frame) (rev : Bool) : Fin 4 :=
  ((List.finRange 4).find? (fun j=>G==compose F (dihedralFrame j rev))).getD 0

theorem chooseGauge_correct (F G : Frame) (rev : Bool)
    (h : ∃ j : Fin 4,G=compose F (dihedralFrame j rev)) :
    G=compose F (dihedralFrame (chooseGauge F G rev) rev) := by
  obtain ⟨j,hj⟩:=h
  unfold chooseGauge
  cases he : (List.finRange 4).find? (fun j=>G==compose F (dihedralFrame j rev)) with
  | none=>
    have hm : ∀ j : Fin 4,j∈List.finRange 4 := by decide
    have hh:=List.find?_eq_none.mp he j (hm j)
    simp [hj] at hh
  | some k=>
    have hh:=List.find?_some he
    simpa only [Option.getD_some,beq_iff_eq] using hh

end HyperbolicBugma.GlobalGeometry
