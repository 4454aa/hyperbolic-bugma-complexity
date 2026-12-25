import OuterChartCore
import CenteredTransport
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.CenteredBalls

def wordRotation (h : Nat) : Frame :=
  ⟨unitK,rotate (h%4) unitX,rotate (h%4) unitY⟩

def pointTemplates : Array (List Vec) :=
  (Array.range 16).map (fun i=>wordPoints (wordRotation (i/4)) (i%4))

theorem pointTemplate_at {h d : Nat} (hh : h<4) (hd : d<4) :
    pointTemplates[4*h+d]! = wordPoints (wordRotation h) d := by
  unfold pointTemplates
  have hi : 4*h+d<((Array.range 16).map (fun i=>wordPoints (wordRotation (i/4)) (i%4))).size:=by simp;omega
  rw [getElem!_pos _ (4*h+d) hi,Array.getElem_map,Array.getElem_range]
  rw [show (4*h+d)/4=h by omega,show (4*h+d)%4=d by omega]

/-- Cost-saving footprint evaluation: only sixteen origin templates and
one exact shift per point. No new approximation is introduced. -/
def quickWordPoints (A : Atlas) (u d : Nat) : List Vec :=
  (pointTemplates[4*(u%4)+d%4]!).map (shift A.frames[u/4]!)

theorem quickWordPoints_eq {A : Atlas} {u d : Nat}
    (hg : gramValid A.frames[u/4]! = true) :
    quickWordPoints A u d=wordPoints (wordBase A (u/4) (u%4)) (d%4) := by
  unfold quickWordPoints
  rw [pointTemplate_at (by omega) (by omega)]
  have h:=chart_wordPoints
    (chartShift A.frames[u/4]! (fun _ _ he=>shift_inj_frame _ hg he))
    (wordRotation (u%4)) (d%4)
  simpa [chartShift,wordBase,wordRotation] using h.symm

end HyperbolicBugma.GlobalTransport
