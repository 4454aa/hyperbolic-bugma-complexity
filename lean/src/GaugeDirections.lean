import DihedralFrame
import MirrorPorts
namespace HyperbolicBugma.GlobalGeometry

/-- Convert template heading to actual heading: the inverse of the
per-cell direction permutation. Reflections reverse relative turns. -/
def inverseGauge (j : Fin 4) (rev : Bool) (h : Nat) : Nat :=
  if rev then (j.val+4-h%4)%4 else (h%4+4-j.val)%4

theorem inverseGauge_lt (j : Fin 4) (rev : Bool) (h : Nat) : inverseGauge j rev h<4 := by
  cases rev <;> simp [inverseGauge] <;> omega

theorem gauge_inverse (j : Fin 4) (rev : Bool) {h : Nat} (hh : h<4) :
    gaugeDir j rev (inverseGauge j rev h)=h := by
  cases rev <;> simp [gaugeDir,inverseGauge] <;> omega

theorem inverse_gauge (j : Fin 4) (rev : Bool) {h : Nat} (hh : h<4) :
    inverseGauge j rev (gaugeDir j rev h)=h := by
  cases rev <;> simp [gaugeDir,inverseGauge] <;> omega

def mirrorInput (rev : Bool) (d : Nat) : Nat := if rev then (4-d%4)%4 else d%4

theorem inverseGauge_relative (j : Fin 4) (rev : Bool) (h d : Nat) :
    inverseGauge j rev ((h+d)%4) = (inverseGauge j rev h + mirrorInput rev d)%4 := by
  cases rev <;> simp [inverseGauge,mirrorInput] <;> omega

theorem mirrorInput_involutive (rev : Bool) {d : Nat} (hd : d<4) :
    mirrorInput rev (mirrorInput rev d)=d := by
  cases rev <;> simp [mirrorInput] <;> omega

theorem inverseGauge_reverse (j : Fin 4) (rev : Bool) (h : Nat) :
    inverseGauge j rev ((h+2)%4)=(inverseGauge j rev h+2)%4 := by
  rw [inverseGauge_relative]
  cases rev <;> rfl

end HyperbolicBugma.GlobalGeometry
