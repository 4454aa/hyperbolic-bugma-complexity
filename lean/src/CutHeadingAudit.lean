import LongNetworkCertified
import CrossNetworkCert

namespace HyperbolicBugma.CutHeadingAudit
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry HyperbolicBugma.ModuleCutGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] longGeometry crossingGeometry cutPoses normalCutPoses

def headingCheck (g:Geometry) (poses:List (Nat×Nat)) : Bool :=
  (List.range 4).all fun i=>
    let (p,h0):=poses[i]!
    (List.range 4).all fun h=>
      if (step g p h).isSome then h==h0 || h==((h0+2)%4) else true

theorem long_heading_checked : headingCheck longGeometry cutPoses=true := by native_decide
theorem cross_heading_checked : headingCheck crossingGeometry normalCutPoses=true := by native_decide

theorem heading_from_check {g:Geometry} {poses:List (Nat×Nat)}
    (H:headingCheck g poses=true) {i p h0 h a ah:Nat}
    (hi:i<4) (hh:h<4) (Hp:poses[i]! = (p,h0)) (Hs:step g p h=some (a,ah)) :
    ∃ rev:Bool,h=(h0+if rev then 2 else 0)%4 := by
  have hd:=List.all_eq_true.mp H i (List.mem_range.mpr hi)
  unfold headingCheck at H
  rw [Hp] at hd
  have Ha:=List.all_eq_true.mp hd h (List.mem_range.mpr hh)
  rw [Hs] at Ha
  simp only [Option.isSome_some,if_true,Bool.or_eq_true,beq_iff_eq] at Ha
  rcases Ha with he|he
  · exact ⟨false,by subst h0;simp [Nat.mod_eq_of_lt hh]⟩
  · exact ⟨true,he⟩

end HyperbolicBugma.CutHeadingAudit
