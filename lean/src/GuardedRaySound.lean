import GuardedRay
import GuardedScanSound
namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game HyperbolicBugma.PushFrame

/-- The actual transported headings are always 0..3, independently of the
number of cells or whether a ray repeats. -/
theorem rayAux_heading (g : Geometry) (n p h : Nat) :
    ∀ z∈rayAux g n p h,z.2<4 := by
  induction n generalizing p h with
  | zero=>simp [rayAux]
  | succ n ih=>
    unfold rayAux
    cases hs : step g p h with
    | none=>simp
    | some z=>
      rcases z with ⟨q,th⟩
      intro x hx
      rcases List.mem_cons.mp hx with hx|hx
      · subst x; exact step_heading_lt hs
      · exact ih q th x hx

theorem ray_heading (g : Geometry) (p h : Nat) :
    ∀ z∈ray g p h,z.2<4 := rayAux_heading g g.rows.size p h

theorem rayPrefix_get_heading {R : Nat→Bool} {f : Nat→Nat} {g g' : Geometry}
    (hstep : StepMatch (fun q=>R q=true) f g g')
    {n p h k : Nat} (hm : n≤g.rows.size) (hm' : n≤g'.rows.size) (hk : k<n)
    (hc : rayPrefixCheck R g n p h=true) :
    (ray g' (f p) h)[k]?=((ray g p h)[k]?).map (fun (q,th)=>(f q,heading (fun _=>0) q th)) := by
  rw [rayPrefix_get hstep hm hm' hk hc]
  cases he : (ray g p h)[k]? with
  | none=>rfl
  | some z=>
    rcases z with ⟨q,th⟩
    have hh := ray_heading g p h (q,th) (List.mem_of_getElem? he)
    simp [heading,Nat.mod_eq_of_lt hh]

end HyperbolicBugma.GuardedScan
