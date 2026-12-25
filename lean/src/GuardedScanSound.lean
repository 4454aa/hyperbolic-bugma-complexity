import GuardedScan
namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game HyperbolicBugma.ScanFrame
open HyperbolicBugma.PushFrame (heading)
open HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame

theorem step_heading_lt {g : Geometry} {p d q h : Nat} (hs : step g p d=some (q,h)) :
    h<4 := by
  unfold step at hs
  cases he : g.rows[p]? with
  | none=>simp [he,bind,Option.bind] at hs
  | some r=>
    simp only [he,bind,Option.bind] at hs
    cases hl : r.links[d]! with
    | none=>simp [hl] at hs
    | some a=>
      simp [hl] at hs
      omega

theorem scan_support {R : Nat→Bool} {g : Geometry} {s : State}
    {n p h : Nat} {color : Option Nat} (hc : scanCheck R g s n p h color=true) :
    ∀ z∈scanAux s (rayAux g n p h) color,R z.1=true ∧ z.2.1<4 := by
  induction n generalizing p h color with
  | zero=>simp [scanCheck] at hc
  | succ n ih=>
    simp only [scanCheck,Bool.and_eq_true] at hc
    cases he : step g p h with
    | none=>simp [rayAux,he,scanAux]
    | some v=>
      rcases v with ⟨q,th⟩
      simp only [he,Bool.and_eq_true] at hc
      have ht:=step_heading_lt he
      rw [rayAux,he,scanAux_unfold]
      by_cases hacc : accepted s.cells[q]! th color=true
      · simp only [hacc,if_true,List.mem_cons]
        intro z hz
        rcases hz with h|h
        · subst z; exact ⟨hc.2.1.1,ht⟩
        · by_cases hcon : continues s.cells[q]! = true
          · simp only [hcon,if_true] at h
            have hrec : scanCheck R g s n q th (some (s.cells[q]!.id/10))=true := by
              simpa [hacc,hcon] using hc.2.2
            exact ih hrec z h
          · simp [hcon] at h
      · simp [hacc]

theorem top_support {R : Nat→Bool} {g : Geometry} {s : State} {p : Nat}
    (hc : topScanCheck R g s p=true) :
    ∀ z∈scan g s p,R z.1=true ∧ z.2.1<4 := by
  unfold topScanCheck at hc
  simp only [Bool.and_eq_true] at hc
  unfold scan
  dsimp only
  split
  · rename_i he
    exact scan_support (by simpa [he] using hc.2)
  · simp

theorem flatRelabel_eq {f : Nat→Nat} {xs : List (Nat×Nat×Nat)}
    (h : ∀ z∈xs,z.2.1<4) :
    flatRelabel f xs=relabelHearts f (heading (fun _=>0)) xs := by
  unfold flatRelabel relabelHearts
  apply List.map_congr_left
  intro x hx
  simp [heading,Nat.mod_eq_of_lt (h x hx)]

theorem scan_checked_heading {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : StepMatch (fun q=>R q=true) f g g')
    {p : Nat} (hr : topScanCheck R g s p=true) (hs : g.rows.size≤g'.rows.size) :
    scan g' t (f p)=relabelHearts f (heading (fun _=>0)) (scan g s p) := by
  rw [scan_checked hm hstep hr hs,flatRelabel_eq (fun z hz=>(top_support hr z hz).2)]

theorem damage_checked {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : StepMatch (fun q=>R q=true) f g g')
    (hf : ∀ x y,f x=f y→x=y)
    {p : Nat} (hr : topScanCheck R g s p=true) (hs : g.rows.size≤g'.rows.size)
    (hp : R s.player=true) :
    related (fun q=>R q=true) f (fun _=>0) (damage g s p) (damage g' t (f p)) := by
  have hq : R p=true := by
    simp only [topScanCheck,Bool.and_eq_true] at hr
    exact hr.1.1
  exact damage_commutes hm (fun _ _ he=>hf _ _ he) hq hp
    (fun z hz=>(top_support hr z hz).1) (scan_checked_heading hm hstep hr hs)

end HyperbolicBugma.GuardedScan
