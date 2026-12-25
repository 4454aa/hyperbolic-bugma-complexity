import RawGaugeBasics
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.ScanFrame
set_option maxHeartbeats 2000000

def Reciprocal (n:Nat) (g:Geometry) : Prop :=
  ∀ p<n,∀ d<4,∀ q h,step g p d=some (q,h)→
    step g q ((h+2)%4)=some (p,(d+2)%4)

theorem scanAux_pose_get {s:State} {xs:List (Nat×Nat)} {color:Option Nat}
    {k a ah c:Nat} (H:(scanAux s xs color)[k]?=some (a,ah,c)) :
    xs[k]?=some (a,ah) := by
  induction xs generalizing k color with
  | nil=>simp [scanAux] at H
  | cons z zs ih=>
    rcases z with ⟨q,h⟩
    rw [scanAux_unfold] at H
    by_cases he:accepted s.cells[q]! h color=true
    · simp only [he,if_true] at H
      cases k with
      | zero=>
        simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at H
        simp [H.1,H.2.1]
      | succ k=>
        simp only [List.getElem?_cons_succ] at H ⊢
        by_cases hc:continues s.cells[q]! =true
        · simp only [hc,if_true] at H
          exact ih H
        · simp [hc] at H
    · simp [he] at H

theorem ray_prev_step {g:Geometry} (fuel:Nat) {p h k b bh a ah:Nat}
    (Hprev:((p,h)::rayAux g fuel p h)[k]?=some (b,bh))
    (Hnext:(rayAux g (fuel+1) p h)[k]?=some (a,ah)) :
    step g b bh=some (a,ah) := by
  induction fuel generalizing p h k with
  | zero=>
    cases k with
    | zero=>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at Hprev
      rcases Hprev with ⟨rfl,rfl⟩
      rw [rayAux] at Hnext
      cases he:step g p h with
      | none=>simp [he] at Hnext
      | some z=>rcases z with ⟨q,th⟩;simpa [he] using Hnext
    | succ k=>simp [rayAux] at Hprev
  | succ f ih=>
    cases k with
    | zero=>
      simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at Hprev
      rcases Hprev with ⟨rfl,rfl⟩
      rw [rayAux] at Hnext
      cases he:step g p h with
      | none=>simp [he] at Hnext
      | some z=>rcases z with ⟨q,th⟩;simpa [he] using Hnext
    | succ k=>
      simp only [List.getElem?_cons_succ] at Hprev
      rw [rayAux] at Hprev Hnext
      cases he:step g p h with
      | none=>simp [he] at Hnext
      | some z=>
        rcases z with ⟨q,th⟩
        simp only [he,List.getElem?_cons_succ] at Hnext
        rw [he] at Hprev
        exact ih Hprev Hnext

theorem axial_target_global {n:Nat} {g:Geometry}
    (HG:g.rows.size=n) (HR:Reciprocal n g) {p h q td:Nat}
    (hp:p<n) (hh:h<4) (htd:td<4)
    (he:step g p ((h+2)%4)=some (q,td))
    {s:State} (hs:s.cells[p]!.h=h)
    {k a ah c b bh:Nat}
    (hstack:(scan g s p)[k]?=some (a,ah,c))
    (htarget:(ray g q ((td+4-2)%4))[k]?=some (b,bh)) (hb:b<n) (hbh:bh<4) :
    step g a ((ah+2)%4)=some (b,(bh+2)%4) := by
  have hback:=HR p hp ((h+2)%4) (by omega) q td he
  rw [show ((h+2)%4+2)%4=h by omega] at hback
  have hray:(ray g p h)[k]?=some (a,ah):=by
    unfold scan at hstack
    dsimp only at hstack
    split at hstack
    · rw [hs] at hstack
      exact scanAux_pose_get hstack
    · simp at hstack
  have hn:n>0:=by omega
  let f:=n-1
  have hnf:n=f+1:=by dsimp [f];omega
  have hprev:((p,h)::rayAux g f p h)[k]?=some (b,bh):=by
    unfold ray at htarget
    rw [HG,hnf,show (td+4-2)%4=(td+2)%4 by omega,rayAux,hback] at htarget
    exact htarget
  have hnext:(rayAux g (f+1) p h)[k]?=some (a,ah):=by
    unfold ray at hray
    rw [HG,hnf] at hray
    exact hray
  have hz:=ray_prev_step f hprev hnext
  exact HR b hb bh hbh a ah hz
end HyperbolicBugma.RawGauge
