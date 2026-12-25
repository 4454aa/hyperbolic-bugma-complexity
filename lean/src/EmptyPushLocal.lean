import EmptyScanLocal

namespace HyperbolicBugma.EmptyPushLocal
open HyperbolicBugma.Game

theorem push_empty (g : Geometry) (s : State) (protect : Option Nat)
    (fuel q d : Nat) (he : s.cells[q]!.id=0) :
    pushPlanAux g s protect (fuel+1) q d=some [] := by simp [pushPlanAux,he]

/-- In the empty-carrier regime, the only nonempty push begins with
    the one moving heart, followed by one empty destination. Geometry
    is queried once and the board is read only at the two endpoints. -/
theorem push_one (g : Geometry) (s : State) (protect : Option Nat)
    (fuel q d r rd : Nat) (hh : heart s.cells[q]!.id=true)
    (hne : s.cells[q]!.id≠0) (hp : protect≠some q)
    (hs : step g q d=some (r,rd)) (he : s.cells[r]!.id=0) :
    pushPlanAux g s protect (fuel+2) q d=
      some [(q,r,(s.cells[q]!.h+rd+4-d)%4)] := by
  change pushPlanAux g s protect ((fuel+1)+1) q d=_
  simp [pushPlanAux,hne,hh,hp,hs,he,bind,Option.bind,Pure.pure]

theorem push_one_invariant (g : Geometry) (s t : State) (protect : Option Nat)
    (fuel q d r rd : Nat) (hh : heart s.cells[q]!.id=true)
    (hne : s.cells[q]!.id≠0) (hp : protect≠some q)
    (hs : step g q d=some (r,rd)) (he : s.cells[r]!.id=0)
    (hq : s.cells[q]!.id=t.cells[q]!.id)
    (hhead : s.cells[q]!.h=t.cells[q]!.h)
    (hr : s.cells[r]!.id=t.cells[r]!.id) :
    pushPlanAux g s protect (fuel+2) q d=pushPlanAux g t protect (fuel+2) q d := by
  rw [push_one g s protect fuel q d r rd hh hne hp hs he]
  rw [push_one g t protect fuel q d r rd (by rwa [←hq]) (by rwa [←hq]) hp hs (by rwa [←hr])]
  rw [hhead]

end HyperbolicBugma.EmptyPushLocal
