import PackedGoalWinPath
namespace HyperbolicBugma.PackedGoalThreeActions
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport
open HyperbolicBugma.CarrierActions HyperbolicBugma.CarrierSettlement
open HyperbolicBugma.HaloTransport HyperbolicBugma.GoalAttack HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.Segments HyperbolicBugma.RealFirstCompose HyperbolicBugma.RawCarrier
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GramInverse
set_option maxHeartbeats 500000
set_option maxRecDepth 10000


open HyperbolicBugma.PackedGoalWinPath

theorem retreat_carrier {g:Geometry}
    (hrec:∀ p d q td,step g p d=some (q,td)→step g q ((td+2)%4)=some (p,(d+2)%4))
    {s:State} {p h a ah q qh e eh v vh:Nat}
    (C:Carrier g s p h a ah) (G:Sentinel g s e eh v vh)
    (hq:step g q qh=some (p,h)) (hblank:s.cells[q]!.id=0) (hqB:q<s.cells.size)
    (hqp:q≠p) (hqa:q≠a) (hqh:qh<4)
    (hp:p≠e∧p≠v) (hA:a≠e∧a≠v) (hQ:q≠e∧q≠v) :
    let u:=movedHeart (movedHero s p q qh) a p h
    transition g s 2=.ok (some u) ∧ Carrier g u q qh p h ∧ Sentinel g u e eh v vh := by
  have hback:=hrec _ _ _ _ hq
  have hbackA:=hrec _ _ _ _ C.stepAhead
  have hport:(((qh+2)%4+4-2)%4)=qh:=by omega
  have hb:step g q (((qh+2)%4+4-2)%4)=some (p,h):=by rw [hport];exact hq
  obtain ⟨rest,hr⟩:=ray_head_of_step G.sizePos hb
  have hray:(ray g q (((qh+2)%4+4-2)%4))[0]?=some (p,h):=by rw [hr];rfl
  let m:=movedHero s p q qh
  let u:=movedHeart m a p h
  have h0:m.cells[p]!.id=0:=movedHero_old_empty C.pBound hqp
  have hsize:u.cells.size=s.cells.size:=by simp [u,m,movedHero_size,movedHeart_size]
  have hqU:q<u.cells.size:=by rwa [hsize]
  have hpU:p<u.cells.size:=by rw [hsize];exact C.pBound
  have hqCell:u.cells[q]! =⟨1,qh⟩:=by
    rw [show u=movedHeart m a p h from rfl,
      movedHeart_outside (by simp [m,movedHero_size,hqB]) (Ne.symm hqa) (Ne.symm hqp)]
    exact movedHero_cell hqB
  have hpCell:u.cells[p]! =⟨103,h⟩:=movedHeart_cell (by simp [m,movedHero_size,C.pBound]) (Ne.symm C.distinct)
  have ha0:u.cells[a]!.id=0:=movedHeart_old_empty (by simp [m,movedHero_size,C.aBound])
  have hscan:scan g u q=[(p,h,103)]:=by
    apply scan103_local G.sizePos hqCell hpCell hq
    intro b bh hs
    rw [C.stepAhead] at hs
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj hs)
    exact ha0
  have hrw:transition g s 2=.ok (some u):=by
    have H:=reverse_live C G hback hblank hqa (Ne.symm hqp) hqB hray hbackA
      (by simpa only [hport,m] using h0) hp hQ hA hp (by simpa only [hport,u,m] using hscan)
    simpa only [hport,u,m] using H
  have Cu:Carrier g u q qh p h:=⟨rfl,C.status,hqU,hpU,hqp,hqCell,hpCell,hqh,C.headingBound,hq,hscan⟩
  have Gu:Sentinel g u e eh v vh:=sentinel_moved_heart (sentinel_moved_hero G hp hQ) hA hp
  exact ⟨hrw,Cu,Gu⟩

/-- Exactly three backwards actions from the outward-facing first positive
    neighbor of the goal anchor: retreat twice and attack. -/
theorem terminal_three_actions {g:Geometry}
    (hrec:∀ p d q td,step g p d=some (q,td)→step g q ((td+2)%4)=some (p,(d+2)%4))
    {s:State} {p h a ah q qh r rh e eh v vh ed:Nat}
    (C:Carrier g s p h a ah) (G:Sentinel g s e eh v vh)
    (hq:step g q qh=some (p,h))
    (hr:step g r rh=some (q,qh))
    (he:step g r ((rh+2)%4)=some (e,ed))
    (hq0:s.cells[q]!.id=0) (hr0:s.cells[r]!.id=0)
    (hqB:q<s.cells.size) (hrB:r<s.cells.size)
    (hqp:q≠p) (hqa:q≠a) (hqh:qh<4)
    (hrp:r≠p) (hrq:r≠q) (hra:r≠a) (hrh:rh<4)
    (hp:p≠e∧p≠v) (hA:a≠e∧a≠v) (hQ:q≠e∧q≠v) (hR:r≠e∧r≠v) :
    ∃ t,Segments.Path (RawAction g) s t 3 ∧ t.status=1 := by
  let u:=movedHeart (movedHero s p q qh) a p h
  obtain ⟨hu,Cu,Gu⟩:=retreat_carrier hrec C G hq hq0 hqB hqp hqa hqh hp hA hQ
  have hsize:u.cells.size=s.cells.size:=by simp [u,movedHero_size,movedHeart_size]
  have hrB':r<u.cells.size:=by rwa [hsize]
  have hr0':u.cells[r]!.id=0:=by
    unfold u
    rw [movedHeart_outside (by rwa [movedHero_size]) hra.symm hrp.symm,
      movedHero_outside hrB hrp.symm hrq.symm]
    exact hr0
  obtain ⟨t,Ht,Hwin⟩:=anchor_two_actions_generic hrec Cu Gu hr he hr0' hrB' hrq hrp hrh hQ hp hR
  exact ⟨t,Segments.Path.cons ⟨2,by decide,hu⟩ Ht,Hwin⟩

end HyperbolicBugma.PackedGoalThreeActions
