import PackedGoalThreeActions
import BoardTransport
namespace HyperbolicBugma.PackedGoalRetreatMake
open HyperbolicBugma.Game HyperbolicBugma.CarrierActions HyperbolicBugma.CarrierSettlement
open HyperbolicBugma.StockBoardCore HyperbolicBugma.RemoteSettlement HyperbolicBugma.RawCarrier
open HyperbolicBugma.PackedGoalThreeActions HyperbolicBugma.LockedBoardReturns HyperbolicBugma.HaloTransport
open HyperbolicBugma.Segments HyperbolicBugma.RealFirstCompose
set_option maxHeartbeats 300000

theorem retreat_make {g:Geometry} {stock:Nat→Option Entity}
    (hrec:∀ p d q td,step g p d=some (q,td)→step g q ((td+2)%4)=some (p,(d+2)%4))
    {p h a ah q qh e eh v vh:Nat}
    (C:Carrier g (make g.rows.size stock p h a ah) p h a ah)
    (G:StockGoal g stock e eh v vh)
    (hq:step g q qh=some (p,h))
    (hp0:stock p=none) (ha0:stock a=none) (hq0:stock q=none) (hqB:q<g.rows.size)
    (hqp:q≠p) (hqa:q≠a) (hqh:qh<4)
    (hp:p≠e∧p≠v) (hA:a≠e∧a≠v) (hQ:q≠e∧q≠v) :
    transition g (make g.rows.size stock p h a ah) 2=.ok (some (make g.rows.size stock q qh p h)) ∧
    Carrier g (make g.rows.size stock q qh p h) q qh p h := by
  let s:=make g.rows.size stock p h a ah
  let m:=movedHero s p q qh
  let u:=movedHeart m a p h
  have Hs:Sentinel g s e eh v vh:=make_sentinel G hp0 ha0
  have hblank:s.cells[q]!.id=0:=by rw [read_make hqB];simp [stockCell,hqp,hqa,hq0];rfl
  obtain ⟨Hstep,Hcar,_⟩:=retreat_carrier hrec C Hs hq hblank (by rwa [make_size]) hqp hqa hqh hp hA hQ
  have hsz:u.cells.size=g.rows.size:=by simp [u,m,s,movedHero_size,movedHeart_size,make_size]
  have hu:u=make g.rows.size stock q qh p h:=by
    apply board_eq (s:=u) (t:=make g.rows.size stock q qh p h) (by rw [hsz,make_size]) rfl rfl
    intro j hj
    have hj':j<g.rows.size:=hsz ▸ hj
    by_cases hJ:j=q
    · subst j
      exact Hcar.hero.trans (hero_make hqB).symm
    · by_cases hJp:j=p
      · subst j
        have hpB:p<g.rows.size:=by simpa only [s,make_size] using C.pBound
        exact Hcar.attach.trans (heart_make hpB hqp).symm
      · by_cases hJa:j=a
        · subst j
          unfold u
          have hm:(movedHeart m a p h).cells[a]! =⟨0,0⟩:=by
            unfold movedHeart;apply clear_cell;rw [HyperbolicBugma.WriteFrame.write_size,movedHero_size];exact C.aBound
          rw [hm,read_make hj']
          simp [stockCell,hJ,hJp,ha0]
          rfl
        · unfold u m
          rw [movedHeart_outside (s:=movedHero s p q qh) (by rw [movedHero_size,make_size];exact hj') (Ne.symm hJa) (Ne.symm hJp),
            movedHero_outside (s:=s) (by rwa [make_size]) (Ne.symm hJp) (Ne.symm hJ)]
          change (make g.rows.size stock p h a ah).cells[j]! = (make g.rows.size stock q qh p h).cells[j]!
          rw [read_make hj',read_make hj']
          simp [stockCell,hJp,hJa,hJ]
  rw [←hu]
  exact ⟨Hstep,Hcar⟩

end HyperbolicBugma.PackedGoalRetreatMake
