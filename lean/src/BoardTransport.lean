import LockedBoardReturns
import SafeTransportNoWin
import CarrierNormalization

namespace HyperbolicBugma.BoardTransport
open HyperbolicBugma.Game HyperbolicBugma.StockBoardCore HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierProjection
open HyperbolicBugma.RoomTransport HyperbolicBugma.SafeTransportNoWin HyperbolicBugma.LockedBoardReturns

/-- The geometric halo used by arbitrary transport contains only cells
free of stationary inventory and distinct from the real goal pair. -/
def Vacant (g : Geometry) (stock : Nat→Option Entity) (e v q : Nat) : Prop :=
  q<g.rows.size ∧ q≠e ∧ q≠v ∧ stock q=none

theorem make_halo {g : Geometry} {stock : Nat→Option Entity} {e v p h a ah : Nat} :
    HaloBoard (Vacant g stock e v) (StockBoardCore.make g.rows.size stock p h a ah) p a e v := by
  refine ⟨?_,?_,?_⟩
  · intro q H;exact (make_size _ _ _ _ _ _).symm ▸ H.1
  · intro q H;exact ⟨H.2.1,H.2.2.1⟩
  · intro q H qp qa
    rw [read_make H.1]
    simp [stockCell,qp,qa,H.2.2.2]
    rfl

theorem make_normalized (n : Nat) (stock : Nat→Option Entity) (p h a ah : Nat)
    (hw:WellStock stock) : EmptyNormalized (StockBoardCore.make n stock p h a ah) := by
  intro q hq
  exact empty_make hw (by rwa [make_size] at hq)

theorem rest_reconstruct {s : State} {g : Geometry} {stock : Nat→Option Entity}
    {p h a ah : Nat} (hw:WellStock stock) (C:Carrier g s p h a ah)
    (hsz:s.cells.size=g.rows.size) (hn:EmptyNormalized s)
    (hr:∀ j<g.rows.size,restCell s p a j=stock j) :
    s=StockBoardCore.make g.rows.size stock p h a ah ∧ stock p=none ∧ stock a=none := by
  have hp:p<g.rows.size:=hsz ▸ C.pBound
  have ha:a<g.rows.size:=hsz ▸ C.aBound
  have hp0:stock p=none:=by simpa [restCell] using (hr p hp).symm
  have ha0:stock a=none:=by simpa [restCell] using (hr a ha).symm
  refine ⟨?_,hp0,ha0⟩
  apply board_eq (hsz.trans (make_size _ _ _ _ _ _).symm) C.player C.status
  intro q hq
  have hq':q<g.rows.size:=hsz ▸ hq
  by_cases he:q=p
  · subst q;exact C.hero.trans (hero_make hp).symm
  · by_cases hae:q=a
    · subst q;exact C.attach.trans (heart_make ha C.distinct).symm
    · rw [read_make hq']
      have H:=hr q hq'
      simp only [restCell,he,hae,false_or,stockCell,if_false] at H ⊢
      by_cases hz:s.cells[q]!.id=0
      · have hnone:stock q=none:=by simpa [hz] using H.symm
        rw [hnone]
        exact normalized_empty_entity hn hq hz
      · have hsome:stock q=some s.cells[q]!:=(by simpa [hz] using H.symm)
        rw [hsome]
        rfl

/-- Complete outcome projection for one actual useful empty-transport
action on the canonical arbitrary-stock board. It cannot win or alter
dormant stock, and the entire returned state is identified literally. -/
theorem board_transport_project {g : Geometry} {stock : Nat→Option Entity}
    {p h a ah e eh v vh d : Nat} {t : State}
    (hw:WellStock stock) (G:StockGoal g stock e eh v vh)
    (HG:HaloGeometry (Vacant g stock e v) g p h a ah)
    (C:Carrier g (StockBoardCore.make g.rows.size stock p h a ah) p h a ah)
    (hd:d<4) (ht:transition g (StockBoardCore.make g.rows.size stock p h a ah) d=.ok (some t))
    (hu:t.status=0∨t.status=1) :
    ∃ q nh b bh,poseStep g p h d=some (q,nh) ∧
      t=StockBoardCore.make g.rows.size stock q nh b bh ∧
      Carrier g t q nh b bh ∧ stock q=none ∧ stock b=none := by
  have hp0:=HG.heroMem.2.2.2
  have ha0:=HG.heartMem.2.2.2
  let s:=StockBoardCore.make g.rows.size stock p h a ah
  have Gs:=make_sentinel (p:=p) (h:=h) (a:=a) (ah:=ah) G hp0 ha0
  have HB: HaloBoard (Vacant g stock e v) s p a e v:=make_halo
  have hn:EmptyNormalized s:=make_normalized _ _ _ _ _ _ hw
  have hL:=hu.resolve_right (halo_transport_noWin HG HB Gs C hd ht)
  have hN:=halo_live_normalized HG HB Gs C hd ht hL hn
  have HU:=halo_live_update HG HB Gs C hd ht hL
  obtain ⟨q,nh,b,bh,C',hrest⟩:=HU.pose
  have hsz:t.cells.size=g.rows.size:=HU.size.trans (make_size _ _ _ _ _ _)
  have hr : ∀ j<g.rows.size,restCell t q b j=stock j := by
    intro j hj
    exact (hrest j (by simpa [s,make_size] using hj)).trans (rest_make hw hp0 ha0 hj)
  obtain ⟨hEq,hq0,hb0⟩:=rest_reconstruct hw C' hsz hN hr
  have hP:=halo_transport_exact HG HB Gs C.player C.status C.hero C.attach hd
  rw [ht] at hP
  have hPose : poseStep g p h d=some (q,nh) := by simpa [livePose,hL,C'.player,C'.hero] using hP.symm
  exact ⟨q,nh,b,bh,hPose,hEq,C',hq0,hb0⟩

/-- Every witnessed safe pose edge on the actual map lifts to the
literal canonical arbitrary-stock board, with a new actual carrier. -/
theorem board_transport_lift {g : Geometry} {stock : Nat→Option Entity}
    {p h a ah e eh v vh d q nh : Nat}
    (hw:WellStock stock) (G:StockGoal g stock e eh v vh)
    (HG:HaloGeometry (Vacant g stock e v) g p h a ah)
    (C:Carrier g (StockBoardCore.make g.rows.size stock p h a ah) p h a ah)
    (hd:d<4) (hp:poseStep g p h d=some (q,nh)) :
    ∃ b bh,transition g (StockBoardCore.make g.rows.size stock p h a ah) d=
      .ok (some (StockBoardCore.make g.rows.size stock q nh b bh)) ∧
      Carrier g (StockBoardCore.make g.rows.size stock q nh b bh) q nh b bh ∧ stock q=none ∧ stock b=none := by
  let s:=StockBoardCore.make g.rows.size stock p h a ah
  have Gs:=make_sentinel (p:=p) (h:=h) (a:=a) (ah:=ah) G HG.heroMem.2.2.2 HG.heartMem.2.2.2
  have HB: HaloBoard (Vacant g stock e v) s p a e v:=make_halo
  obtain ⟨t,ht,b,bh,C',_,hsz,hrest⟩:=halo_lift_live HG HB Gs C hd hp
  obtain ⟨q',nh',b',bh',hP,hEq,HC,hq0,hb0⟩:=
    board_transport_project hw G HG C hd ht (Or.inl C'.status)
  have he:=Prod.mk.inj (Option.some.inj (hp.symm.trans hP))
  obtain ⟨rfl,rfl⟩:=he
  rw [hEq] at ht
  rw [hEq] at HC
  exact ⟨b',bh',ht,HC,hq0,hb0⟩

end HyperbolicBugma.BoardTransport
