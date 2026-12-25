import BoardTransport
import GuardedScan
import CarrierOverlay

namespace HyperbolicBugma.ChartCarrier
open HyperbolicBugma.Game HyperbolicBugma.StockBoardCore HyperbolicBugma.CarrierActions
open HyperbolicBugma.GuardedScan HyperbolicBugma.WriteFrame HyperbolicBugma.CellList
open HyperbolicBugma.CarrierOverlay

/-- Equal-heading protected charts transport a one-heart carrier
literally to their global coordinates.  Clearance of the single
following ray cell is sufficient, and no global halo assumption is
needed at a lock/cross boundary. -/
theorem mapped_carrier {g G : Geometry} {R : Nat→Prop} {f : Nat→Nat}
    {stock : Nat→Option Entity} {p h a ah : Nat}
    (H : StepMatch R f g G)
    (hbound : ∀ q,R q→f q<G.rows.size)
    (hinj : ∀ {p q},R p→R q→f p=f q→p=q)
    (hp:R p) (ha:R a) (hd:p≠a) (hh:h<4) (hah:ah<4)
    (hstep:step g p h=some (a,ah))
    (hstop : ∀ b bh,step g a ah=some (b,bh)→R b ∧ b≠p ∧ b≠a ∧ stock (f b)=none) :
    Carrier G (StockBoardCore.make G.rows.size stock (f p) h (f a) ah) (f p) h (f a) ah := by
  have hP:=hbound p hp
  have hA:=hbound a ha
  have hgstep:step G (f p) h=some (f a,ah):=by rw [H p h hp hh,hstep];rfl
  refine carrier_make (by omega) hP hA (fun he=>hd (hinj hp ha he)) hh hah hgstep ?_
  intro B Bh hB
  have h:=H a ah ha hah
  cases hs:step g a ah with
  | none=>rw [hs] at h;simp at h;rw [h] at hB;contradiction
  | some z=>
    rcases z with ⟨b,bh⟩
    rw [hs] at h
    have he:some (f b,bh)=some (B,Bh):=h.symm.trans hB
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj he)
    obtain ⟨hRb,hbp,hba,hfree⟩:=hstop b bh hs
    exact ⟨hbound _ hRb,fun e=>hbp (hinj hRb hp e),fun e=>hba (hinj hRb ha e),hfree⟩

theorem buildRoot_size (n p h v vh e eh a ah : Nat) (stock : List Object) :
    (buildRoot n p h v vh e eh a ah stock).cells.size=n := by
  simp [buildRoot,write_size,install_size,fold_install_size]

end HyperbolicBugma.ChartCarrier
