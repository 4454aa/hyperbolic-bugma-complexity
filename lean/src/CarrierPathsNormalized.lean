import CarrierPaths
import CarrierNormalization
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.CarrierActions HyperbolicBugma.CarrierProjection
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.RoomTransport HyperbolicBugma.Segments

theorem lift_clean_normalized_step {g : Geometry} {stock : Nat→Option Entity}
    {e eh v vh p h q nh d : Nat} {s : State}
    (hc : CleanCarrier g stock e eh v vh s p h) (hn : EmptyNormalized s)
    (hs : SafePose g stock e v p h) (hd : d<4) (hp : poseStep g p h d=some (q,nh)) :
    ∃ t,transition g s d=.ok (some t) ∧ CleanCarrier g stock e eh v vh t q nh ∧
      EmptyNormalized t := by
  obtain ⟨t,ht,hct⟩:=lift_clean_step hc hs hd hp
  have hL : t.status=0 := by obtain ⟨_,_,C,_⟩:=hct;exact C.status
  obtain ⟨a,ah,C,G,hsz,hrest⟩:=hc
  have HG:=safe_pose_match C hs
  have HB:=clean_implies_halo C (e:=e) (v:=v) hsz hrest
  exact ⟨t,ht,hct,halo_live_normalized HG HB G C hd ht hL hn⟩

theorem project_clean_normalized_step {g : Geometry} {stock : Nat→Option Entity}
    {e eh v vh p h d : Nat} {s t : State}
    (hc : CleanCarrier g stock e eh v vh s p h) (hn : EmptyNormalized s)
    (hs : SafePose g stock e v p h) (hd : d<4)
    (ht : transition g s d=.ok (some t)) (hl : t.status=0) :
    ∃ q nh,poseStep g p h d=some (q,nh) ∧
      CleanCarrier g stock e eh v vh t q nh ∧ EmptyNormalized t := by
  obtain ⟨q,nh,hp,hct⟩:=project_clean_step hc hs hd ht hl
  obtain ⟨a,ah,C,G,hsz,hrest⟩:=hc
  have HG:=safe_pose_match C hs
  have HB:=clean_implies_halo C (e:=e) (v:=v) hsz hrest
  exact ⟨q,nh,hp,hct,halo_live_normalized HG HB G C hd ht hl hn⟩

theorem lift_safe_normalized_path {g : Geometry} {stock : Nat→Option Entity}
    {e eh v vh k : Nat} {u w : Nat×Nat} (P : SafePosePath g stock e v u w k)
    {s : State} (hc : CleanCarrier g stock e eh v vh s u.1 u.2) (hn : EmptyNormalized s) :
    ∃ t,Path (actualLiveAction g) s t k ∧ CleanCarrier g stock e eh v vh t w.1 w.2 ∧
      EmptyNormalized t := by
  induction P generalizing s with
  | nil=>exact ⟨s,Path.nil _,hc,hn⟩
  | @cons p h q nh w d k hs hd hp tail ih=>
    obtain ⟨t,ht,hC,hN⟩:=lift_clean_normalized_step hc hn hs hd hp
    obtain ⟨u,hu,hU,hUN⟩:=ih hC hN
    have hl : t.status=0 := by obtain ⟨_,_,C',_⟩:=hC;exact C'.status
    exact ⟨u,Path.cons ⟨⟨d,hd,ht⟩,hl⟩ hu,hU,hUN⟩

/-- Equality of the complete board follows from the explicit carrier
role values and the exact stationary inventory. The target need not
already be known to satisfy the Carrier predicate. -/
theorem state_eq_roles {s t : State} {p a : Nat}
    (Hs : EmptyNormalized s) (Ht : EmptyNormalized t)
    (hsz : t.cells.size=s.cells.size) (hp : t.player=s.player) (ht : t.status=s.status)
    (hpC : t.cells[p]! =s.cells[p]!) (haC : t.cells[a]! =s.cells[a]!)
    (hr : ∀ j<s.cells.size,restCell t p a j=restCell s p a j) : t=s := by
  have he : t.cells=s.cells := by
    apply Array.ext hsz
    intro i hit his
    have hh:=rest_exact_equiv Hs Ht his hsz (hr i his)
    by_cases hip : i=p
    · subst i
      rw [←getElem!_pos t.cells p hit,←getElem!_pos s.cells p his,hpC]
    · by_cases hia : i=a
      · subst i
        rw [←getElem!_pos t.cells a hit,←getElem!_pos s.cells a his,haC]
      · have hh' : t.cells[i]! =s.cells[i]! := by simpa [fullRestCell,hip,hia] using hh
        rwa [getElem!_pos t.cells i hit,getElem!_pos s.cells i his] at hh'
  cases t;cases s;simp_all
end HyperbolicBugma.HaloTransport
