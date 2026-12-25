import CarrierLiveUpdate
import Segments
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.CarrierActions HyperbolicBugma.CarrierProjection
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.RoomTransport
open HyperbolicBugma.Segments

/-- The exact dormant-object function is allowed to encode arbitrarily
many modules and arbitrary board size. At each live pose only the two
carrier cells are hidden from the function. -/
def CleanCarrier (g : Geometry) (stock : Nat→Option Entity) (e eh v vh : Nat)
    (s : State) (p h : Nat) : Prop :=
  ∃ a ah,Carrier g s p h a ah ∧ Sentinel g s e eh v vh ∧ s.cells.size=g.rows.size ∧
    ∀ j<g.rows.size,restCell s p a j=stock j

def clearRegion (g : Geometry) (stock : Nat→Option Entity) (e v j : Nat) : Prop :=
  j<g.rows.size ∧ j≠e ∧ j≠v ∧ stock j=none

def SafePose (g : Geometry) (stock : Nat→Option Entity) (e v p h : Nat) : Prop :=
  ∃ a ah,HaloGeometry (clearRegion g stock e v) g p h a ah

theorem clean_implies_halo {g : Geometry} {stock : Nat→Option Entity}
    {e v p h a ah : Nat} {s : State}
    (C : Carrier g s p h a ah) (hsz : s.cells.size=g.rows.size)
    (hrest : ∀ j<g.rows.size,restCell s p a j=stock j) :
    HaloBoard (clearRegion g stock e v) s p a e v := by
  refine ⟨fun j H=>by rw [hsz]; exact H.1,fun j H=>⟨H.2.1,H.2.2.1⟩,?_⟩
  intro j H hp ha
  have hs:=hrest j H.1
  rw [H.2.2.2] at hs
  unfold restCell at hs
  simp only [hp,ha,false_or] at hs
  by_cases hz : s.cells[j]!.id=0
  · exact hz
  · simp [hz] at hs

theorem safe_pose_match {g : Geometry} {stock : Nat→Option Entity}
    {e v p h a ah : Nat} {s : State} (C : Carrier g s p h a ah)
    (hs : SafePose g stock e v p h) :
    HaloGeometry (clearRegion g stock e v) g p h a ah := by
  obtain ⟨b,bh,H⟩:=hs
  have he:=Option.some.inj (H.ahead.symm.trans C.stepAhead)
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
  exact H

def actualAction (g : Geometry) (s t : State) : Prop :=
  ∃ d<4,transition g s d=.ok (some t)

def actualLiveAction (g : Geometry) (s t : State) : Prop :=
  actualAction g s t ∧ t.status=0

/-- A directional fast edge in a verified safe halo lifts to an actual
original-engine step with the entire clean invariant, not just a matching
player coordinate. -/
theorem lift_clean_step {g : Geometry} {stock : Nat→Option Entity}
    {e eh v vh p h q nh d : Nat} {s : State}
    (hc : CleanCarrier g stock e eh v vh s p h)
    (hs : SafePose g stock e v p h) (hd : d<4) (hp : poseStep g p h d=some (q,nh)) :
    ∃ t,transition g s d=.ok (some t) ∧ CleanCarrier g stock e eh v vh t q nh := by
  obtain ⟨a,ah,C,G,hsz,hrest⟩:=hc
  have HG:=safe_pose_match C hs
  have HB:=clean_implies_halo C (e:=e) (v:=v) hsz hrest
  obtain ⟨t,ht,b,bh,C',G',hsz',hr⟩:=halo_lift_live HG HB G C hd hp
  exact ⟨t,ht,b,bh,C',G',hsz'.trans hsz,fun j hj=>(hr j (by rwa [hsz])).trans (hrest j hj)⟩

/-- Every actual live step from a safe halo projects to one relaxed
pose edge and still preserves the entire fixed inventory. -/
theorem project_clean_step {g : Geometry} {stock : Nat→Option Entity}
    {e eh v vh p h d : Nat} {s t : State}
    (hc : CleanCarrier g stock e eh v vh s p h)
    (hs : SafePose g stock e v p h) (hd : d<4)
    (ht : transition g s d=.ok (some t)) (hl : t.status=0) :
    ∃ q nh,poseStep g p h d=some (q,nh) ∧ CleanCarrier g stock e eh v vh t q nh := by
  obtain ⟨a,ah,C,G,hsz,hrest⟩:=hc
  have HG:=safe_pose_match C hs
  have HB:=clean_implies_halo C (e:=e) (v:=v) hsz hrest
  have H:=halo_live_update HG HB G C hd ht hl
  obtain ⟨q,nh,b,bh,C',hR⟩:=H.pose
  have hP:=halo_transport_exact HG HB G C.player C.status C.hero C.attach hd
  rw [ht] at hP
  have hP' : poseStep g p h d=some (q,nh) := by simpa [livePose,hl,C'.player,C'.hero] using hP.symm
  exact ⟨q,nh,hP',b,bh,C',H.sentinel,H.size.trans hsz,
    fun j hj=>(hR j (by rwa [hsz])).trans (hrest j hj)⟩

/-- A completely explicit directional path of the fast graph, with the
proof obligation at each source pose that the consumed halo misses stock
and the real goal pair. -/
inductive SafePosePath (g : Geometry) (stock : Nat→Option Entity) (e v : Nat) :
    (Nat×Nat)→(Nat×Nat)→Nat→Prop where
  | nil (u : Nat×Nat) : SafePosePath g stock e v u u 0
  | cons {p h q nh : Nat} {w : Nat×Nat} {d k : Nat}
      (hs : SafePose g stock e v p h) (hd : d<4)
      (hp : poseStep g p h d=some (q,nh))
      (tail : SafePosePath g stock e v (q,nh) w k) :
      SafePosePath g stock e v (p,h) w (k+1)

theorem lift_safe_path {g : Geometry} {stock : Nat→Option Entity}
    {e eh v vh k : Nat} {u w : Nat×Nat} (P : SafePosePath g stock e v u w k)
    {s : State} (hc : CleanCarrier g stock e eh v vh s u.1 u.2) :
    ∃ t,Path (actualLiveAction g) s t k ∧ CleanCarrier g stock e eh v vh t w.1 w.2 := by
  induction P generalizing s with
  | nil=>exact ⟨s,Path.nil _,hc⟩
  | @cons p h q nh w d k hs hd hp tail ih=>
    obtain ⟨t,ht,hC⟩:=lift_clean_step hc hs hd hp
    obtain ⟨u,hu,hU⟩:=ih hC
    have hl : t.status=0 := by obtain ⟨_,_,C',_⟩:=hC;exact C'.status
    exact ⟨u,Path.cons ⟨⟨d,hd,ht⟩,hl⟩ hu,hU⟩

/-- Safe trace projection does not assume that all abstract edges exist.
The premise fixes only the independently verified geometric safety of
each actual player's source pose. -/
theorem project_safe_path {g : Geometry} {stock : Nat→Option Entity}
    {e eh v vh k : Nat} {s t : State} (P : Path (actualLiveAction g) s t k)
    (safe : ∀ x y,actualLiveAction g x y→
        ∀ p h,CleanCarrier g stock e eh v vh x p h→SafePose g stock e v p h)
    {p h : Nat} (hc : CleanCarrier g stock e eh v vh s p h) :
    ∃ q nh,SafePosePath g stock e v (p,h) (q,nh) k ∧
      CleanCarrier g stock e eh v vh t q nh := by
  induction P generalizing p h with
  | nil=>exact ⟨p,h,SafePosePath.nil _,hc⟩
  | @cons s u t k hu tail ih=>
    have hSu:=hu
    obtain ⟨⟨d,hd,ht⟩,hl⟩:=hu
    have hs:=safe s u hSu p h hc
    obtain ⟨q,nh,hp,hC⟩:=project_clean_step hc hs hd ht hl
    obtain ⟨r,rh,hT,hR⟩:=ih hC
    exact ⟨r,rh,SafePosePath.cons hs hd hp hT,hR⟩

end HyperbolicBugma.HaloTransport
