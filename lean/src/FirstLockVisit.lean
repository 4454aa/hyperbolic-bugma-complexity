import CompactRunProjection
import CarrierPaths
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.FrameRuns
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments
open HyperbolicBugma.CarrierActions HyperbolicBugma.HaloTransport
set_option maxHeartbeats 1000000

/-- Failed terminal states cannot be part of a successful input trace. -/
def usefulAction (g : Geometry) (s t : Game.State) : Prop :=
  actualAction g s t ∧ (t.status=0∨t.status=1)

theorem actual_source_live {g : Geometry} {s t : Game.State} (h : actualAction g s t) : s.status=0 := by
  obtain ⟨d,hd,he⟩:=h
  rw [HyperbolicBugma.TransitionFrame.transition_mod] at he
  by_cases hh : s.status=0
  · exact hh
  ·
    simp [HyperbolicBugma.TransitionFrame.transitionMod,hh] at he

theorem successful_useful {g : Geometry} {s t : Game.State} {k : Nat}
    (P : Segments.Path (actualAction g) s t k) (ht : t.status=1) :
    Segments.Path (usefulAction g) s t k := by
  induction P with
  | nil=>exact Segments.Path.nil _
  | @cons s u t k h P ih=>
    have hu : u.status=0∨u.status=1 := by
      cases P with
      | nil=> exact Or.inr ht
      | cons h' _=>exact Or.inl (actual_source_live h')
    exact Segments.Path.cons ⟨h,hu⟩ (ih ht)

theorem useful_first_lock_aux {g : Geometry} {root : Game.State} {rev : Bool}
    {cut : Game.State→Bool}
    (noWin : ∀ {v n d t},CrossingTheorems.Run g root rev cut v n→v.any cut=false→d<4→
      (v.isNone && d==(if rev then 0 else 2))=false→
      transition g (v.getD root) d=.ok (some t)→t.status≠1)
    {s t : Game.State} {k : Nat}
    (P : First (usefulAction g) (fun t=>cut t=true∨t.status=1) s t k)
    {v : FirstReturn.Vertex} {m : Nat}
    (rv : CrossingTheorems.Run g root rev cut v m) (hv : v.getD root=s)
    (hc : v.any cut=false)
    (hskip : ∀ d, d<4→(∃ z, transition g s d=.ok (some z) ∧ (z.status=0∨z.status=1))→
        (v.isNone && d==(if rev then 0 else 2))=false) :
    CrossingTheorems.Run g root rev cut (some t) (m+k) ∧ cut t=true := by
  induction P generalizing v m with
  | @hit s t he hcut =>
    obtain ⟨⟨d,hd,he⟩,hstat⟩:=he
    have hs:=hskip d hd ⟨t,he,hstat⟩
    rw [←hv] at he
    have hno:=noWin rv hc hd hs he
    have hLive : t.status=0 := hstat.resolve_right hno
    exact ⟨CrossingTheorems.Run.snoc rv hc hd hs he hLive,hcut.resolve_right hno⟩
  | @extend s u t n he hcut P ih =>
    obtain ⟨⟨d,hd,he⟩,hstat⟩:=he
    have hs:=hskip d hd ⟨u,he,hstat⟩
    rw [←hv] at he
    have h0:u.status=0:=hstat.resolve_right (fun h=>hcut (Or.inr h))
    have hc':(some u).any cut=false:=by
      have hn:cut u≠true:=fun h=>hcut (Or.inl h)
      cases heq:cut u <;> simp_all
    have r':CrossingTheorems.Run g root rev cut (some u) (m+1):=
      CrossingTheorems.Run.snoc rv hc hd hs he h0
    have h:=ih r' rfl hc' (fun _ _ _=>rfl)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
end HyperbolicBugma.GlobalTransport
