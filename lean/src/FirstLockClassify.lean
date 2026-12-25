import FirstLockVisit
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.CrossingTheorems HyperbolicBugma.Segments HyperbolicBugma.HaloTransport
set_option maxHeartbeats 1000000

def outerVisit (g : Geometry) (root : Game.State) (rev : Bool)
    (cut : Game.State→Bool) (t : Game.State) (k : Nat) : Prop :=
  ∃ u,transition g root (if rev then 0 else 2)=.ok (some u) ∧
    ((u=t ∧ k=1) ∨ (∃ j,k=j+1 ∧ ¬(cut u=true∨u.status=1) ∧
      First (usefulAction g) (fun t=>cut t=true∨t.status=1) u t j))

theorem classify_first_visit {g : Geometry} {root : Game.State} {rev : Bool}
    {cut : Game.State→Bool}
    (noWin : ∀ {v n d t},CrossingTheorems.Run g root rev cut v n→v.any cut=false→d<4→
      (v.isNone && d==(if rev then 0 else 2))=false→
      transition g (v.getD root) d=.ok (some t)→t.status≠1)
    {t : Game.State} {k : Nat}
    (P : First (usefulAction g) (fun t=>cut t=true∨t.status=1) root t k) :
    (CrossingTheorems.Run g root rev cut (some t) k ∧ cut t=true) ∨ outerVisit g root rev cut t k := by
  cases P with
  | hit h hc=>
    obtain ⟨⟨d,hd,ht⟩,hl⟩:=h
    by_cases he : d=(if rev then 0 else 2)
    · exact Or.inr ⟨t,by rwa [←he],Or.inl ⟨rfl,rfl⟩⟩
    · apply Or.inl
      have hs:((none:FirstReturn.Vertex).isNone && d==(if rev then 0 else 2))=false:=by simp [he]
      have hno:=noWin (CrossingTheorems.Run.nil (g:=g) (root:=root) (rev:=rev) (cut:=cut)) rfl hd hs ht
      exact ⟨CrossingTheorems.Run.snoc CrossingTheorems.Run.nil rfl hd hs ht (hl.resolve_right hno),hc.resolve_right hno⟩
  | @extend s u t j h hc P=>
    obtain ⟨⟨d,hd,ht⟩,hl⟩:=h
    by_cases he:d=(if rev then 0 else 2)
    · exact Or.inr ⟨u,by rwa [←he],Or.inr ⟨j,rfl,hc,P⟩⟩
    · apply Or.inl
      have hs:((none:FirstReturn.Vertex).isNone && d==(if rev then 0 else 2))=false:=by simp [he]
      have h0:u.status=0:=hl.resolve_right (fun h=>hc (Or.inr h))
      have hc':(some u).any cut=false:=by
        have hn:cut u≠true:=fun h=>hc (Or.inl h)
        cases heq:cut u <;> simp_all
      have rr:CrossingTheorems.Run g root rev cut (some u) 1:=
        CrossingTheorems.Run.snoc CrossingTheorems.Run.nil rfl hd hs ht h0
      have h:=useful_first_lock_aux noWin P rr rfl hc' (fun _ _ _=>rfl)
      simpa [Nat.add_comm] using h

end HyperbolicBugma.GlobalTransport
