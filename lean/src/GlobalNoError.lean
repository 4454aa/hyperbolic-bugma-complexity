import ModuleNoError
import RealFirstCompose
namespace HyperbolicBugma.GlobalNoError
open HyperbolicBugma.Game HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction
variable {Stock:Type} (K:LockContract Stock) {S:Instance} {w:Nat} (B:Bandwidth S w)

/-- Strengthen the existing local first-return certificate only by the
actual exception-freedom property needed to compare full typed engine. -/
structure SafeModule (g:Geometry) (cut:State→Bool) (rep:Rep Stock)
    (root:State) (c:Config Stock) (rev:Bool) : Prop extends ModuleCert K B g cut rep root c rev where
  noError : ∀ {v n d},ModuleRun g root rev cut v n→v.any cut=false→d<4→
    (v.isNone && d==(if rev then 0 else 2))=false→
    ∃ t,transition g (v.getD root) d=.ok t

def SafeDispatch (g:Geometry) (cut:State→Bool) (rep:Rep Stock) : Prop :=
  (∀ s c,rep s c→∀ d<4,∃ t,transition g s d=.ok t) ∧
  (∀ {s c u d},rep s c→d<4→transition g s d=.ok (some u)→(u.status=0∨u.status=1)→
    (∃ c',rep u c'∧Reach (PhysicalStep K B) c c')∨
    (u.status=1∧∃ q,q.pos=loc B .goal∧Reach (PhysicalStep K B) c q)∨
    (∃ rev,d≠(if rev then 0 else 2)∧SafeModule K B g cut rep s c rev))

theorem safe_dispatch_is_dispatch {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (D:SafeDispatch K B g cut rep) : EntryDispatch K B g cut rep := by
  intro s c u d H hd ht hu
  rcases D.2 H hd ht hu with h|h|⟨rev,hs,M⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨rev,hs,M.toModuleCert⟩)

/-- A state is either terminal, represented at a cut, or in a currently
active module before the next cut. No global reachability is assumed. -/
def SafeState (g:Geometry) (cut:State→Bool) (rep:Rep Stock) (s:State) : Prop :=
  s.status≠0 ∨ (∃ c,rep s c) ∨
  ∃ root c rev n,SafeModule K B g cut rep root c rev ∧
    ModuleRun g root rev cut (some s) n ∧ cut s=false

theorem safe_state_no_error {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (D:SafeDispatch K B g cut rep) {s:State} (H:SafeState K B g cut rep s)
    (d:Nat) (hd:d<4) : ∃ t,transition g s d=.ok t := by
  rcases H with ht|⟨c,Hc⟩|⟨root,c,rev,n,M,R,Hc⟩
  · exact ⟨none,by simp [transition,ht,Pure.pure,Except.pure]⟩
  · exact D.1 s c Hc d hd
  · exact M.noError R Hc hd rfl

theorem safe_state_closed {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (D:SafeDispatch K B g cut rep) {s t:State}
    (H:SafeState K B g cut rep s) (Ha:RawAction g s t) : SafeState K B g cut rep t := by
  obtain ⟨d,hd,he⟩:=Ha
  by_cases ht:t.status=0
  · rcases H with hs|⟨c,Hc⟩|⟨root,c,rev,n,M,R,Hc⟩
    · exact False.elim (hs (raw_source_live ⟨d,hd,he⟩))
    · rcases D.2 Hc hd he (Or.inl ht) with ⟨c',hr,_⟩|⟨h,_⟩|⟨rev,hn,M⟩
      · exact Or.inr (Or.inl ⟨c',hr⟩)
      · omega
      · have hskip:((none:Option State).isNone && d==(if rev then 0 else 2))=false:=by simp [hn]
        have rr:ModuleRun g s rev cut (some t) 1:=ModuleRun.snoc ModuleRun.nil rfl hd hskip he ht
        cases hc:cut t with
        | false=>exact Or.inr (Or.inr ⟨s,c,rev,1,M,rr,hc⟩)
        | true=>
          obtain ⟨c',hr,_⟩:=M.returns rr hc
          exact Or.inr (Or.inl ⟨c',hr⟩)
    · have rr:ModuleRun g root rev cut (some t) (n+1):=ModuleRun.snoc R Hc hd rfl he ht
      cases hc:cut t with
      | false=>exact Or.inr (Or.inr ⟨root,c,rev,n+1,M,rr,hc⟩)
      | true=>
        obtain ⟨c',hr,_⟩:=M.returns rr hc
        exact Or.inr (Or.inl ⟨c',hr⟩)
  · exact Or.inl ht

theorem path_safe {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (D:SafeDispatch K B g cut rep) {s t:State} {n:Nat}
    (P:Segments.Path (RawAction g) s t n)
    (H:SafeState K B g cut rep s) : SafeState K B g cut rep t := by
  induction P with
  | nil=>exact H
  | cons h P ih=>exact ih (safe_state_closed K B D H h)

theorem all_reachable_no_error {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (D:SafeDispatch K B g cut rep) {s:State} {c:Config Stock} (H:rep s c)
    {t:State} {n:Nat} (P:Segments.Path (RawAction g) s t n) (d:Nat) (hd:d<4) :
    ∃ ans,transition g t d=.ok ans :=
  safe_state_no_error K B D (path_safe K B D P (Or.inr (Or.inl ⟨c,H⟩))) d hd

end HyperbolicBugma.GlobalNoError
