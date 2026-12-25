import EndpointReadyReduction
namespace HyperbolicBugma.SafeUntilGoal
open HyperbolicBugma.Game HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.RouteContraction HyperbolicBugma.GlobalNoError
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.EndpointReadyReduction
open HyperbolicBugma.Segments
variable {S:Instance} {w:Nat} (B:Bandwidth S w)

def DispatchUntil (g:Geometry) (cut:State→Bool) (rep:Rep Stock):Prop:=
  (∀ s c,rep s c→c.pos≠loc B .goal→∀ d<4,∃ t,transition g s d=.ok t) ∧
  (∀ {s c u d},rep s c→c.pos≠loc B .goal→d<4→transition g s d=.ok (some u)→(u.status=0∨u.status=1)→
    (∃ c',rep u c'∧Reach (PhysicalStep actualLongContract B) c c')∨
    (u.status=1∧∃ q,q.pos=loc B .goal∧Reach (PhysicalStep actualLongContract B) c q)∨
    (∃ rev,d≠(if rev then 0 else 2)∧SafeModule actualLongContract B g cut rep s c rev))

def Progress (g:Geometry) (cut:State→Bool) (rep:Rep Stock) (s:State):Prop :=
  (s.status≠0 ∧ s.status≠1) ∨
  (∃ c,rep s c∧Reach (PhysicalStep actualLongContract B) (initialPhysical actualLongContract B) c) ∨
  ∃ root c rev n,
    Reach (PhysicalStep actualLongContract B) (initialPhysical actualLongContract B) c ∧
    SafeModule actualLongContract B g cut rep root c rev ∧
    ModuleRun g root rev cut (some s) n ∧ cut s=false

theorem unreachable_goal (hS:Valid S) (H:¬solvable S) {c:Config Stock}
    (P:Reach (PhysicalStep actualLongContract B) (initialPhysical actualLongContract B) c):
    c.pos≠loc B .goal:=by
  intro he
  exact H ((physical_source_iff actualLongContract hS B).mp ⟨c,he,P⟩)

theorem progress_noerror (hS:Valid S) (H:¬solvable S)
    {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (D:DispatchUntil B g cut rep) {s:State} (P:Progress B g cut rep s)
    (d:Nat) (hd:d<4):∃ ans,transition g s d=.ok ans:=by
  rcases P with ⟨hs,_⟩|⟨c,Hc,Hr⟩|⟨root,c,rev,n,Hr,M,R,Hc⟩
  · exact ⟨none,by simp [transition,hs,Pure.pure,Except.pure]⟩
  · exact D.1 s c Hc (unreachable_goal B hS H Hr) d hd
  · exact M.noError R Hc hd rfl

theorem progress_not_win {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (Hlive:∀ s c,rep s c→s.status=0)
    {s:State} (P:Progress B g cut rep s):s.status≠1:=by
  rcases P with h|⟨c,hc,_⟩|⟨root,c,rev,n,_,M,R,Hc⟩
  · exact h.2
  · have h:=Hlive s c hc;omega
  · cases R with
    | snoc _ _ _ _ _ hs=>omega

theorem progress_closed (hS:Valid S) (H:¬solvable S)
    {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (D:DispatchUntil B g cut rep)
    (Hlive:∀ s c,rep s c→s.status=0)
    {s t:State} (P:Progress B g cut rep s) (Ha:RawAction g s t):Progress B g cut rep t:=by
  obtain ⟨d,hd,he⟩:=Ha
  by_cases ht:t.status=0
  · rcases P with hs|⟨c,Hc,Hr⟩|⟨root,c,rev,n,Hr,M,R,Hc⟩
    · exact False.elim (hs.1 (raw_source_live ⟨d,hd,he⟩))
    · rcases D.2 Hc (unreachable_goal B hS H Hr) hd he (Or.inl ht) with ⟨c',hr,hreach⟩|⟨h,_⟩|⟨rev,hn,M⟩
      · exact Or.inr (Or.inl ⟨c',hr,reach_trans Hr hreach⟩)
      · omega
      · have hskip:((none:Option State).isNone && d==(if rev then 0 else 2))=false:=by simp [hn]
        have rr:ModuleRun g s rev cut (some t) 1:=ModuleRun.snoc ModuleRun.nil rfl hd hskip he ht
        cases hc:cut t with
        | false=>exact Or.inr (Or.inr ⟨s,c,rev,1,Hr,M,rr,hc⟩)
        | true=>
          obtain ⟨c',hr,hreach⟩:=M.returns rr hc
          exact Or.inr (Or.inl ⟨c',hr,reach_trans Hr hreach⟩)
    · have rr:ModuleRun g root rev cut (some t) (n+1):=ModuleRun.snoc R Hc hd rfl he ht
      cases hc:cut t with
      | false=>exact Or.inr (Or.inr ⟨root,c,rev,n+1,Hr,M,rr,hc⟩)
      | true=>
        obtain ⟨c',hr,hreach⟩:=M.returns rr hc
        exact Or.inr (Or.inl ⟨c',hr,reach_trans Hr hreach⟩)
  · by_cases hw:t.status=1
    · rcases P with hs|⟨c,Hc,Hr⟩|⟨root,c,rev,n,Hr,M,R,Hc⟩
      · exact False.elim (hs.1 (raw_source_live ⟨d,hd,he⟩))
      · rcases D.2 Hc (unreachable_goal B hS H Hr) hd he (Or.inr hw) with ⟨c',hr,_⟩|⟨_,q,hq,hreach⟩|⟨rev,hn,M⟩
        · have h:=Hlive t c' hr;omega
        · exact False.elim ((unreachable_goal B hS H (reach_trans Hr hreach)) hq)
        · have hskip:((none:Option State).isNone && d==(if rev then 0 else 2))=false:=by simp [hn]
          exact False.elim (M.noWin ModuleRun.nil rfl hd hskip he hw)
      · exact False.elim (M.noWin R Hc hd rfl he hw)
    · exact Or.inl ⟨ht,hw⟩

theorem all_progress (hS:Valid S) (H:¬solvable S)
    {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (D:DispatchUntil B g cut rep) (Hlive:∀ s c,rep s c→s.status=0)
    {init t:State} (Hinit:rep init (initialPhysical actualLongContract B))
    {n:Nat} (P:Segments.Path (RawAction g) init t n):Progress B g cut rep t:=by
  have Hinitial:Progress B g cut rep init:=Or.inr (Or.inl ⟨_,Hinit,.refl _⟩)
  clear Hinit
  induction P with
  | nil=>exact Hinitial
  | cons ha P ih=>exact ih (progress_closed B hS H D Hlive Hinitial ha)

theorem unsolvable_noerror (hS:Valid S) (H:¬solvable S)
    {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (D:DispatchUntil B g cut rep) (Hlive:∀ s c,rep s c→s.status=0)
    {init:State} (Hinit:rep init (initialPhysical actualLongContract B)):
    ∀ t n,Segments.Path (RawAction g) init t n→∀ d<4,∃ ans,transition g t d=.ok ans:=by
  intro t n P d hd
  exact progress_noerror B hS H D (all_progress B hS H D Hlive Hinit P) d hd

theorem unsolvable_nowin (hS:Valid S) (H:¬solvable S)
    {g:Geometry} {cut:State→Bool} {rep:Rep Stock}
    (D:DispatchUntil B g cut rep) (Hlive:∀ s c,rep s c→s.status=0)
    {init:State} (Hinit:rep init (initialPhysical actualLongContract B)):
    ¬∃ t n,Segments.Path (RawAction g) init t n∧t.status=1:=by
  rintro ⟨t,n,P,ht⟩
  exact progress_not_win B Hlive (all_progress B hS H D Hlive Hinit P) ht


theorem source_ready_success (hS:Valid S)
    {g:Geometry} {R:Ready} {init:State}
    (Hready:R init .start (initialPhysical actualLongContract B).inventory)
    (L:ReadyLifts B g R)
    (Hfinish:∀ {s st},R s .goal st→clean actualLongContract ⟨loc B .goal,st⟩→
      ∃ t n,t.status=1∧Segments.Path (RawAction g) s t n)
    (H:solvable S):∃ t n,Segments.Path (RawAction g) init t n∧t.status=1:=by
  obtain ⟨u,hu,P⟩:=(HyperbolicBugma.PrivateHubExpansion.expansion_iff hS).mpr H
  have hc:=initial_clean actualLongContract hS B
  have he:=congrArg Prod.snd (initial_project actualLongContract hS B)
  obtain ⟨t,n,st,Ht,Hc,He,Hpath⟩:=ready_reach B L P Hready hc he
  rw [hu] at Ht Hc
  obtain ⟨v,k,Hv,Hpath'⟩:=Hfinish Ht Hc
  exact ⟨v,n+k,path_append Hpath Hpath',Hv⟩

#print axioms unsolvable_noerror
#print axioms unsolvable_nowin
end HyperbolicBugma.SafeUntilGoal
