import RealFirstCompose

namespace HyperbolicBugma.RealFirstGoal
open HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.Game HyperbolicBugma.Segments
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.PackedStripSemantics HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.HubPacking HyperbolicBugma.RouteContraction
variable {Stock : Type} (K : LockContract Stock)
variable {S : Instance} {w : Nat} (B : Bandwidth S w)

/-- Once the simulated traveler has reached the abstract target branch,
its subsequent physical behavior is irrelevant for hardness soundness.
Unlike ordinary transport, no global clean-stock invariant is required
after entering this dedicated goal spur. -/
def EarlyDispatch (g : Geometry) (cut : State→Bool) (rep : Rep Stock) : Prop :=
  ∀ {s c u d},rep s c→d<4→transition g s d=.ok (some u)→(u.status=0∨u.status=1)→
    (∃ c',rep u c'∧Reach (PhysicalStep K B) c c')∨
    (∃ q,q.pos=loc B .goal∧Reach (PhysicalStep K B) c q)∨
    (∃ rev,d≠(if rev then 0 else 2)∧ModuleCert K B g cut rep s c rev)

theorem first_dispatch_early {g : Geometry} {cut : State→Bool} {rep : Rep Stock}
    (repCut : ∀ s c,rep s c→cut s=true)
    (dispatch : EarlyDispatch K B g cut rep)
    {s t : State} {c : Config Stock} (hr : rep s c)
    {k : Nat} (P : First (UsefulAction g) (endCut cut) s t k) :
    (∃ c',rep t c'∧Reach (PhysicalStep K B) c c')∨
    (∃ q,q.pos=loc B .goal∧Reach (PhysicalStep K B) c q) := by
  cases P with
  | hit he hcut=>
    obtain ⟨⟨d,hd,he⟩,hl⟩:=he
    rcases dispatch hr hd he hl with H|H|⟨rev,hskip,M⟩
    · exact Or.inl H
    · exact Or.inr H
    · have hs : ((none:Option State).isNone && d==(if rev then 0 else 2))=false := by simp [hskip]
      have hn:=M.noWin (ModuleRun.nil (g:=g) (root:=s) (rev:=rev) (cut:=cut)) rfl hd hs he
      have rr := ModuleRun.snoc (ModuleRun.nil (g:=g) (root:=s) (rev:=rev) (cut:=cut)) rfl hd hs he (hl.resolve_right hn)
      exact Or.inl (M.returns rr (hcut.resolve_right hn))
  | @extend s u t j he hcut P=>
    obtain ⟨⟨d,hd,he⟩,hl⟩:=he
    rcases dispatch hr hd he hl with ⟨c',hrep,_⟩|H|⟨rev,hskip,M⟩
    · exact False.elim (hcut (Or.inl (repCut u c' hrep)))
    · exact Or.inr H
    · have hs : ((none:Option State).isNone && d==(if rev then 0 else 2))=false := by simp [hskip]
      have h0:u.status=0:=hl.resolve_right (fun h=>hcut (Or.inr h))
      have hu:(some u).any cut=false:=by
        have hf : cut u≠true:=fun h=>hcut (Or.inl h)
        cases hh:cut u <;> simp_all
      have rr := ModuleRun.snoc (ModuleRun.nil (g:=g) (root:=s) (rev:=rev) (cut:=cut)) rfl hd hs he h0
      obtain ⟨hRun,hCut⟩:=module_continue K B M P rr rfl hu
      exact Or.inl (M.returns hRun hCut)

structure EarlyLayoutContract (g : Geometry) (cut : State→Bool) (rep : Rep Stock)
    (init : State) (hS : Valid S) [Inhabited Stock] : Prop where
  initial : rep init (initialPhysical K B)
  repCut : ∀ s c,rep s c→cut s=true
  repLive : ∀ s c,rep s c→s.status=0
  dispatch : EarlyDispatch K B g cut rep
  liftEdge : ∀ {s c y},rep s c→clean K c→PackedActual hS B (project K c) y→
     ∃ t c' n,rep t c'∧clean K c'∧project K c'=y∧Segments.Path (RawAction g) s t n
  finish : ∀ {s c},rep s c→c.pos=loc B .goal→clean K c→
     ∃ t n,t.status=1∧Segments.Path (RawAction g) s t n

theorem project_cut_visits_early {g : Geometry} {cut : State→Bool} {rep : Rep Stock}
    (repCut : ∀ s c,rep s c→cut s=true) (repLive : ∀ s c,rep s c→s.status=0)
    (dispatch : EarlyDispatch K B g cut rep)
    {s t : State} {n : Nat} (p : Visits (UsefulAction g) (endCut cut) s t n)
    (ht : t.status=1) {c : Config Stock} (hr : rep s c) :
    ∃ q,q.pos=loc B .goal∧Reach (PhysicalStep K B) c q := by
  induction p generalizing c with
  | nil h=>exact False.elim (by have hh:=repLive _ _ hr;omega)
  | cons first rest ih=>
    rcases first_dispatch_early K B repCut dispatch hr first with ⟨c',hr',hp⟩|⟨q,hq,hp⟩
    · obtain ⟨q,hq,hh⟩:=ih ht hr'
      exact ⟨q,hq,reach_trans hp hh⟩
    · exact ⟨q,hq,hp⟩

theorem actual_source_iff_early [Inhabited Stock] {g : Geometry} {cut : State→Bool}
    {rep : Rep Stock} {init : State} {hS : Valid S}
    (L : EarlyLayoutContract K B g cut rep init hS) :
    (∃ t n,Segments.Path (RawAction g) init t n∧t.status=1)↔solvable S := by
  constructor
  · rintro ⟨t,n,p,ht⟩
    have pp:=factor_at_cuts (winning_useful p ht) (show endCut cut t from Or.inr ht)
    obtain ⟨q,hq,hr⟩:=project_cut_visits_early K B L.repCut L.repLive L.dispatch pp ht L.initial
    exact (physical_source_iff K hS B).mp ⟨q,hq,hr⟩
  · intro h
    obtain ⟨bs,hr⟩:=(strip_source_iff hS B).mpr h
    obtain ⟨t,c,n,ht,hc,hp,hpath⟩:=lift_clean_reach K B L.liftEdge hr L.initial
      (initial_clean K hS B) (initial_project K hS B)
    have hq : c.pos=loc B .goal:=congrArg Prod.fst hp
    obtain ⟨u,k,hu,hfinish⟩:=L.finish ht hq hc
    exact ⟨u,n+k,path_append hpath hfinish,hu⟩

end HyperbolicBugma.RealFirstGoal
