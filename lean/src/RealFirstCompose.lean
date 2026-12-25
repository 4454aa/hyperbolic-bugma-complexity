import StripStockCore
import GameRules
import Segments
namespace HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.Game HyperbolicBugma.Segments
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.PackedStripSemantics HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.HubPacking HyperbolicBugma.RouteContraction

/-- Actual engine steps, no graph or pose approximation. -/
def RawAction (g : Geometry) (s t : State) : Prop :=
  ∃ d,d<4∧transition g s d=.ok (some t)
def UsefulAction (g : Geometry) (s t : State) : Prop :=
  RawAction g s t ∧ (t.status=0∨t.status=1)
def endCut (cut : State→Bool) (s : State) : Prop := cut s=true∨s.status=1

theorem raw_source_live {g : Geometry} {s t : State} (h : RawAction g s t) : s.status=0 := by
  obtain ⟨d,hd,he⟩:=h
  by_cases h0:s.status=0
  · exact h0
  · simp [transition,h0,Pure.pure,Except.pure] at he

theorem winning_useful {g : Geometry} {s t : State} {n : Nat}
    (p : Segments.Path (RawAction g) s t n) (ht : t.status=1) :
    Segments.Path (UsefulAction g) s t n := by
  induction p with
  | nil=>exact .nil _
  | @cons s u t n h p ih=>
    have hu : u.status=0∨u.status=1 := by
      cases p with
      | nil=>exact Or.inr ht
      | cons hu _=>exact Or.inl (raw_source_live hu)
    exact .cons ⟨h,hu⟩ (ih ht)

/-- Same indexed first-run relation as CrossingTheorems.Run. It is
replicated here only to check the general composition on GameRules
without re-running any native module certificates.  The concrete bridge
will prove the two relations equivalent by induction. -/
inductive ModuleRun (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) :
    Option State→Nat→Prop where
  | nil : ModuleRun g root rev cut none 0
  | snoc {v : Option State} {n d : Nat} {t : State} :
    ModuleRun g root rev cut v n→v.any cut=false→d<4→
    (v.isNone && d==(if rev then 0 else 2))=false→
    transition g (v.getD root) d=.ok (some t)→t.status=0→
    ModuleRun g root rev cut (some t) (n+1)

theorem module_path {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    {v : Option State} {n : Nat} (r : ModuleRun g root rev cut v n) :
    Segments.Path (RawAction g) root (v.getD root) n := by
  induction r with
  | nil=>exact .nil _
  | @snoc v n d t rr _ hd _ he _ ih=>
    have p:=path_append ih (Segments.Path.cons ⟨d,hd,he⟩ (Segments.Path.nil t))
    exact p

variable {Stock : Type} (K : LockContract Stock)
variable {S : Instance} {w : Nat} (B : Bandwidth S w)
abbrev Rep (Stock : Type) := State→Config Stock→Prop

/-- Local return certificate of an already instantiated concrete module.
Its fields only quantify prefixes and first returns of this one module.
The selected entry orientation controls precisely one excluded outward
direction.  Remote inventories and return payloads are checked by the
actual lock/cross geometry certificate. -/
structure ModuleCert (g : Geometry) (cut : State→Bool) (rep : Rep Stock)
    (root : State) (c : Config Stock) (rev : Bool) : Prop where
  noWin : ∀ {v n d t},ModuleRun g root rev cut v n→v.any cut=false→d<4→
    (v.isNone && d==(if rev then 0 else 2))=false→
    transition g (v.getD root) d=.ok (some t)→t.status≠1
  returns : ∀ {t n},ModuleRun g root rev cut (some t) n→cut t=true→
    ∃ c',rep t c'∧Reach (PhysicalStep K B) c c'

/-- At a true inactive board, a legal first engine action is either a
single empty-transport/room move, an actual goal-hit, or it enters one
specific protected module by a non-excluded direction. This quantifies
only one action at the boundary; no global path classification is
assumed. -/
def EntryDispatch (g : Geometry) (cut : State→Bool) (rep : Rep Stock) : Prop :=
  ∀ {s c u d},rep s c→d<4→transition g s d=.ok (some u)→(u.status=0∨u.status=1)→
    (∃ c',rep u c'∧Reach (PhysicalStep K B) c c')∨
    (u.status=1∧∃ q,q.pos=loc B .goal∧Reach (PhysicalStep K B) c q)∨
    (∃ rev,d≠(if rev then 0 else 2)∧ModuleCert K B g cut rep s c rev)

theorem module_continue {g : Geometry} {cut : State→Bool} {rep : Rep Stock}
    {root : State} {c : Config Stock} {rev : Bool}
    (M : ModuleCert K B g cut rep root c rev)
    {s t : State} {k : Nat} (P : First (UsefulAction g) (endCut cut) s t k)
    {v : Option State} {m : Nat} (rv : ModuleRun g root rev cut v m)
    (hv : v=some s) (hc : v.any cut=false) :
    ModuleRun g root rev cut (some t) (m+k) ∧ cut t=true := by
  induction P generalizing v m with
  | @hit s t he hcut=>
    obtain ⟨⟨d,hd,he⟩,hstat⟩:=he
    have hskip : (v.isNone && d==(if rev then 0 else 2))=false := by rw [hv];rfl
    have he' : transition g (v.getD root) d=.ok (some t) := by rwa [hv]
    have hno:=M.noWin rv hc hd hskip he'
    exact ⟨ModuleRun.snoc rv hc hd hskip he' (hstat.resolve_right hno),hcut.resolve_right hno⟩
  | @extend s u t n he hcut P ih=>
    obtain ⟨⟨d,hd,he⟩,hstat⟩:=he
    have hskip : (v.isNone && d==(if rev then 0 else 2))=false := by rw [hv];rfl
    have he' : transition g (v.getD root) d=.ok (some u) := by rwa [hv]
    have h0 : u.status=0 := hstat.resolve_right (fun h=>hcut (Or.inr h))
    have hu : (some u).any cut=false := by
      have hf:cut u≠true:=fun h=>hcut (Or.inl h)
      cases hh:cut u <;> simp_all
    have rv' := ModuleRun.snoc rv hc hd hskip he' h0
    have rr:=ih rv' rfl hu
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using rr

/-- Complete classification of an arbitrary first visit by the first
actual action. The proof never assumes a bound on the time to return. -/
theorem first_dispatch {g : Geometry} {cut : State→Bool} {rep : Rep Stock}
    (repCut : ∀ s c,rep s c→cut s=true)
    (dispatch : EntryDispatch K B g cut rep)
    {s t : State} {c : Config Stock} (hr : rep s c)
    {k : Nat} (P : First (UsefulAction g) (endCut cut) s t k) :
    (∃ c',rep t c'∧Reach (PhysicalStep K B) c c')∨
    (∃ q,q.pos=loc B .goal∧Reach (PhysicalStep K B) c q) := by
  cases P with
  | hit he hcut=>
    obtain ⟨⟨d,hd,he⟩,hl⟩:=he
    rcases dispatch hr hd he hl with H|⟨_,H⟩|⟨rev,hskip,M⟩
    · exact Or.inl H
    · exact Or.inr H
    · have hs : ((none:Option State).isNone && d==(if rev then 0 else 2))=false := by simp [hskip]
      have hn:=M.noWin (ModuleRun.nil (g:=g) (root:=s) (rev:=rev) (cut:=cut)) rfl hd hs he
      have rr := ModuleRun.snoc (ModuleRun.nil (g:=g) (root:=s) (rev:=rev) (cut:=cut)) rfl hd hs he (hl.resolve_right hn)
      exact Or.inl (M.returns rr (hcut.resolve_right hn))
  | @extend s u t j he hcut P=>
    obtain ⟨⟨d,hd,he⟩,hl⟩:=he
    rcases dispatch hr hd he hl with ⟨c',hrep,_⟩|⟨hwin,H⟩|⟨rev,hskip,M⟩
    · exact False.elim (hcut (Or.inl (repCut u c' hrep)))
    · exact False.elim (hcut (Or.inr hwin))
    · have hs : ((none:Option State).isNone && d==(if rev then 0 else 2))=false := by simp [hskip]
      have h0:u.status=0:=hl.resolve_right (fun h=>hcut (Or.inr h))
      have hu:(some u).any cut=false:=by
        have hf : cut u≠true:=fun h=>hcut (Or.inl h)
        cases hh:cut u <;> simp_all
      have rr := ModuleRun.snoc (ModuleRun.nil (g:=g) (root:=s) (rev:=rev) (cut:=cut)) rfl hd hs he h0
      obtain ⟨hRun,hCut⟩:=module_continue K B M P rr rfl hu
      exact Or.inl (M.returns hRun hCut)

/-- The map-dependent obligations needed to close the global reduction.
They are stated in terms of actual one-step transport, single-module
visit certificates, and actual local witnesses for one logical edge. The
remaining geometry construction must instantiate them; this is not an
assertion that arbitrary placements satisfy the contracts. -/
structure LayoutContract (g : Geometry) (cut : State→Bool) (rep : Rep Stock)
    (init : State) (hS : Valid S) [Inhabited Stock] : Prop where
  initial : rep init (initialPhysical K B)
  repCut : ∀ s c,rep s c→cut s=true
  repLive : ∀ s c,rep s c→s.status=0
  dispatch : EntryDispatch K B g cut rep
  liftEdge : ∀ {s c y},rep s c→clean K c→PackedActual hS B (project K c) y→
     ∃ t c' n,rep t c'∧clean K c'∧project K c'=y∧Segments.Path (RawAction g) s t n
  finish : ∀ {s c},rep s c→c.pos=loc B .goal→clean K c→
     ∃ t n,t.status=1∧Segments.Path (RawAction g) s t n

theorem project_cut_visits {g : Geometry} {cut : State→Bool} {rep : Rep Stock}
    (repCut : ∀ s c,rep s c→cut s=true) (repLive : ∀ s c,rep s c→s.status=0)
    (dispatch : EntryDispatch K B g cut rep)
    {s t : State} {n : Nat} (p : Visits (UsefulAction g) (endCut cut) s t n)
    (ht : t.status=1) {c : Config Stock} (hr : rep s c) :
    ∃ q,q.pos=loc B .goal∧Reach (PhysicalStep K B) c q := by
  induction p generalizing c with
  | nil h=>exact False.elim (by have hh:=repLive _ _ hr;omega)
  | cons first rest ih=>
    rcases first_dispatch K B repCut dispatch hr first with ⟨c',hr',hp⟩|⟨q,hq,hp⟩
    · obtain ⟨q,hq,hh⟩:=ih ht hr'
      exact ⟨q,hq,reach_trans hp hh⟩
    · exact ⟨q,hq,hp⟩

theorem lift_clean_reach {g : Geometry} {rep : Rep Stock} {hS : Valid S}
    (liftEdge : ∀ {s c y},rep s c→clean K c→PackedActual hS B (project K c) y→
     ∃ t c' n,rep t c'∧clean K c'∧project K c'=y∧Segments.Path (RawAction g) s t n)
    {x y : _} (r : Reach (PackedActual hS B) x y) {s : State} {c : Config Stock}
    (hr : rep s c) (hc : clean K c) (he : project K c=x) :
    ∃ t c' n,rep t c'∧clean K c'∧project K c'=y∧Segments.Path (RawAction g) s t n := by
  induction r with
  | refl=>exact ⟨s,c,0,hr,hc,he,.nil _⟩
  | snoc _ hs ih=>
    obtain ⟨u,c',k,hu,hc',hp,hpath⟩:=ih
    rw [←hp] at hs
    obtain ⟨t,c'',m,hrt,hct,hpt,ht⟩:=liftEdge hu hc' hs
    exact ⟨t,c'',k+m,hrt,hct,hpt,path_append hpath ht⟩

/-- Once the concrete protected regions, transport paths and initial
board have the stated local contracts, winning in the actual game is
equivalent to the exact bounded-bandwidth gadget source. The proof
includes all dirty first returns and all finite winning paths. -/
theorem actual_source_iff [Inhabited Stock] {g : Geometry} {cut : State→Bool}
    {rep : Rep Stock} {init : State} {hS : Valid S}
    (L : LayoutContract K B g cut rep init hS) :
    (∃ t n,Segments.Path (RawAction g) init t n∧t.status=1)↔solvable S := by
  constructor
  · rintro ⟨t,n,p,ht⟩
    have pp:=factor_at_cuts (winning_useful p ht) (show endCut cut t from Or.inr ht)
    obtain ⟨q,hq,hr⟩:=project_cut_visits K B L.repCut L.repLive L.dispatch pp ht L.initial
    exact (physical_source_iff K hS B).mp ⟨q,hq,hr⟩
  · intro h
    obtain ⟨bs,hr⟩:=(strip_source_iff hS B).mpr h
    obtain ⟨t,c,n,ht,hc,hp,hpath⟩:=lift_clean_reach K B L.liftEdge hr L.initial
      (initial_clean K hS B) (initial_project K hS B)
    have hq : c.pos=loc B .goal:=congrArg Prod.fst hp
    obtain ⟨u,k,hu,hfinish⟩:=L.finish ht hq hc
    exact ⟨u,n+k,path_append hpath hfinish,hu⟩

end HyperbolicBugma.RealFirstCompose
