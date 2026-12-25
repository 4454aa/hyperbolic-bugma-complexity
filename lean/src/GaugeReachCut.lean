import GaugePlayerRegion
import FrameRuns
namespace HyperbolicBugma.FrameRuns
open HyperbolicBugma.Game HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.ReadAudit HyperbolicBugma.DamageFrame

/-- Actual cut correspondence is required only for source-reachable states.
This is essential for maps with several modules: a total reindex function
may send irrelevant off-region source cells onto alien cuts. -/
def ReachCut (g : Geometry) (root : State) (rev : Bool) (cut Cut : State→Bool)
    (rel : State→State→Prop) : Prop :=
  ∀ {v V n},Run g root rev cut v n→VRel rel v V→v.any cut=V.any Cut

theorem reflect_reachCut {g G : Geometry} {root Root : State} {rev : Bool}
    {cut Cut : State→Bool} {rel : State→State→Prop}
    (hcut : ReachCut g root rev cut Cut rel)
    (hstatus : ∀ s t,rel s t→s.status=t.status)
    (hb : Bridge g G root Root rev cut Cut rel)
    {V : Option State} {n : Nat} (r : Run G Root rev Cut V n) :
    ∃ v,Run g root rev cut v n ∧ VRel rel v V := by
  induction r with
  | nil=>exact ⟨none,Run.nil,trivial⟩
  | @snoc V n d t r hcu hd hskip ht hstat ih=>
    obtain ⟨v,rv,hr⟩:=ih
    have hc : v.any cut=false := (hcut rv hr).trans hcu
    have hs : (v.isNone && d==(if rev then 0 else 2))=false := by rw [isNone_rel hr]; exact hskip
    obtain ⟨s,htr,hrel⟩:=result_right (hb rv hr hc hd hs) ht
    have hst : s.status=0 := (hstatus s t hrel).trans hstat
    exact ⟨some s,Run.snoc rv hc hd hs htr hst,hrel⟩

theorem lift_reachCut {g G : Geometry} {root Root : State} {rev : Bool}
    {cut Cut : State→Bool} {rel : State→State→Prop}
    (hcut : ReachCut g root rev cut Cut rel)
    (hstatus : ∀ s t,rel s t→s.status=t.status)
    (hb : Bridge g G root Root rev cut Cut rel)
    {v : Option State} {n : Nat} (r : Run g root rev cut v n) :
    ∃ V,Run G Root rev Cut V n ∧ VRel rel v V := by
  induction r with
  | nil=>exact ⟨none,Run.nil,trivial⟩
  | @snoc v n d s r hcu hd hskip ht hstat ih=>
    obtain ⟨V,rV,hr⟩:=ih
    have hc : V.any Cut=false := (hcut r hr).symm.trans hcu
    have hs : (V.isNone && d==(if rev then 0 else 2))=false := by rw [←isNone_rel hr]; exact hskip
    obtain ⟨t,htr,hrel⟩:=result_left (hb r hr hcu hd hskip) ht
    have hst : t.status=0 := (hstatus s t hrel).symm.trans hstat
    exact ⟨some t,Run.snoc rV hc hd hs htr hst,hrel⟩

theorem reflect_some_reachCut {g G : Geometry} {root Root : State} {rev : Bool}
    {cut Cut : State→Bool} {rel : State→State→Prop}
    (hcut : ReachCut g root rev cut Cut rel)
    (hstatus : ∀ s t,rel s t→s.status=t.status)
    (hb : Bridge g G root Root rev cut Cut rel)
    {t : State} {n : Nat} (r : Run G Root rev Cut (some t) n) :
    ∃ s,Run g root rev cut (some s) n ∧ rel s t := by
  obtain ⟨v,hr,hrel⟩:=reflect_reachCut hcut hstatus hb r
  cases v with
  | none=>exact False.elim hrel
  | some s=>exact ⟨s,hr,hrel⟩

theorem lift_some_reachCut {g G : Geometry} {root Root : State} {rev : Bool}
    {cut Cut : State→Bool} {rel : State→State→Prop}
    (hcut : ReachCut g root rev cut Cut rel)
    (hstatus : ∀ s t,rel s t→s.status=t.status)
    (hb : Bridge g G root Root rev cut Cut rel)
    {s : State} {n : Nat} (r : Run g root rev cut (some s) n) :
    ∃ t,Run G Root rev Cut (some t) n ∧ rel s t := by
  obtain ⟨v,hr,hrel⟩:=lift_reachCut hcut hstatus hb r
  cases v with
  | none=>exact False.elim hrel
  | some t=>exact ⟨t,hr,hrel⟩

theorem certifiedReachCut {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {f off : Nat→Nat} {g : Geometry} {root Root : State} {rev : Bool}
    {cut Cut : State→Bool}
    (ha : CertifiedActions D Q R g root rev cut) (hroot : sourceLive R root) (hp : R root.player=true)
    (hcut : ∀ s t, R s.player=true→related (fun q=>R q=true) f off s t→cut s=Cut t) :
    ReachCut g root rev cut Cut (moduleRel R f off Root) := by
  intro v V n hr h
  cases v with
  | none=>cases V with | none=>rfl | some t=>exact False.elim h
  | some s=>
    cases V with
    | none=>exact False.elim h
    | some t=>
      exact hcut s t (sourceRun_playerRegion_certified ha hroot hp hr) h.1
end HyperbolicBugma.FrameRuns
