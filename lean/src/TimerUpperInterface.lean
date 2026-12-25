import AbstractEdgeView
import ExactLockLift
import TimerLowerInterface
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments HyperbolicBugma.HaloTransport
open HyperbolicBugma.MacroTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def CleanTimerRelation (n : Nat) (s : Game.State) : Completed n→Prop
  | .live a=>∃ d : TimerCutData n,s=d.phys ∧ a=d.abs ∧ d.clean ∧ d.rev=false
  | .win=>s.status=1

def NormalWireLifts (n : Nat) : Prop :=
  ∀ (d : TimerCutData n) (l p q k : Nat),
    d.clean→d.rev=false→l<n→(p,q,k)∈wires (l+1==n)→d.abs.port=8*l+portCode p→
      ∃ D : TimerCutData n,D.clean ∧ D.rev=false ∧
        D.abs=⟨8*l+portCode q,stockLabels n d.get⟩ ∧
        ∃ m,Segments.Path (actualAction (timerInitialGeometry n)) d.phys D.phys m ∧ m≤2*k

def NormalAttackLift (n : Nat) : Prop :=
  ∀ (d : TimerCutData n),d.clean→d.rev=false→d.abs=right n→
    ∃ t m,t.status=1 ∧ Segments.Path (actualAction (timerInitialGeometry n)) d.phys t m ∧ m≤20

theorem live_path_actual {g : Geometry} {s t : Game.State} {k : Nat}
    (h : Segments.Path (actualLiveAction g) s t k) : Segments.Path (actualAction g) s t k := by
  induction h with
  | nil=>exact Segments.Path.nil _
  | cons h _ ih=>exact Segments.Path.cons h.1 ih

theorem timer_regular_lift {n : Nat} (hn : 3≤n) (hwire : NormalWireLifts n)
    (d : TimerCutData n) (hclean : d.clean) (hrev : d.rev=false)
    {a : RecursivePhysical.State n} {k : Nat} (he : RecursivePhysical.Edge d.abs a k) :
    ∃ t m,CleanTimerRelation n t (.live a) ∧
      Segments.Path (actualAction (timerInitialGeometry n)) d.phys t m ∧ m≤2*k := by
  have hstock : d.abs.stock=labelsFrom n (fun i=>seedLock (d.get i)):=by
    rw [labelsFrom_seed];rfl
  rcases edge_view he hstock with H|H
  · obtain ⟨l,hl,p,q,hw,hp,ha⟩:=H
    obtain ⟨D,hc,hr,hD,m,hpath,hm⟩:=hwire d l p q k hclean hrev hl hw hp
    rw [labelsFrom_seed] at ha
    exact ⟨D.phys,m,⟨D,rfl,ha.trans hD.symm,hc,hr⟩,hpath,hm⟩
  · obtain ⟨l,hl,b,hb,j,hj,j',hj',r,hp,hx,ha,hk⟩:=H
    have hp' : 8*d.l+4*d.b+d.j=8*l+4*b+j:=hp
    have hdl:=d.hl
    have hdb:=d.hb
    have hdj:=d.hj
    have hl':l=d.l:=by omega
    have hb':b=d.b:=by omega
    have hJ:j=d.j:=by omega
    subst l;subst b;subst j
    obtain ⟨r',hr',hport,hlabel,hc,hpath⟩:=clean_lock_lift_exact hn d hclean hrev hj' hx
    let D:=d.returned r' hr'
    have hEq:D.abs=a:=by
      rw [ha]
      change (⟨8*d.l+4*d.b+r'.atPort,stockLabels n (stockUpdate d.get (2*d.l+d.b) r')⟩ : RecursivePhysical.State n) = _
      rw [hport,←hlabel,labelsFrom_update]
    have hcost:seedCost d.seed=k:=by rw [hk];unfold seedCost;rw [show d.seed.atPort=d.j from d.hport]
    refine ⟨D.phys,seedCost d.seed,⟨D,rfl,hEq.symm,hc,rfl⟩,live_path_actual hpath,?_⟩
    omega

theorem timer_upper {n : Nat} (hn : 3≤n) (hwire : NormalWireLifts n) (hattack : NormalAttackLift n)
    {s : Game.State} (hs : CleanTimerRelation n s (.live (left n))) :
    ∃ t k,t.status=1 ∧ Segments.Path (actualAction (timerInitialGeometry n)) s t k ∧ k≤2*(11894*2^n-20356) := by
  have liftEdge : ∀ {s : Game.State} {a b : Completed n} {m : Nat}, CleanTimerRelation n s a→CompletedEdge n a b m→
    ∃ t k,CleanTimerRelation n t b ∧ Segments.Path (actualAction (timerInitialGeometry n)) s t k ∧ k≤2*m := by
    intro S a b m hrel he
    cases he with
    | regular he=>
      obtain ⟨d,rfl,rfl,hc,hr⟩:=hrel
      exact timer_regular_lift hn hwire d hc hr he
    | attack=>
      obtain ⟨d,rfl,e,hc,hr⟩:=hrel
      obtain ⟨t,k,hwin,hp,hbound⟩:=hattack d hc hr e.symm
      exact ⟨t,k,hwin,hp,hbound⟩
  cases n with
  | zero=>omega
  | succ n=>
    have h:WPath (CompletedEdge (n+1)) (.live (left (n+1))) .win (11894*2^(n+1)-20356):=by
      rw [←completed_cost n];exact (completed_optimum n).1
    obtain ⟨t,k,hrel,hpath,hk⟩:=lift_rel_bounded (C:=2) (edge:=CompletedEdge (n+1))
      (clean:=CleanTimerRelation (n+1)) (step:=actualAction (timerInitialGeometry (n+1)))
      (fun h e=>liftEdge h e) h hs
    exact ⟨t,k,hrel,hpath,hk⟩

end HyperbolicBugma.GlobalTransport
