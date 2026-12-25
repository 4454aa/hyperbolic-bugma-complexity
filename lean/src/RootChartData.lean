import MoveChoicesChart
import PortChartData
import PeriodicBase
import SingleReference
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances

theorem reference_port_root {kind : WindowKind} {T : Network} (hT : periodicReference=some T)
    {g : List Nat} (hg : groupAllowed kind g) {j : Nat} (hj : j/2∈g) :
    j<64 ∧ T.ports[j]!<4*(pFrames 4).size ∧ kind.query (pFrames 4)[T.ports[j]!/4]!.c0 := by
  have h:=hg _ hj
  have h0 : j<64 := by omega
  let l:=j/2/8
  let k:=j/2%8
  let r:=j%2
  have hl : l<4 := by dsimp [l];omega
  have hk : k<8 := by dsimp [k];omega
  have hr : r<2 := by dsimp [r];omega
  have he : 2*(8*l+k)+r=j := by dsimp [l,k,r];omega
  have hs := reference_port_slot hT hl hk hr
  rw [he] at hs
  exact ⟨h0,by omega,by rw [hs.2];exact allowed_port_query h.2 hk false⟩

theorem root_port_find {kind : WindowKind} {T : Network} (hT : periodicReference=some T)
    {g : List Nat} (hg : groupAllowed kind g) {u j : Nat}
    (h : T.ports.toList.findIdx? (fun x=>x==u)=some j)
    (hj : j/2∈g) : u<4*(pFrames 4).size ∧ kind.query (pFrames 4)[u/4]!.c0 := by
  obtain ⟨hi,he,_⟩:=List.findIdx?_eq_some_iff_getElem.mp h
  have hpred:=beq_iff_eq.mp he
  have hi' : j<T.ports.size := by simpa using hi
  have he' : T.ports[j]! = u := by
    rw [getElem!_pos T.ports j hi']
    simpa using hpred
  have hp := reference_port_root hT hg hj
  rw [he'] at hp
  exact hp.2

/-- Every reachable pose either is a terminal, is a cut with its geometric
center in the chart, or has an entire local query window in the chart. -/
def RootChartReady (kind : WindowKind) (T : Network) (r : Nat) (u : Nat) : Prop :=
  if u=special T then (∀ x∈queries refAtlas T.ports[r]!,kind.query x)
  else if u=win T then True
  else u<special T ∧ kind.query (pFrames 4)[u/4]!.c0 ∧
      (T.cut[u/4]!.isSome=false→∀ x∈queries refAtlas u,kind.query x)

theorem readiness_of_checks {kind : WindowKind} {T : Network} (hT : periodicReference=some T)
    {r u : Nat} {g : List Nat} {ls : Table}
    (hg : groupAllowed kind g)
    (hq : ∀ x,windowQuery g x=true→kind.query x)
    (hs : ls.size=special T+2)
    (hp : present ls u=true) (hw : rootWindowAt T r g ls u=true) :
    RootChartReady kind T r u := by
  have hAt := periodic_network_atlas (buildPeriodic_reference hT)
  have hs' := periodic_special (buildPeriodic_reference hT)
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hp
  have hbound:=lookup_bound ha
  rw [hs] at hbound
  unfold rootWindowAt at hw
  rw [hp] at hw
  simp only [Bool.not_true,if_false] at hw
  unfold RootChartReady
  by_cases hspecial : u=special T
  · subst u
    have hn : special T≠win T := by unfold win;omega
    simp only [hn,beq_iff_eq,if_false,if_true,beq_self_eq_true,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,Bool.and_eq_true] at hw ⊢
    intro x hx
    apply hq
    exact List.all_eq_true.mp hw.2 x (by simpa only [hAt] using hx)
  · have huNe : (u == special T)=false := by simpa using hspecial
    simp only [hspecial,if_false,huNe,bne,Bool.not_false,if_true,true_and] at hw ⊢
    by_cases hwin : u=win T
    · simp [hwin]
    · have hv : u<special T := by unfold win at hwin;omega
      have hp' : u/4<(pFrames 4).size := by omega
      have hwNe : (u==win T)=false := by simpa using hwin
      simp only [hwin,if_false,hwNe,Bool.false_eq_true] at hw ⊢
      by_cases hc : T.cut[u/4]!.isSome=true
      · simp only [hc,Bool.true_and,Bool.and_self,if_true] at hw
        cases hf : T.ports.toList.findIdx? (fun x=>x==u) with
        | none=>simp [hf] at hw
        | some j=>
          simp only [hf,List.contains_iff_mem] at hw
          have hq':=root_port_find hT hg hf hw
          exact ⟨hv,hq'.2,by simp [hc]⟩
      · have hc' : T.cut[u/4]!.isSome=false := by simpa using hc
        simp only [hc',Bool.true_and,Bool.and_false,if_false,Bool.false_eq_true,Bool.and_eq_true,true_and,and_false] at hw
        have hh : ∀ x∈queries refAtlas u,kind.query x := by
          intro x hx
          exact hq x (List.all_eq_true.mp hw.2 x (by simpa only [hAt] using hx))
        have he : 4*(u/4)+u%4=u := by omega
        have hq' : kind.query (pFrames 4)[u/4]!.c0 := by
          rw [← row_center_eq (pFrames 4) (u/4) hp']
          have hm:=query_center refAtlas (u/4) (u%4) (by omega)
          rw [he] at hm
          exact hh _ hm
        exact ⟨hv,hq',fun _=>hh⟩

end HyperbolicBugma.GlobalTransport
