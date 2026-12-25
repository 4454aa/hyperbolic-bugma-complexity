import RootChartData
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances

theorem readiness_single {j : Nat} {T : Network} (hT : periodicReference=some T)
    {r u : Nat} {ls : Table}
    (hs : ls.size=special T+2)
    (hp : present ls u=true) (hw : rootSingleAt T r ls u=true) :
    RootChartReady (.single j) T r u := by
  have hg : groupAllowed (.single j) [10,14] := by
    intro i hi
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> simp [WindowKind.allowedLayer]
  have hAt := periodic_network_atlas (buildPeriodic_reference hT)
  have hs' := periodic_special (buildPeriodic_reference hT)
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hp
  have hbound:=lookup_bound ha
  rw [hs] at hbound
  unfold rootSingleAt at hw
  rw [hp] at hw
  simp only [Bool.not_true,if_false] at hw
  unfold RootChartReady
  by_cases hspecial : u=special T
  · subst u
    have hn : special T≠win T := by unfold win;omega
    simp only [hn,beq_iff_eq,if_false,if_true,beq_self_eq_true,bne_self_eq_false,Bool.false_and,Bool.false_eq_true,Bool.and_eq_true] at hw ⊢
    intro x hx
    change middleZone x
    exact of_decide_eq_true (List.all_eq_true.mp hw x (by simpa only [hAt] using hx))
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
        have hh : ∀ x∈queries refAtlas u,(WindowKind.single j).query x := by
          intro x hx
          change middleZone x
          exact of_decide_eq_true (List.all_eq_true.mp hw x (by simpa only [hAt] using hx))
        have he : 4*(u/4)+u%4=u := by omega
        have hq' : (WindowKind.single j).query (pFrames 4)[u/4]!.c0 := by
          rw [← row_center_eq (pFrames 4) (u/4) hp']
          have hm:=query_center refAtlas (u/4) (u%4) (by omega)
          rw [he] at hm
          exact hh _ hm
        exact ⟨hv,hq',fun _=>hh⟩


end HyperbolicBugma.GlobalTransport
