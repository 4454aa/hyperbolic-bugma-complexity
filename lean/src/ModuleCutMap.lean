import ModuleEntryCarrier
namespace HyperbolicBugma.ModuleCutMap
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ModuleCutGeometry
open HyperbolicBugma.DamageFrame HyperbolicBugma.GuardedScan
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] longGeometry longRows cutPoses crossingGeometry normalCutPoses lockR19 crossR19

def locCut (poses : List (Nat×Nat)) (p : Nat) : Bool :=
  (poses.findIdx? (fun q=>q.1==p)).isSome

theorem locCut_iff {poses : List (Nat×Nat)} {p : Nat} :
    locCut poses p=true↔∃ h,(p,h)∈poses := by
  unfold locCut
  constructor
  · intro H
    obtain ⟨j,hj⟩:=Option.isSome_iff_exists.mp H
    obtain ⟨hj',hp⟩:=generic_cut_index hj
    have hmem:poses[j]!∈poses:=by rw [getElem!_pos poses j hj'];exact List.getElem_mem _
    rcases hc:poses[j]! with ⟨a,b⟩
    rw [hc] at hp
    simp at hp
    subst a
    exact ⟨b,by simpa [hc] using hmem⟩
  · rintro ⟨h,hm⟩
    cases hj:poses.findIdx? (fun q=>q.1==p) with
    | none=>have hcontr := List.findIdx?_eq_none_iff.mp hj (p,h) hm; simp at hcontr
    | some j=>rfl

def chartCut (poses : List (Nat×Nat)) (f : Nat→Nat) (s : State) : Bool :=
  locCut (poses.map (fun q=>(f q.1,q.2))) s.player

theorem cutAudit_members {g : Geometry} {R : Nat→Bool} {poses : List (Nat×Nat)}
    (H:cutAudit g R poses=true) {p h:Nat} (hm:(p,h)∈poses) : R p=true := by
  unfold cutAudit at H
  simp only [Bool.and_eq_true,beq_iff_eq] at H
  have ha:=List.all_eq_true.mp H.2 (p,h) hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  exact ha.1.1.1

theorem mapped_cut {g : Geometry} {R : Nat→Bool} {poses : List (Nat×Nat)} {f : Nat→Nat}
    (H:cutAudit g R poses=true)
    (hinj : ∀ {p q}, R p=true→R q=true→f p=f q→p=q) {s t : State}
    (hp:R s.player=true) (hmap:t.player=f s.player) :
    locCut poses s.player=chartCut poses f t := by
  apply Bool.eq_iff_iff.mpr
  unfold chartCut
  rw [locCut_iff,locCut_iff]
  constructor
  · rintro ⟨h,hm⟩
    exact ⟨h,List.mem_map.mpr ⟨(s.player,h),hm,by simp [hmap]⟩⟩
  · rintro ⟨h,hm⟩
    obtain ⟨q,hq,he⟩:=List.mem_map.mp hm
    rcases q with ⟨p,k⟩
    simp only [Prod.mk.injEq] at he
    have hp':p=s.player := hinj (cutAudit_members H hq) hp (he.1.trans hmap)
    subst p
    exact ⟨k,hq⟩

/-- If the global cut set agrees with the chart's own mapped cuts on
protected cells, true first-return recognition is inherited exactly
from the local original game; no path classification is assumed. -/
theorem mapped_global_cut {g : Geometry} {R : Nat→Bool} {poses : List (Nat×Nat)} {f : Nat→Nat}
    (H:cutAudit g R poses=true)
    (hinj : ∀ {p q}, R p=true→R q=true→f p=f q→p=q)
    {Cut:State→Bool} (Hcut:∀ s q,R q=true→s.player=f q→Cut s=chartCut poses f s)
    {s t : State} (hp:R s.player=true) (hmap:related (fun q=>R q=true) f (fun _=>0) s t) :
    locCut poses s.player=Cut t :=
  (mapped_cut H hinj hp hmap.2.1).trans (Hcut t s.player hp hmap.2.1).symm

end HyperbolicBugma.ModuleCutMap
