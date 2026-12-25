import CutBoardData
import CompactStrictAll
import PeriodicCutCore
import PortWindow
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit
open HyperbolicBugma.DamageFrame HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames cuts pFrames

def globalLiveCut (n : Nat) (s : Game.State) : Bool :=
  (List.range (8*n)).any (fun i=>compactIndex n (i/8) ((i%8)/4) cuts[i%4]!.p==s.player)
def globalCut (n : Nat) (s : Game.State) : Prop := globalLiveCut n s=true ∨ s.status=1

theorem cut_size : cuts.size=4 := by native_decide

theorem compactCut_iff (s : Game.State) :
    compactCut s=true ↔ ∃ j<4,cuts[j]!.p=s.player := by
  unfold compactCut cutIndex
  rw [cut_size]
  change ((List.range 4).find? (fun i=>cuts[i]!.p==s.player)).isSome ↔ _
  rw [List.find?_isSome]
  simp only [List.mem_range,beq_iff_eq]

theorem globalLiveCut_iff (n : Nat) (s : Game.State) :
    globalLiveCut n s=true ↔ ∃ l<n,∃ b<2,∃ j<4,compactIndex n l b cuts[j]!.p=s.player := by
  unfold globalLiveCut
  simp only [List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i/8,by omega,(i%8)/4,by omega,i%4,by omega,he⟩
  · rintro ⟨l,hl,b,hb,j,hj,he⟩
    refine ⟨8*l+4*b+j,by omega,?_⟩
    rwa [show (8*l+4*b+j)/8=l by omega,show ((8*l+4*b+j)%8)/4=b by omega,
      show (8*l+4*b+j)%4=j by omega]

theorem compact_global_cut_match {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    {s t : Game.State} (hp : compactR s.player=true)
    (hrel : related (fun q=>compactR q=true) (compactIndex n l b) (compactOff n l b) s t) :
    compactCut s=globalLiveCut n t := by
  have hiff : compactCut s=true ↔ globalLiveCut n t=true := by
    rw [compactCut_iff,globalLiveCut_iff,hrel.2.1]
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨l,hl,b,hb,j,hj,congrArg (compactIndex n l b) he⟩
    · rintro ⟨l',hl',b',hb',j,hj,he⟩
      have hslot:=compactR_slot hp
      have hcslot:=compactR_slot (cut_slots hj).1
      obtain ⟨hlb,hbb⟩:=compact_slots_disjoint hn hl' hl hb' hb hcslot hslot he
      subst l';subst b'
      exact ⟨j,hj,compactIndex_inj hb _ _ he⟩
  cases h1:compactCut s <;> cases h2:globalLiveCut n t <;> simp_all

theorem TimerCutData.isGlobalCut {n : Nat} (d : TimerCutData n) : globalLiveCut n d.phys=true := by
  apply (globalLiveCut_iff _ _).mpr
  exact ⟨d.l,d.hl,d.b,d.hb,d.j,d.hj,d.player_port.symm⟩

theorem global_network_cut {n : Nat} (hn : 3≤n) {T : Network} (hT : buildPeriodic n=some T)
    {s : Game.State} (hp : s.player<(pFrames n).size) :
    T.cut[s.player]!.isSome=globalLiveCut n s := by
  have hiff : T.cut[s.player]!.isSome=true ↔ globalLiveCut n s=true := by
    rw [periodic_cut hT hp,globalLiveCut_iff,ports_mem_iff]
    constructor
    · rintro ⟨l,hl,k,hk,he⟩
      have hb : k/4<2 := by omega
      have hj : k%4<4 := by omega
      have hh:= (compact_cut_centers hn hl hb hj).1
      have he' : 4*(k/4)+k%4=k := by omega
      rw [he'] at hh
      have hslot:=compactR_slot (cut_slots hj).1
      have hB:=(compact_frame_at hn hl hb hslot.1 hslot.2).1
      have hN : ((pFrames n).toList.map Frame.c0).Nodup := by simp [pFrames,periodic_centers,map_nodup]
      exact ⟨l,hl,k/4,hb,k%4,hj,array_center_inj hN hB hp (hh.trans he.symm)⟩
    · rintro ⟨l,hl,b,hb,j,hj,he⟩
      have hh:=(compact_cut_centers hn hl hb hj).1
      rw [he] at hh
      exact ⟨l,hl,4*b+j,by omega,hh⟩
  cases h1:T.cut[s.player]!.isSome <;> cases h2:globalLiveCut n s <;> simp_all

/-- Actual compiled all-seed return theorem with the cut predicate of the
entire periodic board, rather than just the active region. -/
theorem TimerCutData.all_runs {n : Nat} (hn : 3≤n) (d : TimerCutData n) :
    (∀ {s k},CrossingTheorems.Run (normalizedCompactGeometry (d.b==1)) (normalizedRoot d.b d.root) d.rev compactCut (some s) k→
      ∃ t,CrossingTheorems.Run (timerInitialGeometry n) d.phys d.rev (globalLiveCut n) (some t) k ∧
        moduleRel compactR (compactIndex n d.l d.b) (compactOff n d.l d.b) d.phys s t) ∧
    (∀ {t k},CrossingTheorems.Run (timerInitialGeometry n) d.phys d.rev (globalLiveCut n) (some t) k→
      ∃ s,CrossingTheorems.Run (normalizedCompactGeometry (d.b==1)) (normalizedRoot d.b d.root) d.rev compactCut (some s) k ∧
        moduleRel compactR (compactIndex n d.l d.b) (compactOff n d.l d.b) d.phys s t) := by
  have hg:=d.goalOutside hn
  exact compactActualAll (Cut:=globalLiveCut n) hn d.hl d.hb (g':=timerInitialGeometry n) rfl (timer_short_geometry_sweep n)
    d.seed_mem d.hroot (d.related hn) (timer_geometry_size (b:=d.b) hn) d.sentinel hg.1 hg.2
    (fun _ _ hp hrel=>compact_global_cut_match hn d.hl d.hb hp hrel)
end HyperbolicBugma.GlobalTransport
