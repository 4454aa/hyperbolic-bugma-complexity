import GaugeSourceLive
import MirrorCompactDefs
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.MirrorTemplate
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def rootLiveCheck (s : State) : Bool :=
  s.status==0 && s.cells[s.player]!.id==1 && regionNoEnemyB compactR s

def compactRootLiveCheck (r : Seed) (rev : Bool) : Bool :=
  match compactTwinRoot r rev with
  | none=>false
  | some s=>rootLiveCheck s && rootLiveCheck (mirrorState s)

theorem compactRootLive_checked : seeds.all (fun r=>compactRootLiveCheck r false && compactRootLiveCheck r true)=true := by native_decide

theorem rootLiveCheck_sound {s : State} (h : rootLiveCheck s=true) : sourceLive compactR s := by
  simp only [rootLiveCheck,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,regionNoEnemyB_sound h.2⟩

theorem compactRootLive {r : Seed} {rev : Bool} {s : State}
    (hr : r∈seeds) (hs : compactTwinRoot r rev=some s) :
    sourceLive compactR s ∧ sourceLive compactR (mirrorState s) := by
  have hh:=List.all_eq_true.mp compactRootLive_checked r hr
  simp only [Bool.and_eq_true] at hh
  have hc : compactRootLiveCheck r rev=true := by cases rev <;> simp_all
  simp only [compactRootLiveCheck,hs,Bool.and_eq_true] at hc
  exact ⟨rootLiveCheck_sound hc.1,rootLiveCheck_sound hc.2⟩
end HyperbolicBugma.ReadAudit
