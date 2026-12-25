import TimerGeometryContract
import CompactReadAudit
import DamageFrame
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.ReadAudit HyperbolicBugma.PushFrame HyperbolicBugma.GuardedScan
open HyperbolicBugma.LockCheck HyperbolicBugma.DamageFrame
set_option maxRecDepth 10000
attribute [local irreducible] compactGeometry compactIndex lockRows cuts

def compactTargetCutIndex (n l b : Nat) (s : State) : Option Nat :=
  (List.range cuts.size).find? (fun i=>compactIndex n l b cuts[i]!.p==s.player)
def compactTargetCut (n l b : Nat) (s : State) : Bool := (compactTargetCutIndex n l b s).isSome

theorem compact_target_cut_index {n l b : Nat} (hb : b<2) {s t : State}
    (hm : related (fun p=>compactR p=true) (compactIndex n l b) (compactOff n l b) s t) :
    compactTargetCutIndex n l b t=cutIndex s := by
  unfold compactTargetCutIndex cutIndex
  rw [hm.2.1]
  congr 1
  funext i
  by_cases he : cuts[i]!.p=s.player
  · simp [he]
  · have hh : compactIndex n l b cuts[i]!.p≠compactIndex n l b s.player :=
      fun he'=>he (compactIndex_inj hb _ _ he')
    exact (beq_false_of_ne hh).trans (beq_false_of_ne he).symm

theorem compact_target_cut_agree {n l b : Nat} (hb : b<2) {s t : State}
    (hm : related (fun p=>compactR p=true) (compactIndex n l b) (compactOff n l b) s t) :
    compactCut s=compactTargetCut n l b t := by
  unfold compactCut compactTargetCut
  rw [compact_target_cut_index hb hm]

theorem compact_source_rows (rev : Bool) : (normalizedCompactGeometry rev).rows.size=257 := by
  cases rev <;> simp [normalizedCompactGeometry,HyperbolicBugma.WallPortNorm.normGeometry,HyperbolicBugma.MirrorTemplate.mirrorGeometry,
    HyperbolicBugma.ReadAudit.compactGeometry,geometry,lockRows_size]

theorem timer_geometry_size {n b : Nat} (hn : 3≤n) :
    (normalizedCompactGeometry (b==1)).rows.size≤(timerInitialGeometry n).rows.size := by
  rw [compact_source_rows]
  change 257≤(periodicAtlas n).rows.size
  rw [periodic_rows_size]
  have h:=(actual_periodic_cell_count hn).2
  have hs : (pFrames n).size=(periodicMap n).length := by
    unfold pFrames
    rw [List.size_toArray,←periodic_centers n,List.length_map]
  rw [hs,h]
  omega
end HyperbolicBugma.GlobalTransport
