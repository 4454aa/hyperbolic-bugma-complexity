import ProtectedLookup
import GuardedScan
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GlobalTransport HyperbolicBugma.LockCheck HyperbolicBugma.GuardedScan

def compactFrames : Array Frame := lockRows.map frameOf

set_option maxHeartbeats 0
set_option maxRecDepth 10000

def compactAtlasGeometry : Geometry := ⟨(fromFrames compactFrames).rows,fun _ _ _ _=>none⟩
def compactOriginalGeometry : Geometry := ⟨lockRows,fun _ _ _ _=>none⟩

def compactStepCheck : Bool :=
  (List.range lockRows.size).all (fun p=>(List.range 4).all (fun d=>
    step compactOriginalGeometry p d==step compactAtlasGeometry p d))

theorem compact_steps_verified : compactStepCheck=true := by native_decide

theorem compact_step_eq {g : Geometry} (hg : g.rows=lockRows)
    {p d : Nat} (hp : p<compactFrames.size) (hd : d<4) :
    step g p d=step compactAtlasGeometry p d := by
  have hp' : p<lockRows.size := by simpa [compactFrames] using hp
  have hh:=List.all_eq_true.mp compact_steps_verified p (List.mem_range.mpr hp')
  have he:=beq_iff_eq.mp (List.all_eq_true.mp hh d (List.mem_range.mpr hd))
  unfold step compactOriginalGeometry at he
  unfold step
  rw [hg]
  exact he

def compactCoordinatesCheck : Bool :=
  (List.range lockRows.size).all (fun p=>
    lockRows[p]!.center==(fromFrames compactFrames).rows[p]!.center &&
    lockRows[p]!.adjacent==(fromFrames compactFrames).rows[p]!.adjacent &&
    lockRows[p]!.links==(fromFrames compactFrames).rows[p]!.links)

theorem compact_coords_verified : compactCoordinatesCheck=true := by native_decide

theorem compact_coords_eq {p : Nat} (hp : p<compactFrames.size) :
    lockRows[p]!.center=(fromFrames compactFrames).rows[p]!.center ∧
    lockRows[p]!.adjacent=(fromFrames compactFrames).rows[p]!.adjacent ∧
    lockRows[p]!.links=(fromFrames compactFrames).rows[p]!.links := by
  have hp' : p<lockRows.size := by simpa [compactFrames] using hp
  have hh:=List.all_eq_true.mp compact_coords_verified p (List.mem_range.mpr hp')
  simp only [Bool.and_eq_true,beq_iff_eq] at hh
  exact ⟨hh.1.1,hh.1.2,hh.2⟩
theorem compact_nodup : (compactFrames.toList.map Frame.c0).Nodup := by native_decide

/-- Apply the same guard interface to the original short-cut lock.
Unlike the extended PSPACE gadget, one must establish which of the
compact boundary rows can be queried after the outer corridors are opened. -/
theorem compact_step_match {A : ChartMove} {ts : Array Frame} {Q : Vec→Prop} {R : Nat→Prop}
    (hm : ProtectedEmbed A compactFrames ts Q) {g g' : Geometry}
    (hg : g.rows=lockRows) (hg' : g'.rows=(fromFrames ts).rows)
    (hR : ∀ p,R p→p<compactFrames.size ∧ Q compactFrames[p]!.c0 ∧
      ∀ x∈neighborsOf compactFrames[p]!,Q x) :
    StepMatch R (ProtectedEmbed.slot A compactFrames ts) g g' := by
  intro p d hp hd
  obtain ⟨hi,hc,hn⟩:=hR p hp
  rw [compact_step_eq hg hi hd]
  exact hm.actual_step rfl hg' hi hd hc hn

end HyperbolicBugma.ReadAudit
