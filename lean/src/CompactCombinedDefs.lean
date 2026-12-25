import CompactCachedMask
import CompactNoEnemyAudit
import AxialAudit
import WallNormRun
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.FirstReturn
open HyperbolicBugma.FastAudit HyperbolicBugma.TransitionFrame
open HyperbolicBugma.MirrorTemplate HyperbolicBugma.WallPortNorm
open HyperbolicBugma.CrossingTheorems

def combinedVertex (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) (v : Vertex) : Bool :=
  vertexReadsD D Q R g root rev cut v && axialVertexCheck g root rev cut v &&
    noEnemyVertex R g root rev cut v

def combinedAudit (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) : Bool :=
  auditFast (CrossingTheorems.next g root rev cut) (combinedVertex D Q R g root rev cut)

theorem combined_action {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {v : Vertex} {n d : Nat}
    (ha : combinedAudit D Q R g root rev cut=true)
    (hr : Run g root rev cut v n) (hc : v.any cut=false) (hd : d<4)
    (hskip : (v.isNone && d==(if rev then 0 else 2))=false) :
    actionReadsD D Q R g (v.getD root) d=true ∧
    axialActionCheck g (v.getD root) d=true ∧
    actionNoEnemyB R g (v.getD root) d=true := by
  have h:=auditedFast_run ha hr
  simp only [combinedVertex,Bool.and_eq_true] at h
  have h1:=h.1.1
  have h2:=h.1.2
  have h3:=h.2
  simp only [vertexReadsD,axialVertexCheck,noEnemyVertex,hc,Bool.false_eq_true,if_false] at h1 h2 h3
  exact ⟨by simpa [hskip] using List.all_eq_true.mp h1 d (List.mem_range.mpr hd),
    by simpa [hskip] using List.all_eq_true.mp h2 d (List.mem_range.mpr hd),
    by simpa [hskip] using List.all_eq_true.mp h3 d (List.mem_range.mpr hd)⟩

/-- The stronger closed-wall guard includes all 641 globally proved
additional absent contacts, and uses an exact cached Q table. -/
def compactCombined (r : Seed) (rev mirror : Bool) : Bool :=
  match compactTwinRoot r rev with
  | none=>false
  | some root=>
    if mirror then combinedAudit (mirroredD compactDExtra) (mirroredSweepQ compactQExtraCached) compactR
      (normGeometry mirroredCompactGeometry) (mirrorState root) rev compactCut
    else combinedAudit compactDExtra compactQExtraCached compactR (normGeometry compactGeometry) root rev compactCut

theorem compactCombined_unmirror {r : Seed} {rev : Bool} {root : State}
    (hr : compactTwinRoot r rev=some root)
    (h : compactCombined r rev false=true) :
    combinedAudit compactDExtra compactSweepQExtra compactR (normGeometry compactGeometry) root rev compactCut=true := by
  simpa [compactCombined,hr,compactQExtraCached_eq] using h

theorem compactCombined_mirror {r : Seed} {rev : Bool} {root : State}
    (hr : compactTwinRoot r rev=some root)
    (h : compactCombined r rev true=true) :
    combinedAudit (mirroredD compactDExtra) (mirroredSweepQ compactSweepQExtra) compactR
      (normGeometry mirroredCompactGeometry) (mirrorState root) rev compactCut=true := by
  simpa [compactCombined,hr,compactQExtraCached_eq] using h
end HyperbolicBugma.ReadAudit
