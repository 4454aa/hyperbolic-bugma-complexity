import SharedMirrorAudit
import CompactCachedMask
import CompactRootLive
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.FirstReturn
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.MirrorTemplate HyperbolicBugma.WallPortNorm
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def compactBatch (i : Nat) : List Seed := (seeds.drop (i*16)).take 16
def compactRootCases (rs : List Seed) : List RootCase :=
  rs.flatMap (fun r=>[false,true].filterMap (fun rev=>(compactTwinRoot r rev).map (fun s=>(s,rev))))

theorem compactRootCases_mem {r : Seed} {rs : List Seed} {s : State} {rev : Bool}
    (hr : r∈rs) (hs : compactTwinRoot r rev=some s) : (s,rev)∈compactRootCases rs := by
  apply List.mem_flatMap.mpr
  refine ⟨r,hr,?_⟩
  cases rev <;> simp [hs]

/-- Batch boundaries only affect search performance. Every root is
covered by at least one independently certified finite shared closure. -/
theorem compactBatch_cover_checked : seeds.all (fun r=>(List.range 4).any (fun i=>(compactBatch i).contains r))=true := by native_decide
theorem compactBatch_cover {r : Seed} (hr : r∈seeds) : ∃ i,i<4 ∧ r∈compactBatch i := by
  obtain ⟨i,hi,h⟩:=List.any_eq_true.mp (List.all_eq_true.mp compactBatch_cover_checked r hr)
  exact ⟨i,List.mem_range.mp hi,List.contains_iff_mem.mp h⟩

def compactPairBatchAudit (i : Nat) : Bool :=
  pairSharedAudit compactD (mirroredD compactD) compactQCached (mirroredSweepQ compactQCached) compactR
    (normGeometry compactGeometry) (normGeometry mirroredCompactGeometry) compactCut
    (compactRootCases (compactBatch i))

theorem compactPairBatch_normal {i : Nat} {r : Seed} {s : State} {rev : Bool}
    (ha : compactPairBatchAudit i=true) (hr : r∈compactBatch i) (hs : compactTwinRoot r rev=some s) :
    CertifiedActions compactD compactSweepQ compactR (normGeometry compactGeometry) s rev compactCut := by
  intro v n d run hcut hd hskip
  have hc:=shared_certified (pairShared_normal ha) (compactRootCases_mem hr hs) run hcut hd hskip
  simpa only [compactQCached_eq] using hc

theorem compactPairBatch_mirror {i : Nat} {r : Seed} {s : State} {rev : Bool}
    (ha : compactPairBatchAudit i=true) (hr : r∈compactBatch i) (hs : compactTwinRoot r rev=some s) :
    CertifiedActions (mirroredD compactD) (mirroredSweepQ compactSweepQ) compactR
      (normGeometry mirroredCompactGeometry) (mirrorState s) rev compactCut := by
  intro v n d run hcut hd hskip
  have hc:=pairShared_mirror_certified ha (compactRootCases_mem hr hs) compactCut_mirror run hcut hd hskip
  simpa only [compactQCached_eq] using hc

theorem compactPairBatch_run_iff {i : Nat} {r : Seed} {s : State} {rev : Bool}
    (ha : compactPairBatchAudit i=true) (hr : r∈compactBatch i) (hs : compactTwinRoot r rev=some s)
    {v : Vertex} {n : Nat} :
    Run (normGeometry compactGeometry) s rev compactCut v n ↔
    Run (normGeometry mirroredCompactGeometry) (mirrorState s) rev compactCut (mirrorVertex v) n := by
  have hm:=compactRootCases_mem hr hs
  constructor
  · exact pairShared_lift ha hm compactCut_mirror
  · intro h
    obtain ⟨w,hw,hrun⟩:=pairShared_reflect ha hm compactCut_mirror h
    rw [mirrorVertex_inj hw] at hrun
    exact hrun
end HyperbolicBugma.ReadAudit
