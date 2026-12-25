import TailPrefixSpec
import CutEndpointBridge
import AnnulusRescale
import MixedSamplePrecision

namespace HyperbolicBugma.TailOldCompatibility
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FieldSampleApprox HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins
open HyperbolicBugma.LorentzCone HyperbolicBugma.FieldMetric HyperbolicBugma.MixedSamplePrecision
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid HyperbolicBugma.AnnulusAngle
open HyperbolicBugma.AnnulusCanonicalStep HyperbolicBugma.AnnulusRescale HyperbolicBugma.CyclicChord
open HyperbolicBugma.TailPrefixData HyperbolicBugma.TailPrefixSpec HyperbolicBugma.CutSampleData
open HyperbolicBugma.CutEndpointBridge

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- All finite prefix approximants have valid canonical angles, the
    common fixed radius upper bound, and sufficient old precision for
    the later mixed-precision transfer. -/
def compatible (x : RadialAngle) : Bool :=
  decide (0≤x.quarter ∧ x.quarter<4 ∧ 0≤x.num ∧ x.num<angleDen ∧
    x.radius≤2^102 ∧ 6*((spatial (cayley (disk x)) (cayley (disk x))).natAbs:Int)≤precision*(weight (cayley (disk x))*weight (cayley (disk x))))

theorem lock_compatible : (List.finRange 4).all (fun i=>(lockPrefix i).all compatible)=true := by native_decide
theorem cross_compatible : (List.finRange 4).all (fun i=>(crossPrefix i).all compatible)=true := by native_decide

/-- Data tying the actual cut cells to their very last prefix samples. -/
def endMatches (lock : Bool) (i : Fin 4) : Bool :=
  let x:=if lock then (lockPrefix (portOrder true i)).getLast! else (crossPrefix (portOrder false i)).getLast!
  let a:=if lock then lockStart i else crossStart i
  let R:=if lock then lockRadii (portOrder true i) else crossRadii (portOrder false i)
  let c:=if lock then lockCut (portOrder true i) else crossCut (portOrder false i)
  let v:=if lock then
    lockPrefixCenter (portOrder true i) ((lockPrefix (portOrder true i)).length-1)
    else crossPrefixCenter (portOrder false i) ((crossPrefix (portOrder false i)).length-1)
  let t:=if lock then lockDisk (portOrder true i) else crossDisk (portOrder false i)
  decide (a%(4*angleDen)=angleNumerator x ∧ R=x.radius ∧ c=v ∧
    (disk x).x=t.x ∧ (disk x).y=t.y ∧ (disk x).d=t.d)

theorem end_matches_all : ∀ lock : Bool,∀ i : Fin 4,endMatches lock i=true := by native_decide

theorem lock_compatible_point (i : Fin 4) {j : Nat} (hj : j<(lockPrefix i).length) :
    compatible (lockPrefix i)[j]! =true := by
  have hm : ∀ i : Fin 4,i∈List.finRange 4 := by decide
  have h:=List.all_eq_true.mp lock_compatible i (hm i)
  rw [getElem!_pos (lockPrefix i) j hj]
  exact List.all_eq_true.mp h _ (List.getElem_mem hj)

theorem cross_compatible_point (i : Fin 4) {j : Nat} (hj : j<(crossPrefix i).length) :
    compatible (crossPrefix i)[j]! =true := by
  have hm : ∀ i : Fin 4,i∈List.finRange 4 := by decide
  have h:=List.all_eq_true.mp cross_compatible i (hm i)
  rw [getElem!_pos (crossPrefix i) j hj]
  exact List.all_eq_true.mp h _ (List.getElem_mem hj)

theorem compatible_spec {x : RadialAngle} (h : compatible x=true) :
    0≤x.quarter ∧ x.quarter<4 ∧ 0≤x.num ∧ x.num<angleDen ∧
    x.radius≤2^102 ∧ 6*((spatial (cayley (disk x)) (cayley (disk x))).natAbs:Int)≤precision*(weight (cayley (disk x))*weight (cayley (disk x))) := by
  unfold compatible at h
  exact of_decide_eq_true h

theorem rotateQ_eq_rotate (j : Nat) (p : CirclePoint) : rotateQ j p=rotate j p := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change rotQ (rotateQ j p)=HyperbolicBugma.QuarterChord.rot (rotate j p)
    rw [ih]
    rfl

theorem disk_is_canonical {x : RadialAngle} (h : compatible x=true) :
    disk x=diskAt (angleNumerator x) angleDen x.radius (by decide) x.rpos := by
  obtain ⟨hq,hq',ha,ha',_,_⟩:=compatible_spec h
  have hd : 0<angleDen := by decide
  have he:= (Int.ediv_emod_unique (a:=angleNumerator x) (b:=angleDen) (r:=x.num)
    (q:=x.quarter) hd).mpr ⟨by unfold angleNumerator; rw [Int.mul_comm]; omega,ha,ha'⟩
  unfold disk makeDisk diskAt angle qindex qrem
  rw [he.1,he.2,Int.emod_eq_of_lt hq hq',rotateQ_eq_rotate]
  have hnat : x.quarter.natAbs=x.quarter.toNat := by omega
  rw [hnat]

/-- Fixed verified prefix samples remain close to the same actual lattice
    cell under any larger precision meeting the exact O(n) bracket and
    coordinate envelope requirements. -/
theorem prefix_at_fresh_precision {x : RadialAngle} {v : Vec}
    (hNear : checkNear v x=true) (hComp : compatible x=true)
    {n q : Int} (hn : 1≤n) (hq : 0≤q)
    (hd : NN (defect n q)) (hs : Lt (defect n q) (Z (4*n+2)))
    (hLarge : 6*((spatial (cayley (disk x)) (cayley (disk x))).natAbs:Int)≤n*(weight (cayley (disk x))*weight (cayley (disk x)))) :
    Future v ∧ closeSq 8 (fieldSample (cayley (disk x)) n q) v := by
  let p:=cayley (disk x)
  obtain ⟨hv,hOld⟩:=checkNear_spec hNear
  obtain ⟨_,_,_,_,_,hSizeOld⟩:=compatible_spec hComp
  have hMix := same_chart_mixed_close p (n:=n) (q:=q) (m:=precision) (r:=bracketQ)
    hn (by native_decide) hq (by native_decide) hd hs bracket_valid bracket_small hLarge hSizeOld
  obtain ⟨hnp,hnn⟩:=sample_valid p (by omega : 0<n) hd
  obtain ⟨hop,hon⟩:=sample_valid p (by native_decide : 0<precision) bracket_valid
  exact ⟨hv, close_triangle (sample_future hnp hnn) (sample_future hop hon) hv hMix hOld⟩

end HyperbolicBugma.TailOldCompatibility
