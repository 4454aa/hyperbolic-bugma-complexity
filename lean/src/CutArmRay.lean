import CutRouteBridge
import FermiAllCardinals
import ActualArmTransport
namespace HyperbolicBugma.CutArmRay
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid
open HyperbolicBugma.AnnulusAngle HyperbolicBugma.AnnulusArithmetic HyperbolicBugma.DyadicAnnulus
open HyperbolicBugma.AnnulusStageList HyperbolicBugma.AnnulusCanonicalStep HyperbolicBugma.AnnulusRescale
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.CutSampleData HyperbolicBugma.TailPrefixData
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.FieldSampleApprox HyperbolicBugma.SampleMargins
open HyperbolicBugma.LorentzCone HyperbolicBugma.ActualChartRoutes HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.MetricDiscretization HyperbolicBugma.BoundedCenterSearch HyperbolicBugma.CutRouteBridge
open HyperbolicBugma.FermiAllCardinals HyperbolicBugma.FermiAxisNearest HyperbolicBugma.RoomTransport

def cutSector (lock : Bool) (i : Fin 4) : Fin 4 :=
  if lock then ([1,0,3,2]:List (Fin 4))[i.val]! else ([3,2,1,0]:List (Fin 4))[i.val]!

def cutPeriod (lock : Bool) (i : Fin 4) : Int := if lock && 2≤i.val then -1 else 0

theorem cutEnd_cardinal : ∀ lock : Bool,∀ i : Fin 4,
    cutEnd lock i=((cutSector lock i).val+4*cutPeriod lock i)*angleDen := by native_decide

theorem final_cardinal (W : Int) (hW : 0<W) (lock : Bool) (i : Fin 4) :
    finalPoint W hW lock i=
      pointAt ((cutSector lock i).val*annDen (scaleG W)) (annDen (scaleG W)) (lowR stages)
        (annDen_pos (scaleG_pos hW)) (low_ge stages) := by
  unfold finalPoint angleAt
  rw [annAngle_last]
  have he : (stages:Int)*(W*cutEnd lock i)=
      (cutSector lock i).val*annDen (scaleG W)+4*annDen (scaleG W)*cutPeriod lock i := by
    rw [cutEnd_cardinal lock i,annDen_scaled]
    simp only [Int.mul_add,Int.add_mul]
    congr 1 <;> ac_rfl
  rw [he,pointAt_period]

theorem endpoint_mem {A : Type} {E : A→A→Prop} {a b : A} {xs : List A}
    (r : Route E a b xs) : b∈xs := by
  induction r with
  | single a=>simp
  | @cons a b c xs he hr ih=>exact List.mem_cons_of_mem _ ih

/-- An actual old port attaches to its corresponding exact cardinal
    lattice ray, using the original finite cut cell, an actual annulus
    route, then a constant-size correction. No abstraction of the
    original lattice is involved. -/
theorem actual_cut_to_ray {W : Int} (hW : 0<W) (lock : Bool) (i : Fin 4)
    (hD : lowR stages≤annDen (scaleG W))
    {n q : Int} (hn : 1≤n) (hq : 0≤q)
    (hd : NN (defect n q)) (hs : Lt (defect n q) (Z (4*n+2)))
    (hOld : 6*((spatial (cayley (disk (cutPrefix lock i).getLast!))
      (cayley (disk (cutPrefix lock i).getLast!))).natAbs:Int)≤n)
    (hsize : ∀ s∈arm W hW lock i,∀ t∈arm W hW lock i,6*((spatial s t).natAbs:Int)≤n) :
    ∃ k xs,Route originalEdge (cutCell lock i) (shift (cardFrame (cutSector lock i)) (eastCenter k)) xs ∧
      xs.length≤(2*bound 32+1)^6+1+(arm W hW lock i).length*ActualSampleRoutes.localBudget+(2*bound 8+1)^6+1 ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
        ∃ s∈arm W hW lock i,closeSq 192 w (fieldSample s n q) := by
  obtain ⟨ys,hy,hylen,hym⟩:=actual_cut_arm hW lock i hD hn hq hd hs hOld hsize
  obtain ⟨k,zs,hz,hzlen,hzm⟩:=cardinal_route (cutSector lock i) (annDen (scaleG W))
    (lowR stages) (annDen_pos (scaleG_pos hW)) (low_ge stages) (by omega : 0<n) hq hd
  have he := final_cardinal W hW lock i
  rw [←he] at hz hzm
  have hfinal := endpoint_mem (arm_route W hW lock i hD)
  obtain ⟨hroute,hlen,hmem⟩:=splice_route hy hz
  refine ⟨k,splice ys zs,hroute,by omega,?_⟩
  intro w hw
  rcases hmem w hw with hy'|hz'
  · exact hym w hy'
  · obtain ⟨hwn,hwF,hclose⟩:=hzm w hz'
    obtain ⟨hp,hn'⟩:=sample_valid (finalPoint W hW lock i) (by omega : 0<n) hd
    refine ⟨hwn,hwF,finalPoint W hW lock i,hfinal,?_⟩
    exact HyperbolicBugma.FermiTemplateWindow.close_mono hwF
      (HyperbolicBugma.FermiNearestRoute.sample_future hp hn') (by decide) (by decide) hclose

end HyperbolicBugma.CutArmRay
