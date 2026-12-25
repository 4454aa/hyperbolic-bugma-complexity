import CutArmRay
namespace HyperbolicBugma.CutArmRayStrong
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

open HyperbolicBugma.CutArmRay
theorem actual_cut_to_ray_strong {W : Int} (hW : 0<W) (lock : Bool) (i : Fin 4)
    (hD : lowR stages≤annDen (scaleG W))
    {n q : Int} (hn : 1≤n) (hq : 0≤q)
    (hd : NN (defect n q)) (hs : Lt (defect n q) (Z (4*n+2)))
    (hOld : 6*((spatial (cayley (disk (cutPrefix lock i).getLast!))
      (cayley (disk (cutPrefix lock i).getLast!))).natAbs:Int)≤n)
    (hsize : ∀ s∈arm W hW lock i,∀ t∈arm W hW lock i,6*((spatial s t).natAbs:Int)≤n) :
    ∃ k xs,Route originalEdge (cutCell lock i) (shift (cardFrame (cutSector lock i)) (eastCenter k)) xs ∧
      xs.length≤(2*bound 32+1)^6+1+(arm W hW lock i).length*ActualSampleRoutes.localBudget+(2*bound 8+1)^6+1 ∧
      closeSq 32 (shift (cardFrame (cutSector lock i)) (eastCenter k)) (fieldSample (finalPoint W hW lock i) n q) ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
        ∃ s∈arm W hW lock i,closeSq 192 w (fieldSample s n q) := by
  obtain ⟨ys,hy,hylen,hym⟩:=actual_cut_arm hW lock i hD hn hq hd hs hOld hsize
  obtain ⟨k,zs,hz,hzlen,hzm⟩:=cardinal_route (cutSector lock i) (annDen (scaleG W))
    (lowR stages) (annDen_pos (scaleG_pos hW)) (low_ge stages) (by omega : 0<n) hq hd
  have he := final_cardinal W hW lock i
  rw [←he] at hz hzm
  have hfinal := endpoint_mem (arm_route W hW lock i hD)
  obtain ⟨hroute,hlen,hmem⟩:=splice_route hy hz
  refine ⟨k,splice ys zs,hroute,by omega,(hzm _ (endpoint_mem hz)).2.2,?_⟩
  intro w hw
  rcases hmem w hw with hy'|hz'
  · exact hym w hy'
  · obtain ⟨hwn,hwF,hclose⟩:=hzm w hz'
    obtain ⟨hp,hn'⟩:=sample_valid (finalPoint W hW lock i) (by omega : 0<n) hd
    refine ⟨hwn,hwF,finalPoint W hW lock i,hfinal,?_⟩
    exact HyperbolicBugma.FermiTemplateWindow.close_mono hwF
      (HyperbolicBugma.FermiNearestRoute.sample_future hp hn') (by decide) (by decide) hclose


end HyperbolicBugma.CutArmRayStrong
