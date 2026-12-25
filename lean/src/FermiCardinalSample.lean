import FermiDirectAttach
import AnnulusCanonicalStep
import FieldMetric

namespace HyperbolicBugma.FermiCardinalSample
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.FermiDirectAttach
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid
open HyperbolicBugma.AnnulusCanonicalStep HyperbolicBugma.AnnulusAngle
open HyperbolicBugma.FieldSampleApprox
open HyperbolicBugma.CoefficientBound HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.BoundedCenterSearch

theorem east_disk_h2 (p : DiskPoint) (hy : p.y=0) : h2 (cayley p)=0 := by
  unfold h2 cayley gap cayleyD
  dsimp only
  rw [hy]
  simp only [Int.sub_zero,Int.zero_mul,Int.sub_zero,Int.add_zero,
    Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,show (2:Int)*2=4 by decide]
  rw [show p.x*(p.x*(p.d*(p.d*4)))=4*(p.x*(p.x*(p.d*p.d))) by ac_rfl]
  omega

theorem east_disk_sample (p : DiskPoint) (hy : p.y=0) (hx : 0≤p.x)
    (n q : Int) (hq : 0≤q) :
    (fieldSample (cayley p) n q).y=Phi.zero ∧ NN (fieldSample (cayley p) n q).x := by
  constructor
  · unfold fieldSample
    rw [east_disk_h2 p hy,Int.mul_zero]
    rfl
  · change NN (FermiFieldOrder.Z (q*(2*(2*p.x*p.d)*cayleyD p)))
    exact FermiFieldOrder.integer_nn _ (Int.mul_nonneg hq
      (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.mul_nonneg (by decide) hx) (by have h:=p.dpos; omega)))
        (by have h:=cayleyD_pos p; omega)))

/-- Exact rational east-axis endpoint connects to an actual straight
    positive ray by a bounded lattice route. The chart endpoint itself
    need not be an actual cell. -/
theorem east_disk_route (p : DiskPoint) (hy : p.y=0) (hx : 0≤p.x)
    {n q : Int} (hn : 0<n) (hq : 0≤q) (hd : NN (defect n q)) :
    ∃ k xs,Route originalEdge (nearest (fieldSample (cayley p) n q)) (eastCenter k) xs ∧
      xs.length≤(2*bound 32+1)^6+1 ∧ ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
        closeSq 512 w (fieldSample (cayley p) n q) := by
  let u:=fieldSample (cayley p) n q
  obtain ⟨hp,hn'⟩:=FieldSampleApprox.sample_valid (cayley p) hn hd
  have hu : Future u:=sample_future hp hn'
  obtain ⟨hy',hx'⟩:=east_disk_sample p hy hx n q hq
  obtain ⟨k,hk⟩:=east_axis_nearest u hu hn' hy' hx'
  have hav:=valid_center_future (east_frame_valid k)
  have hk' := close_mono hu hav (by decide : (0:Int)≤2) (by decide : (2:Int)≤8) hk
  have hnear:=nearest_spec hp hn'
  have hnf:=center_future hnear.2.1 hnear.1
  obtain ⟨xs,hxs,hlen,hm⟩:=attach_axis_center u (nearest u) hu hnf hnear.2.1 hnear.2.2 k hk'
  exact ⟨k,xs,hxs,hlen,hm⟩

end HyperbolicBugma.FermiCardinalSample
