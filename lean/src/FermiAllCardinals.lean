import FermiCardinalSample
import FermiAnyChartAttach
import AnnulusRescale
import SweepBound

namespace HyperbolicBugma.FermiAllCardinals
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.FermiDirectAttach HyperbolicBugma.FermiAnyChartAttach HyperbolicBugma.FermiCardinalSample
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid
open HyperbolicBugma.AnnulusCanonicalStep HyperbolicBugma.AnnulusAngle HyperbolicBugma.AnnulusRescale
open HyperbolicBugma.FieldSampleApprox HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.ActualRouteFrames HyperbolicBugma.SweepBound HyperbolicBugma.GramInverse

/-- Exact sign of a chart's vertical coordinate in the two cardinal
    vertical directions. -/
theorem vertical_disk_h2 (p : DiskPoint) (hx : p.x=0) :
    h2 (cayley p)=4*p.d*p.y*((p.d-p.y)*(p.d-p.y)) := by
  unfold h2 cayley gap cayleyD
  dsimp only
  rw [hx]
  simp only [Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.zero_add,
    Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [show p.y*(p.d*(p.d*(p.d*4)))=4*(p.y*(p.d*(p.d*p.d))) by ac_rfl,
    show p.y*(p.y*(p.d*(p.d*4)))=4*(p.y*(p.y*(p.d*p.d))) by ac_rfl,
    show p.y*(p.y*(p.y*(p.d*4)))=4*(p.y*(p.y*(p.y*p.d))) by ac_rfl]
  omega

def cardinalSign (j : Fin 4) (p : DiskPoint) : Prop :=
  if j.val=0 then p.y=0 ∧ 0≤p.x else if j.val=1 then p.x=0 ∧ 0≤p.y
  else if j.val=2 then p.y=0 ∧ p.x≤0 else p.x=0 ∧ p.y≤0

theorem cardinal_cases (j : Fin 4) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by
  have h : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases h with h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

theorem cardinal_angle (j : Fin 4) (b : Int) (hb : 0<b) :
    angle ((j.val:Int)*b) b hb =
      HyperbolicBugma.CyclicChord.rotate j.val (firstQuadrant 0 b hb) := by
  have h := (Int.ediv_emod_unique (a:=(j.val:Int)*b) (b:=b) (q:=(j.val:Int)) (r:=0) hb).mpr
    ⟨by simp [Int.mul_comm],by omega, hb⟩
  unfold angle qindex qrem
  rw [h.1,h.2,Int.emod_eq_of_lt (by omega : 0≤(j.val:Int)) (by omega : (j.val:Int)<4)]
  simp

theorem card_disk_sign (j : Fin 4) (b R : Int) (hb : 0<b) (hR : 1≤R) :
    cardinalSign j (diskAt ((j.val:Int)*b) b R hb hR) := by
  unfold diskAt
  rw [cardinal_angle]
  have hb2 : 0≤b*b := by exact Int.mul_nonneg (by omega) (by omega)
  have hpos : 0≤(R-1)*(b*b) := Int.mul_nonneg (by omega) hb2
  rcases cardinal_cases j with rfl|rfl|rfl|rfl <;>
    simp [cardinalSign,firstQuadrant,HyperbolicBugma.CyclicChord.rotate,HyperbolicBugma.QuarterChord.rot,radial,
      Int.mul_neg,Int.neg_mul,Int.neg_neg,show (3:Fin 4).val=3 by rfl] <;> omega

def cardFrame (j : Fin 4) : Frame := rotationFrame j

theorem card_frame_valid (j : Fin 4) : frameValid (cardFrame j) := by
  have h1 : ∀ j : Fin 4,gramValid (cardFrame j)=true := by decide
  have h2 : ∀ j : Fin 4,det (cardFrame j)=Phi.one := by decide
  have h3 : ∀ j : Fin 4,(cardFrame j).c0.k.positive=true := by decide
  exact ⟨h1 j,h2 j,h3 j⟩

theorem inverse_card_x_y (j : Fin 4) (u : Vec) :
    ((RoomSweep.inverseShift (cardFrame j) u).x,(RoomSweep.inverseShift (cardFrame j) u).y)=
    (if j.val=0 then (u.x,u.y) else if j.val=1 then (u.y,pneg u.x)
     else if j.val=2 then (pneg u.x,pneg u.y) else (pneg u.y,u.x)) := by
  rcases cardinal_cases j with rfl|rfl|rfl|rfl <;>
    simp only [show (0:Fin 4).val=0 by rfl,show (1:Fin 4).val=1 by rfl,show (2:Fin 4).val=2 by rfl,
      show (3:Fin 4).val=3 by rfl,if_true,if_false] <;>
    apply Prod.ext <;> apply phi_ext <;>
    simp [cardFrame,rotationFrame,RoomSweep.inverseShift,RoomSweep.rotate,RoomSweep.rotateOnce,
      RoomSweep.neg,pneg,dot,phi,Phi.zero,Phi.one,Phi.mul,Phi.add,Phi.sub,unitK,unitX,unitY] <;> omega

theorem chart_cardinal (j : Fin 4) (p : DiskPoint) (hs : cardinalSign j p)
    (n q : Int) (hq : 0≤q) :
    (RoomSweep.inverseShift (cardFrame j) (fieldSample (cayley p) n q)).y=Phi.zero ∧
      NN (RoomSweep.inverseShift (cardFrame j) (fieldSample (cayley p) n q)).x := by
  let u:=fieldSample (cayley p) n q
  have h1:=inverse_card_x_y j u
  have hden := cayleyD_pos p
  have hd := p.dpos
  have hsq : 0≤(p.d-p.y)*(p.d-p.y) := by exact intSq_nonneg _
  have h1shape : u.x=FermiFieldOrder.Z (q*(2*(2*p.x*p.d)*cayleyD p)) := rfl
  rcases cardinal_cases j with rfl|rfl|rfl|rfl
  · exact east_disk_sample p hs.1 hs.2 n q hq |> (fun he => by
      have hx:=congrArg Prod.fst h1
      have hy:=congrArg Prod.snd h1
      change (RoomSweep.inverseShift (cardFrame 0) u).x=u.x at hx
      change (RoomSweep.inverseShift (cardFrame 0) u).y=u.y at hy
      rw [hx,hy]
      exact he)
  · have hc : p.x=0 ∧ 0≤p.y := hs
    have hx := congrArg Prod.fst h1
    have hy := congrArg Prod.snd h1
    change (RoomSweep.inverseShift (cardFrame 1) u).x=u.y at hx
    change (RoomSweep.inverseShift (cardFrame 1) u).y=pneg u.x at hy
    rw [hx,hy,h1shape,hc.1]
    constructor
    · simp [FermiFieldOrder.Z,pneg,Phi.zero,Phi.sub]
    · change NN (FermiFieldOrder.Z (q*h2 (cayley p)))
      rw [vertical_disk_h2 p hc.1]
      exact FermiFieldOrder.integer_nn _ (Int.mul_nonneg hq (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) hc.2) hsq))
  · have hc : p.y=0 ∧ p.x≤0 := hs
    have hx := congrArg Prod.fst h1
    have hy := congrArg Prod.snd h1
    change (RoomSweep.inverseShift (cardFrame 2) u).x=pneg u.x at hx
    change (RoomSweep.inverseShift (cardFrame 2) u).y=pneg u.y at hy
    rw [hx,hy,h1shape]
    constructor
    · have hz : u.y=Phi.zero := by unfold u fieldSample; rw [east_disk_h2 p hc.1,Int.mul_zero]; rfl
      rw [hz]
      rfl
    · rw [z_neg]
      apply FermiFieldOrder.integer_nn
      have hneg : q*(2*(2*p.x*p.d)*cayleyD p)≤0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hq
          (Int.mul_nonpos_of_nonpos_of_nonneg (Int.mul_nonpos_of_nonneg_of_nonpos (by decide)
            (Int.mul_nonpos_of_nonpos_of_nonneg (Int.mul_nonpos_of_nonneg_of_nonpos (by decide) hc.2) (by omega))) (by omega))
      omega
  · have hc : p.x=0 ∧ p.y≤0 := hs
    have hx := congrArg Prod.fst h1
    have hy := congrArg Prod.snd h1
    change (RoomSweep.inverseShift (cardFrame 3) u).x=pneg u.y at hx
    change (RoomSweep.inverseShift (cardFrame 3) u).y=u.x at hy
    rw [hx,hy,h1shape,hc.1]
    constructor
    · simp [FermiFieldOrder.Z,Phi.zero]
    · change NN (pneg (FermiFieldOrder.Z (q*h2 (cayley p))))
      rw [vertical_disk_h2 p hc.1,z_neg]
      apply FermiFieldOrder.integer_nn
      have hneg : q*(4*p.d*p.y*((p.d-p.y)*(p.d-p.y)))≤0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hq
          (Int.mul_nonpos_of_nonpos_of_nonneg (Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg (by decide) (by omega)) hc.2) hsq)
      omega

/-- Each of the four cardinal chart rays connects to its exact lattice
    ray, with no port reassignment or nearest-selector equivariance. -/
theorem cardinal_route (j : Fin 4) (b R : Int) (hb : 0<b) (hR : 1≤R)
    {n q : Int} (hn : 0<n) (hq : 0≤q) (hd : NN (defect n q)) :
    ∃ k xs,Route originalEdge
      (nearest (fieldSample (pointAt ((j.val:Int)*b) b R hb hR) n q))
      (shift (cardFrame j) (eastCenter k)) xs ∧
      xs.length≤(2*bound 8+1)^6+1 ∧ ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
        closeSq 32 w (fieldSample (pointAt ((j.val:Int)*b) b R hb hR) n q) := by
  let p:=pointAt ((j.val:Int)*b) b R hb hR
  have hs:=card_disk_sign j b R hb hR
  obtain ⟨hx,hy⟩:=chart_cardinal j _ hs n q hq
  obtain ⟨hp,hn'⟩:=FieldSampleApprox.sample_valid p hn hd
  exact attach_remote_axis (cardFrame j) (card_frame_valid j) _ (sample_future hp hn') hn' hx hy

end HyperbolicBugma.FermiAllCardinals
