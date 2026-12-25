import FermiShoulderProjection
import FermiDirectAttach
import AnnulusListPrimitives
import FermiPositiveScaling

namespace HyperbolicBugma.FermiShoulderAttach
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiScaleMetric
open HyperbolicBugma.FermiShoulder HyperbolicBugma.FermiShoulderMesh HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiPositiveScaling HyperbolicBugma.FermiShoulderProjection HyperbolicBugma.FermiDirectAttach
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.RoomTransport HyperbolicBugma.AllCenters HyperbolicBugma.BoundedCenterSearch HyperbolicBugma.ActualRoomSeparation

theorem endpoint_mem {A : Type} (f : Nat→A) (m i : Nat) : f (i+m)∈steps f m i := by
  induction m generalizing i with
  | zero=>simp [steps]
  | succ m ih=>
    rw [steps,show i+(m+1)=i+1+m by omega]
    exact List.mem_cons_of_mem _ (ih (i+1))

/-- For an off-axis point below the east axis, a single exact shoulder
    followed by a constant-size terminal correction produces an actual
    path to the straight east lattice ray. All its centers stay within a
    uniform neighborhood of an explicitly described finite sample set. -/
theorem shoulder_to_east (p : Vec) (hp : Future p)
    (hn : NN ((dot p p).sub Phi.one))
    (hx : p.x.positive=true) (hy : (pneg p.y).positive=true) :
    ∃ b : Int,0<b ∧ Le ((Z 2).mul (phi.mul ((sq p.x).add (sq p.y)))) ((Z (b*b)).mul (dot p p)) ∧ ∃ m n : Nat,0<m ∧ m≤b.toNat ∧
      (∀ k,k<m→NN (pneg (spin p k b).y)) ∧
      ∃ xs,Route originalEdge (nearest p) (eastCenter n) xs ∧
        xs.length≤(m+2)*localBudget+(2*bound 32+1)^6+1 ∧
        ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
          ∃ u∈shoulderSamples p b m,closeSq 512 w u := by
  obtain ⟨b,hb,hB⟩:=shoulder_mesh_exists p hp
  obtain ⟨m,_,hm,hyend,hbefore⟩:=crossing_exists p hx hb
  have hm0 : 0<m := by
    by_cases hz : m=0
    · subst m
      change NN (spin p 0 b).y at hyend
      rw [spin_start] at hyend
      have hp' := positive_mul (integer_pos (b*b) (Int.mul_pos hb hb)) hy
      have he : pneg ((Vec.scale (Z (b*b)) p).y)=(Z (b*b)).mul (pneg p.y) := by
        unfold Vec.scale pneg
        rw [pmul_sub,FermiStrip.pmul_zero]
      rw [←he] at hp'
      rw [nn_not_negative hyend] at hp'
      contradiction
    · omega
  have hroute:=shoulderSamples_route p hp hb hB m
  obtain ⟨xs,hxs,hxslen,hxm⟩:=lift_fermi_route hroute (shoulderSamples_valid p hp hn hb m)
  rw [shoulderSamples_length] at hxslen
  have he : m-1+1=m := by omega
  obtain ⟨n,hn'⟩:=shoulder_projection_attach p hp hn hb hB (m-1)
    (by omega) (Or.inr hx) (Or.inr hy) (hbefore (m-1) (by omega))
    (by rw [he]; exact hyend)
  rw [he] at hn'
  let u:=spin p m b
  have hu : Future u:=spin_future p hp m b hb
  have hnu : NN ((dot u u).sub Phi.one) := (spin_sample_valid p hp hn m b hb).2
  have hnear:=nearest_spec hu.1 hnu
  have hnf:=center_future hnear.2.1 hnear.1
  obtain ⟨ys,hys,hyslen,hym⟩:=attach_axis_center u (nearest u) hu hnf
    hnear.2.1 hnear.2.2 n hn'
  obtain ⟨hxy,hlen,hmem⟩:=HyperbolicBugma.AnnulusStageList.splice_route hxs hys
  refine ⟨b,hb,hB,m,n,hm0,hm,hbefore,HyperbolicBugma.AnnulusStageList.splice xs ys,hxy,by omega,?_⟩
  intro w hw
  rcases hmem w hw with hwx|hwy
  · obtain ⟨hwn,hwF,v,hv,hclose⟩:=hxm w hwx
    exact ⟨hwn,hwF,v,hv,close_mono hwF (sample_future (shoulderSamples_valid p hp hn hb m v hv).1
      (shoulderSamples_valid p hp hn hb m v hv).2) (by decide) (by decide) hclose⟩
  · obtain ⟨hwn,hwF,hclose⟩:=hym w hwy
    refine ⟨hwn,hwF,u,?_,hclose⟩
    unfold shoulderSamples
    apply List.mem_cons_of_mem
    simpa [u] using endpoint_mem (fun k : Nat=>spin p k b) m 0

/-- A substantial transverse margin at the shoulder start protects the
    full rotated route, including the final overshooting sample and
    terminal correction, from the entire perpendicular geodesic.
    This is uniform in row height and its integer mesh. -/
theorem shoulder_clear {p : Vec} (hp : Future p)
    (hx : p.x.positive=true) (hy : NN (pneg p.y))
    {b : Int} (hb : 0<b)
    (hB : Le ((Z 2).mul (phi.mul ((sq p.x).add (sq p.y)))) ((Z (b*b)).mul (dot p p)))
    {m : Nat} (hm : 0<m) (hmB : m≤b.toNat)
    (hbefore : ∀ k,k<m→NN (pneg (spin p k b).y))
    {L B : Int} (hL : 0≤L) (hmargin : 4096*L≤B)
    (htrans : Lt ((Z (B*B)).mul (dot p p)) (phi.mul (sq p.x)))
    {w v u : Vec} (hw : Future w) (hv : Future v) (hvert : v.x=Phi.zero)
    (hu : u∈shoulderSamples p b m) (hwu : closeSq 512 w u) :
    ¬closeSq L w v := by
  intro hwv
  have huF : Future u := by
    unfold shoulderSamples at hu
    rcases List.mem_cons.mp hu with rfl|hu'
    · exact hp
    · obtain ⟨k,_,_,rfl⟩:=steps_member _ _ _ hu'
      exact spin_future p hp k b hb
  have huv : closeSq (1024*L) u v := by
    have h:=close_triangle (K:=512) (L:=L) huF hw hv (close_symm hwu) hwv
    simpa using h
  unfold shoulderSamples at hu
  rcases List.mem_cons.mp hu with rfl|hu'
  · exact not_close_far (HyperbolicBugma.FermiIncident.transverse_far hp hv hvert htrans)
      (close_mono hp hv (by omega) (by omega) huv)
  · obtain ⟨k,_,hk,rfl⟩:=steps_member _ _ _ hu'
    have hkm : k≤m := by omega
    by_cases hlt : k<m
    · have hfar:=shoulder_vertical_far p v hp hv k b (by omega)
        (by have hh:=Int.toNat_of_nonneg (by omega : 0≤b); omega) hb hx hy (hbefore k hlt) hvert htrans
      exact not_close_far hfar (close_mono huF hv (by omega) (by omega) huv)
    · have hk' : k=m := by omega
      subst k
      have h0 : m-1<m := by omega
      have hprevF:=spin_future p hp (m-1:Nat) b hb
      have hFar:=shoulder_vertical_far p v hp hv (m-1:Nat) b (by omega)
        (by have hh:=Int.toNat_of_nonneg (by omega : 0≤b); omega) hb hx hy (hbefore (m-1) h0) hvert htrans
      have hstep := spin_consecutive_close p hp (m-1:Nat) b hb hB
      have hstep' : closeSq 2 (spin p (m-1:Nat) b) (spin p m b) := by
        rwa [show ((m-1:Nat):Int)+1=(m:Int) by omega] at hstep
      have hprev := close_triangle (K:=2) (L:=1024*L) hprevF huF hv hstep' huv
      have hprev' : closeSq (4096*L) (spin p (m-1:Nat) b) v := by rw [←Int.mul_assoc] at hprev; exact hprev
      exact not_close_far hFar (close_mono hprevF hv (by omega) hmargin hprev')


end HyperbolicBugma.FermiShoulderAttach
