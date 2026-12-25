import FermiMirroredShoulder

namespace HyperbolicBugma.FermiShoulderRadius
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiShoulder HyperbolicBugma.FermiShoulderMesh HyperbolicBugma.FermiShoulderAttach
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiNearestRelocation
open HyperbolicBugma.FiniteRouteList HyperbolicBugma.FrameUniqueness HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.ActualRouteFrames HyperbolicBugma.FermiAnyChartAttach

theorem spin_origin_product (p : Vec) (a b : Int) :
    dot unitK (spin p a b)=(Z (d a b)).mul (dot unitK p) := by
  rw [TailSeparation.dot_swap unitK _,TailSeparation.dot_swap unitK p,ActualNearest.dot_unit_right,ActualNearest.dot_unit_right]
  rfl

theorem spin_radial_close (p : Vec) (a b K : Int) (hb : 0<b) :
    closeSq K unitK (spin p a b) ↔ closeSq K unitK p := by
  unfold closeSq
  rw [spin_origin_product,sq_mul,z_sq,spin_norm]
  have he : (Z (K*K)).mul ((dot unitK unitK).mul ((Z (d a b*d a b)).mul (dot p p))) =
      (Z (d a b*d a b)).mul ((Z (K*K)).mul ((dot unitK unitK).mul (dot p p))) := by
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [he]
  have hd := integer_pos (d a b*d a b) (Int.mul_pos (spin_den_pos a b hb) (spin_den_pos a b hb))
  exact ⟨fun h=>le_cancel_left h hd,fun h=>le_mul_left h (Or.inr hd)⟩

theorem spin_radial_far (p : Vec) (a b K : Int) (hb : 0<b) :
    farSq K unitK (spin p a b) ↔ farSq K unitK p := by
  unfold farSq
  rw [spin_origin_product,sq_mul,z_sq,spin_norm]
  have he : (Z (K*K)).mul ((dot unitK unitK).mul ((Z (d a b*d a b)).mul (dot p p))) =
      (Z (d a b*d a b)).mul ((Z (K*K)).mul ((dot unitK unitK).mul (dot p p))) := by
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [he]
  have hd := integer_pos (d a b*d a b) (Int.mul_pos (spin_den_pos a b hb) (spin_den_pos a b hb))
  exact ⟨fun h=>lt_cancel_left h hd,fun h=>lt_mul_left h hd⟩

theorem sample_radial_close {p s : Vec} {b : Int} (hb : 0<b) {m : Nat}
    (hs : s∈shoulderSamples p b m) (K : Int) : closeSq K unitK s ↔ closeSq K unitK p := by
  unfold shoulderSamples at hs
  rcases List.mem_cons.mp hs with rfl|hs
  · rfl
  · obtain ⟨a,_,_,rfl⟩:=steps_member _ _ _ hs
    exact spin_radial_close p a b K hb

theorem sample_radial_far {p s : Vec} {b : Int} (hb : 0<b) {m : Nat}
    (hs : s∈shoulderSamples p b m) (K : Int) : farSq K unitK s ↔ farSq K unitK p := by
  unfold shoulderSamples at hs
  rcases List.mem_cons.mp hs with rfl|hs
  · rfl
  · obtain ⟨a,_,_,rfl⟩:=steps_member _ _ _ hs
    exact spin_radial_far p a b K hb

theorem tube_shell {p s w : Vec} {b : Int} (hb : 0<b) {m : Nat}
    (hp : Future p) (hs : s∈shoulderSamples p b m) (hw : Future w)
    (hws : closeSq 512 w s) :
    (∀ K : Int,closeSq K unitK p→closeSq (1024*K) unitK w) ∧
    (∀ K : Int,farSq (1024*K) unitK p→¬closeSq K unitK w) := by
  have hsF : Future s := by
    unfold shoulderSamples at hs
    rcases List.mem_cons.mp hs with rfl|hs'
    · exact hp
    · obtain ⟨a,_,_,rfl⟩:=steps_member _ _ _ hs'
      exact spin_future p hp a b hb
  constructor
  · intro K hk
    have h:=close_triangle (K:=K) (L:=512) unitK_future hsF hw ((sample_radial_close hb hs K).mpr hk) (close_symm hws)
    have he : 2*K*512=1024*K := by omega
    rwa [he] at h
  · intro K hfar hnear
    have hc:=close_triangle (K:=K) (L:=512) unitK_future hw hsF hnear hws
    have he : 2*K*512=1024*K := by omega
    rw [he] at hc
    exact not_close_far hfar ((sample_radial_close hb hs (1024*K)).mp hc)

end HyperbolicBugma.FermiShoulderRadius
