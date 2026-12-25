import FermiOppositeClear
import FermiTemplateSize

namespace HyperbolicBugma.FermiStripClearance
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiMarginMonotone
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiTrimmedRoute HyperbolicBugma.FermiIncident
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiEdges HyperbolicBugma.FermiHorizontalSplice
open HyperbolicBugma.FermiOppositeClear HyperbolicBugma.FermiTemplateSize

theorem line_axis_distance (i n : Nat) : lineDot (axis i) (axis (i+n))=(axis n).c := by
  unfold axis
  rw [advanceN_add,dot_advanceN]
  unfold lineDot axisOrigin
  simp only [pone_mul,pmul_comm Phi.zero,FermiStrip.pmul_zero,pmul_zero]
  apply phi_ext <;> simp [Phi.sub,Phi.zero]

theorem axis_gap {i j k : Nat} {K : Int} (hK : K<(2:Int)^k) (hd : i+2*k≤j) :
    Lt ((Z K).mul ((axis i).d.mul (axis j).d)) (lineDot (axis i) (axis j)) := by
  have hi : i≤j:=by omega
  have hEq : j=i+(j-i):=by omega
  rw [axis_d,axis_d,pmul_one,pmul_one,hEq,line_axis_distance]
  have h:=advance_lower_long (show 2*k≤j-i by omega) axisOrigin (Or.inl rfl)
  change Le ((Z (2^k)).mul Phi.one) (axis (j-i)).c at h
  rw [pmul_one] at h
  exact lt_trans_le (lt_z hK) h

/-- Fermi strips of constant row-coordinate, and columns of constant
    horizontal coordinate, have quantitative uniform separation;
    the strip length and height of other coordinates are irrelevant. -/
theorem distinct_row_samples {i j k : Nat} {K : Int} (hK0 : 0<K) (hK : K<(2:Int)^k)
    (hd : i+2*k≤j) (t u : LinePoint) :
    farSq K (fermi t (axis i)) (fermi u (axis j)) :=
  fermi_far_vertical hK0 t (axis i) u (axis j) (axis_gap hK hd)

theorem distinct_col_samples {i j k : Nat} {K : Int} (hK0 : 0<K) (hK : K<(2:Int)^k)
    (hd : i+2*k≤j) (r s : LinePoint) :
    farSq K (fermi (axis i) r) (fermi (axis j) s) :=
  fermi_far_horizontal hK0 (axis i) r (axis j) s (axis_gap hK hd)

def RowTube (K : Int) (j : Nat) (w : Vec) : Prop :=
  Future w ∧ ∃ t : LinePoint,closeSq K w (fermi t (axis j))

def ColTube (K : Int) (i : Nat) (w : Vec) : Prop :=
  Future w ∧ ∃ r : LinePoint,closeSq K w (fermi (axis i) r)

theorem row_tube_mono {K M : Int} {j : Nat} {w : Vec} (hK : 0≤K) (hKM : K≤M)
    (h : RowTube K j w) : RowTube M j w := by
  obtain ⟨hw,t,ht⟩:=h
  exact ⟨hw,t,close_mono hw (fermi_future t (axis j)) hK hKM ht⟩

theorem row_tubes_clear {i j k : Nat} {R S L K : Int}
    (hR : 0≤R) (hS : 0≤S) (hL : 0≤L)
    (hK0 : 0<K) (hKS : 2*(2*R*L)*S≤K) (hK : K<(2:Int)^k)
    (hij : i+2*k≤j) {w z : Vec} (hw : RowTube R i w) (hz : RowTube S j z) :
    ¬closeSq L w z := by
  obtain ⟨hwF,t,ht⟩:=hw
  obtain ⟨hzF,u,hu⟩:=hz
  have htF:=fermi_future t (axis i)
  have huF:=fermi_future u (axis j)
  have hFar:=distinct_row_samples hK0 hK hij t u
  intro hwz
  have h1:=close_triangle (K:=R) (L:=L) htF hwF hzF (close_symm ht) hwz
  have h2:=close_triangle (K:=2*R*L) (L:=S) htF hzF huF h1 hu
  have hnon : 0≤2*(2*R*L)*S := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) hL)) hS
  exact not_close_far hFar (close_mono htF huF hnon hKS h2)

theorem col_tubes_clear {i j k : Nat} {R S L K : Int}
    (hR : 0≤R) (hS : 0≤S) (hL : 0≤L)
    (hK0 : 0<K) (hKS : 2*(2*R*L)*S≤K) (hK : K<(2:Int)^k)
    (hij : i+2*k≤j) {w z : Vec} (hw : ColTube R i w) (hz : ColTube S j z) :
    ¬closeSq L w z := by
  obtain ⟨hwF,t,ht⟩:=hw
  obtain ⟨hzF,u,hu⟩:=hz
  have htF:=fermi_future (axis i) t
  have huF:=fermi_future (axis j) u
  have hFar:=distinct_col_samples hK0 hK hij t u
  intro hwz
  have h1:=close_triangle (K:=R) (L:=L) htF hwF hzF (close_symm ht) hwz
  have h2:=close_triangle (K:=2*R*L) (L:=S) htF hzF huF h1 hu
  have hnon : 0≤2*(2*R*L)*S := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) hL)) hS
  exact not_close_far hFar (close_mono htF huF hnon hKS h2)

theorem translate_fermi (i : Nat) (t r : LinePoint) :
    xTranslate i (fermi t r)=fermi (advanceN i t) r := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [xTranslate,ih,advanceN,fermi_advance_x]

theorem row_tube_translate (i : Nat) {j : Nat} {K : Int} {w : Vec} (h : RowTube K j w) :
    RowTube K j (xTranslate i w) := by
  obtain ⟨hw,t,ht⟩:=h
  refine ⟨translate_future i hw,advanceN i t,?_⟩
  rw [←translate_fermi]
  exact (translate_close i).mpr ht

/-- Every actual center of a completely attached horizontal edge
    belongs to its own row tube, including both curved shoulders. -/
theorem horizontal_mem_row {j : Nat} {C R : Int} (hR : 192≤R) (hC : 0≤C) (hRC : 6144*C≤R)
    {w : Vec} (hw : Future w)
    (h : (∃ p∈samples j 0 (subdivisions j),closeSq 192 w p) ∨
      closeSq (6144*C) (anchor 0 j) w ∨ closeSq (6144*C) (anchor 1 j) w) : RowTube R j w := by
  rcases h with ⟨p,hp,hwp⟩|h|h
  · obtain ⟨n,_,hn,rfl⟩:=HyperbolicBugma.FiniteRouteList.steps_member (point j) (subdivisions j) 0 hp
    let t:=boostSample (subdivisions j) n (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
    have he : point j n=fermi t (axis j) := point_direct j n (by omega)
    exact ⟨hw,t,close_mono hw (fermi_future t (axis j)) (by decide) hR (by rwa [←he])⟩
  · exact ⟨hw,axis 0,close_mono hw (anchor_actual 0 j).2 (by omega) hRC (close_symm h)⟩
  · exact ⟨hw,axis 1,close_mono hw (anchor_actual 1 j).2 (by omega) hRC (close_symm h)⟩

theorem vertical_member (i j n : Nat) {v : Vec} (h : v∈verticalList i j n) :
    ∃ r,j≤r ∧ r≤j+n ∧ v=anchor i r := by
  induction n generalizing j with
  | zero=>simp [verticalList] at h; exact ⟨j,by omega,by omega,h⟩
  | succ n ih=>
    simp only [verticalList,List.mem_cons] at h
    rcases h with he|he
    · exact ⟨j,by omega,by omega,he⟩
    · obtain ⟨r,hr,hr',rfl⟩:=ih (j+1) he
      exact ⟨r,by omega,by omega,rfl⟩

theorem vertical_mem_col (i j n : Nat) {v : Vec} (h : v∈verticalList i j n) :
    ColTube 1 i v := by
  obtain ⟨r,_,_,rfl⟩:=vertical_member i j n h
  exact ⟨(anchor_actual i r).2,axis r,close_self (anchor i r)⟩

/-- A horizontal row well below or above a vertical segment stays
    strictly separated from the entire segment, independent of its
    column. Endpoint incidence is excluded by the spacing hypothesis. -/
theorem row_vertical_off_span {i j n r k : Nat} {R L K : Int}
    (hR : 0≤R) (hL : 0≤L) (hK0 : 0<K) (hKS : 4*R*L≤K) (hK : K<(2:Int)^k)
    (hOff : r+2*k≤j∨j+n+2*k≤r)
    {w v : Vec} (hw : RowTube R r w) (hv : v∈verticalList i j n) :
    ¬closeSq L w v := by
  obtain ⟨s,hs,hs',rfl⟩:=vertical_member i j n hv
  have hvs : RowTube 1 s (anchor i s) := ⟨(anchor_actual i s).2,axis i,close_self _⟩
  rcases hOff with hOff|hOff
  · exact row_tubes_clear hR (by decide) hL hK0 (by
      have he : 2*(2*R*L)*1=4*R*L := by simp only [Int.mul_one,←Int.mul_assoc,show (2:Int)*2=4 by decide]
      rwa [he]) hK (by omega) hw hvs
  · intro hclose
    apply row_tubes_clear (by decide : (0:Int)≤1) hR hL hK0 _ hK (by omega : s+2*k≤r) hvs hw
      (close_symm hclose)
    have he : 2*(2*(1:Int)*L)*R=4*R*L := by
      rw [show (2*(1:Int))=2 by decide]
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,show (2:Int)*2=4 by decide]
    rwa [he]

end HyperbolicBugma.FermiStripClearance
