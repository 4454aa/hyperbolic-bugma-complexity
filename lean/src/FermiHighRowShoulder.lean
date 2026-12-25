import FermiHighRowCrossing
import FermiLocalShoulder
import FermiShoulderAttach

namespace HyperbolicBugma.FermiHighRowShoulder
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalShoulder HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.FermiShoulderAttach HyperbolicBugma.FermiIncident
open HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport HyperbolicBugma.FrameUniqueness

theorem step_s_pos {n m : Int} (hn : 0<n) (hm : 0<m) (hmn : m≤n) :
    (boostSample n m hn (by omega) hmn).s.positive=true := by
  unfold boostSample parameter paramS
  exact positive_mul (integer_pos 2 (by decide))
    (positive_mul (positive_mul (integer_pos m hm) A_pos) (integer_pos n hn))

theorem axis_s_pos {j : Nat} (hj : 0<j) : (axis j).s.positive=true := by
  cases j with
  | zero=>omega
  | succ n=>
    change ((advance (axis n)).s).positive=true
    exact positive_add_weak (axis n).cpos (nn_mul (Or.inr (by decide)) (advanceN_s_nonneg n axisOrigin (Or.inl rfl)))

theorem line_strict_c {t : LinePoint} (ht : t.s.positive=true) : (t.c.sub t.d).positive=true := by
  rcases line_c_ge_d t with h|h
  · have he:=line_spatial_gap t
    rw [h,pmul_comm Phi.zero,FermiStrip.pmul_zero] at he
    have hs := positive_mul (by decide : phi.positive=true) (positive_mul ht ht)
    change (phi.mul (sq t.s)).positive=true at hs
    rw [he] at hs
    contradiction
  · exact h

theorem local_y_neg (t : LinePoint) (j : Nat) (ht : t.s.positive=true) (hj : 0<j) :
    (pneg (localP t j).y).positive=true := by
  unfold localP
  rw [horizontal_local]
  change (pneg (((axis j).s.mul (axis j).c).mul (t.d.sub t.c))).positive=true
  have he : pneg (((axis j).s.mul (axis j).c).mul (t.d.sub t.c))=
      ((axis j).s.mul (axis j).c).mul (t.c.sub t.d) := by
    unfold pneg
    rw [pmul_sub,pmul_sub]
    apply phi_ext <;> simp [Phi.sub,Phi.zero] <;> omega
  rw [he]
  exact positive_mul (positive_mul (axis_s_pos hj) (axis j).cpos) (line_strict_c ht)

theorem local_far_k (t : LinePoint) (j : Nat) {C : Int} (hC : 0<C)
    (hf : farSq C (anchor 0 j) (fermi t (axis j))) :
    Lt ((Z C).mul t.d) (localP t j).k := by
  have hk : (localP t j).k=dot (anchor 0 j) (fermi t (axis j)) := by
    unfold localP
    change dot (southFrame j).c0 _=_
    rw [south_center]
  unfold Lt
  cases he : ((localP t j).k.sub ((Z C).mul t.d)).positive
  · have hle : Le (localP t j).k ((Z C).mul t.d) := nn_sub_from_not_greater he
    have hsq := le_sq hle (Or.inr (localP_future t j).1) (Or.inr (positive_mul (integer_pos C hC) t.dpos))
    rw [sq_mul,z_sq,hk] at hsq
    have hc : closeSq C (anchor 0 j) (fermi t (axis j)) := by
      unfold closeSq
      rw [(anchor_actual 0 j).1,fermi_norm,pone_mul]
      unfold denom
      rw [axis_d,pmul_one]
      exact hsq
    exact False.elim (not_close_far hf hc)
  · rfl

/-- At all sufficiently high rows, the initial horizontal mesh exits a
    chosen large radial neighborhood. The actual shoulder starting there
    reaches the appropriate local east straight ray while remaining
    strictly separated from the entire perpendicular local axis.
    The conclusion is a real original-lattice route, not only a curve. -/
theorem elevated_shoulder {C B L : Int} {k j : Nat} (hC : 1≤C)
    (hj0 : 0<j) (hk : 2*C<(2:Int)^k) (hj : 2*k≤j)
    (hL : 0≤L) (hmargin : 4096*L≤B) (hBC : B*B≤2*(C-1)) :
    ∃ m,0<m ∧ m≤subdivisions j ∧
      farSq C (anchor 0 j) (point j m) ∧ closeSq (6*C) (anchor 0 j) (point j m) ∧
      ∃ n xs,Route originalEdge (nearest (RoomSweep.inverseShift (southFrame j) (point j m))) (eastCenter n) xs ∧
       ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
         ∀ v : Vec,Future v→v.x=Phi.zero→¬closeSq L w v := by
  obtain ⟨m,hm,hmN,hfar,hclose,hprefix⟩:=high_row_crossing hC hk hj
  let t:=boostSample (subdivisions j) m (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  have he : point j m=fermi t (axis j) := point_direct j m hmN
  have ht : t.s.positive=true := step_s_pos (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  have hf := hfar
  rw [he] at hf
  let p:=localP t j
  have hp : Future p:=localP_future t j
  have hn : NN ((dot p p).sub Phi.one) := by
    unfold p localP
    rw [inverse_preserves_dot (southFrame j) (south_frame_gram j),←he]
    exact (point_valid j m).2
  have hx : p.x.positive=true := localP_x t j ht
  have hy : (pneg p.y).positive=true := local_y_neg t j ht hj0
  have hgap:=local_far_k t j (by omega : 0<C) hf
  have htrans:=localP_transverse t j hBC hgap
  obtain ⟨b,hb,hmesh,s,n,hs,hsB,hbefore,xs,hroute,hlen,hmem⟩:=shoulder_to_east p hp hn hx hy
  have hpEq : RoomSweep.inverseShift (southFrame j) (point j m)=p := by rw [he]; rfl
  refine ⟨m,hm,hmN,hfar,hclose,n,xs,by rwa [hpEq],?_⟩
  intro w hw
  obtain ⟨hwn,hwF,u,hu,hcloseU⟩:=hmem w hw
  refine ⟨hwn,hwF,?_⟩
  intro v hv hVert
  exact shoulder_clear hp hx (Or.inr hy) hb hmesh hs hsB hbefore hL hmargin htrans hwF hv hVert hu hcloseU

end HyperbolicBugma.FermiHighRowShoulder
