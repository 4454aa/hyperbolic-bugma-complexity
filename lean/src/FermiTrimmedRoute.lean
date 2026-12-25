import FermiRadialCrossing
import FermiHorizontalListSplit

namespace HyperbolicBugma.FermiTrimmedRoute
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.FermiRadialCrossing HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalMetric
open HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization

/-- Two independent first-exit cuts in any sampled corridor cannot
    cross if the anchors are farther apart than the metric triangle
    bound. The actual discrete sampled order is retained. -/
theorem two_sided_trim (a b : Vec) (ha : Future a) (hb : Future b)
    (f : Nat→Vec) (N : Nat) {C S : Int} (hC : 1≤C) (hS : 1≤S)
    (hStart : closeSq C a (f 0)) (hEnd : closeSq C b (f N))
    (hfarA : farSq C a (f N)) (hfarB : farSq C b (f 0))
    (hAB : farSq (2*(2*C*S)*(2*C*S)) a b)
    (hf : ∀ n,n≤N→Future (f n))
    (hstep : ∀ n,n<N→closeSq S (f n) (f (n+1))) :
    ∃ lo hi : Nat,0<lo ∧ lo<hi ∧ hi<N ∧
      farSq C a (f lo) ∧ closeSq (2*C*S) a (f lo) ∧
      farSq C b (f hi) ∧ closeSq (2*C*S) b (f hi) ∧
      (∀ n,n<lo→closeSq C a (f n)) ∧
      (∀ n,hi<n→n≤N→closeSq C b (f n)) := by
  obtain ⟨lo,hlo,hloN,hloFar,hloClose,hloPre⟩:=radial_crossing a ha f N hStart hfarA hf hstep
  let g := fun n : Nat=>f (N-n)
  have hg (n : Nat) (hn : n≤N) : Future (g n) := hf _ (by omega)
  have hgstep (n : Nat) (hn : n<N) : closeSq S (g n) (g (n+1)) := by
    unfold g
    have h:=hstep (N-(n+1)) (by omega)
    rw [show N-(n+1)+1=N-n by omega] at h
    exact close_symm h
  have hg0 : closeSq C b (g 0) := by simpa [g] using hEnd
  have hgN : farSq C b (g N) := by simpa [g] using hfarB
  obtain ⟨m,hm,hmN,hmFar,hmClose,hmPre⟩:=radial_crossing b hb g N hg0 hgN hg hgstep
  let hi:=N-m
  have hhiN : hi<N := by unfold hi; omega
  have hhiB : farSq C b (f hi) := hmFar
  have hhiC : closeSq (2*C*S) b (f hi) := hmClose
  have hcloseBound : C≤2*C*S := by
    have hmul:=Int.mul_le_mul_of_nonneg_left hS (show 0≤2*C by omega)
    rw [Int.mul_one] at hmul
    omega
  have hnon : 0≤2*C*S := by exact Int.mul_nonneg (by omega) (by omega)
  have hord : lo<hi := by
    by_cases hn : lo<hi
    · exact hn
    · exfalso
      have hle : hi≤lo := by omega
      have haClose : closeSq (2*C*S) a (f hi) := by
        by_cases he : hi=lo
        · rwa [he]
        · apply close_mono ha (hf hi (by omega)) (by omega : 0≤C) hcloseBound
          exact hloPre hi (by omega)
      have hABclose := close_triangle (K:=2*C*S) (L:=2*C*S) ha (hf hi (by omega)) hb haClose (close_symm hhiC)
      exact not_close_far hAB hABclose
  refine ⟨lo,hi,hlo,hord,hhiN,hloFar,hloClose,hhiB,hhiC,hloPre,?_⟩
  intro n hn hN
  have hm' : N-n<m := by unfold hi at hn; omega
  have h := hmPre (N-n) hm'
  unfold g at h
  rwa [show N-(N-n)=n by omega] at h

/-- The trimmed mesh between the real selected endpoints is an exact
    original lattice path with the same uniform tube estimate. -/
theorem subroute (j lo hi : Nat) (hlo : lo≤hi) (hhi : hi≤subdivisions j) :
    ∃ xs,Route originalEdge (nearest (point j lo)) (nearest (point j hi)) xs ∧
      xs.length≤(hi-lo+1)*localBudget ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
        ∃ p∈samples j lo (hi-lo),closeSq 192 w p := by
  have hr:=samples_route j lo (hi-lo) (by omega)
  rw [show lo+(hi-lo)=hi by omega] at hr
  obtain ⟨xs,hx,hlen,hm⟩:=lift_fermi_route hr (samples_valid j lo (hi-lo))
  rw [samples_length] at hlen
  exact ⟨xs,hx,hlen,hm⟩

end HyperbolicBugma.FermiTrimmedRoute
