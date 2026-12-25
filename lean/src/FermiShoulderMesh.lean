import FermiPositiveScaling
import FermiScaleMetric
import FermiNearestRoute
import FiniteRouteList

namespace HyperbolicBugma.FermiShoulderMesh
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiIncident HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.FermiShoulder HyperbolicBugma.FermiPositiveScaling HyperbolicBugma.FermiScaleMetric
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.FiniteRouteList

def firstTrue (f : Nat→Bool) : Nat→Nat→Option Nat
  | i,0=>if f i then some i else none
  | i,n+1=>if f i then some i else firstTrue f (i+1) n

theorem firstTrue_spec (f : Nat→Bool) {i n k : Nat}
    (h : firstTrue f i n=some k) :
    i≤k ∧ k≤i+n ∧ f k=true ∧ ∀ j,i≤j→j<k→f j=false := by
  induction n generalizing i with
  | zero=>
    unfold firstTrue at h
    split at h
    · have he : i=k := by exact Option.some.inj h
      subst k
      exact ⟨by omega,by omega,by assumption,fun _ _ _=>by omega⟩
    · contradiction
  | succ n ih=>
    unfold firstTrue at h
    split at h
    · have he : i=k := Option.some.inj h
      subst k
      exact ⟨by omega,by omega,by assumption,fun _ _ _=>by omega⟩
    · have hf : f i=false := by cases hh:f i <;> simp_all
      obtain ⟨h1,h2,h3,h4⟩:=ih h
      exact ⟨by omega,by omega,h3,fun j hj hj' =>by
        by_cases he : j=i
        · rwa [he]
        · exact h4 j (by omega) hj'⟩

theorem firstTrue_exists (f : Nat→Bool) (i n : Nat) (h : f (i+n)=true) :
    ∃ k,firstTrue f i n=some k := by
  induction n generalizing i with
  | zero=>exact ⟨i,by simpa [firstTrue] using congrArg (fun b:Bool=>if b then some i else none) h⟩
  | succ n ih=>
    by_cases hi : f i=true
    · exact ⟨i,by simp [firstTrue,hi]⟩
    · have hf : f i=false := by cases hh:f i <;> simp_all
      obtain ⟨k,hk⟩:=ih (i+1) (by rwa [show i+1+n=i+(n+1) by omega])
      exact ⟨k,by simp [firstTrue,hf,hk]⟩

def crossingPredicate (p : Vec) (b : Int) (k : Nat) : Bool :=
  !(pneg (spin p k b).y).positive

theorem crossingPredicate_quarter (p : Vec) (hx : p.x.positive=true)
    {b : Int} (hb : 0<b) : crossingPredicate p b b.toNat=true := by
  unfold crossingPredicate
  rw [Int.toNat_of_nonneg (by omega : 0≤b),spin_quarter]
  have h := positive_mul (integer_pos (2*b*b) (Int.mul_pos (Int.mul_pos (by decide) hb) hb)) hx
  rw [neg_positive_false h]
  rfl

theorem crossing_exists (p : Vec) (hx : p.x.positive=true) {b : Int} (hb : 0<b) :
    ∃ m,firstTrue (crossingPredicate p b) 0 b.toNat=some m ∧
      m≤b.toNat ∧ NN (spin p m b).y ∧
      ∀ k,k<m→NN (pneg (spin p k b).y) := by
  obtain ⟨m,hm⟩:=firstTrue_exists (crossingPredicate p b) 0 b.toNat
    (by simpa using crossingPredicate_quarter p hx hb)
  obtain ⟨_,hm2,hp,hbefore⟩:=firstTrue_spec _ hm
  have hy : NN (spin p m b).y := by
    unfold crossingPredicate at hp
    cases he:(pneg (spin p m b).y).positive with
    | false=>
      have hh:=nn_sub_from_not_greater (p:=Phi.zero) (q:=(spin p m b).y) he
      simpa [Phi.sub,Phi.zero] using hh
    | true=>simp [he] at hp
  refine ⟨m,hm,by omega,hy,?_⟩
  intro k hk
  have h:=hbefore k (by omega) hk
  unfold crossingPredicate at h
  cases he:(pneg (spin p k b).y).positive with
  | false=>simp [he] at h
  | true=>exact Or.inr he

theorem spin_sample_valid (p : Vec) (hp : Future p)
    (hn : NN ((dot p p).sub Phi.one)) (a b : Int) (hb : 0<b) :
    (spin p a b).k.positive=true ∧ NN ((dot (spin p a b) (spin p a b)).sub Phi.one) := by
  refine ⟨(spin_future p hp a b hb).1,?_⟩
  rw [spin_norm]
  have hD:=spin_den_pos a b hb
  have h1 : Le Phi.one (Z (d a b*d a b)) := by
    change Le (Z 1) _
    have h:=Int.mul_pos hD hD
    exact le_z (by omega)
  have h2:=le_mul h1 hn (Or.inr (by decide : Phi.one.positive=true)) (integer_nn _ (Int.mul_nonneg (by omega) (by omega)))
  rw [pmul_one] at h2
  -- Since the native norm is >=1, the positive integer homogeneous
  -- rotation denominator only enlarges it.
  exact h2

def shoulderSamples (p : Vec) (b : Int) (m : Nat) : List Vec :=
  p::steps (fun k : Nat=>spin p k b) m 0

theorem shoulderSamples_length (p : Vec) (b : Int) (m : Nat) :
    (shoulderSamples p b m).length=m+2 := by
  unfold shoulderSamples
  rw [List.length_cons,steps_length]

theorem shoulderSamples_route (p : Vec) (hp : Future p) {b : Int} (hb : 0<b)
    (hB : Le ((Z 2).mul (phi.mul ((sq p.x).add (sq p.y)))) ((Z (b*b)).mul (dot p p))) (m : Nat) :
    Route (closeSq 3) p (spin p m b) (shoulderSamples p b m) := by
  have h := steps_route (E:=closeSq 3) (fun k : Nat=>spin p k b) m 0 (by
    intro k _ _
    dsimp only
    have hc:=spin_consecutive_close p hp (k:Int) b hb hB
    have hF1:=spin_future p hp k b hb
    have hF2:=spin_future p hp (k+1:Nat) b hb
    exact close_mono hF1 hF2 (by decide) (by decide) hc)
  simp only [Nat.zero_add,Int.natCast_zero] at h
  have hstart : closeSq 3 p (spin p 0 b) := by
    rw [spin_start]
    have hd:=integer_pos (b*b) (Int.mul_pos hb hb)
    have hh:= (close_scale (c:=Phi.one) (d:=Z (b*b)) (by decide) hd (u:=p) (v:=p) (K:=1)).mpr (close_self' p)
    have he : Vec.scale Phi.one p=p := by
      apply vec_ext <;> simp [Vec.scale,pone_mul]
    rw [he] at hh
    exact close_mono hp (scale_future hd hp) (by decide) (by decide) hh
  exact Route.cons hstart h
where
  close_self' (u : Vec) : closeSq 1 u u := by
    unfold closeSq
    rw [show Z (1*1)=Phi.one by decide,pone_mul]
    exact le_refl _

theorem shoulderSamples_valid (p : Vec) (hp : Future p)
    (hn : NN ((dot p p).sub Phi.one)) {b : Int} (hb : 0<b) (m : Nat) :
    ∀ u∈shoulderSamples p b m,u.k.positive=true ∧ NN ((dot u u).sub Phi.one) := by
  intro u hu
  unfold shoulderSamples at hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact ⟨hp.1,hn⟩
  · obtain ⟨k,_,_,rfl⟩:=steps_member (fun k : Nat=>spin p k b) m 0 hu
    exact spin_sample_valid p hp hn k b hb

/-- A finite exact shoulder starts at the supplied point and terminates
    just as the transverse spin reaches the east axis. Its complete
    original-lattice route is supplied by the real nearest-center
    reconstruction, not a continuum existence assumption. -/
theorem actual_shoulder_route (p : Vec) (hp : Future p)
    (hn : NN ((dot p p).sub Phi.one)) (hx : p.x.positive=true) :
    ∃ b : Int,0<b ∧ ∃ m : Nat,m≤b.toNat ∧ NN (spin p m b).y ∧
      (∀ k,k<m→NN (pneg (spin p k b).y)) ∧
      ∃ xs,Route originalEdge (nearest p) (nearest (spin p m b)) xs ∧
        xs.length≤(m+2)*localBudget ∧
        ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
          ∃ u∈shoulderSamples p b m,closeSq 192 w u := by
  obtain ⟨b,hb,hB⟩:=shoulder_mesh_exists p hp
  obtain ⟨m,_,hm,hy,hbefore⟩:=crossing_exists p hx hb
  have h:=shoulderSamples_route p hp hb hB m
  obtain ⟨xs,hx',hlen,hm'⟩:=lift_fermi_route h (shoulderSamples_valid p hp hn hb m)
  rw [shoulderSamples_length] at hlen
  exact ⟨b,hb,m,hm,hy,hbefore,xs,hx',hlen,hm'⟩

end HyperbolicBugma.FermiShoulderMesh
