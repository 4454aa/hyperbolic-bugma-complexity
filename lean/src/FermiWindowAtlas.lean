import FermiTemplateSize
import FermiEdges

namespace HyperbolicBugma.FermiWindowAtlas
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiTemplateSize HyperbolicBugma.FermiEdges
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualNearest

theorem translation_add (i j : Nat) (v : Vec) :
    xTranslate (i+j) v=xTranslate i (xTranslate j v) := by
  induction i with
  | zero => simp [xTranslate]
  | succ i ih => rw [Nat.succ_add,xTranslate,xTranslate,ih]

def farBool (B : Int) (u v : Vec) : Bool :=
  ((sq (dot u v)).sub ((Z (B*B)).mul ((dot u u).mul (dot v v)))).positive
theorem far_test {B : Int} {u v : Vec} : farBool B u v=true ↔ farSq B u v := by
  rfl

/-- For closed template families, compare only a fixed number of relative
    column positions, and transport every checked pair to arbitrary indices. -/
def checkWindow (B : Int) (k : Nat) (P Q : List Vec)
    (allowed : Nat→Vec→Vec→Bool) : Bool :=
  (List.range (2*k)).all fun n => P.all fun p => Q.all fun q =>
    allowed n p q || farBool B p (xTranslate n q)

theorem checkWindow_pair {B : Int} {k : Nat} {P Q : List Vec} {allowed : Nat→Vec→Vec→Bool}
    (h : checkWindow B k P Q allowed=true) {n : Nat} (hn : n<2*k)
    {p q : Vec} (hp : p∈P) (hq : q∈Q) (ha : allowed n p q=false) :
    farSq B p (xTranslate n q) := by
  unfold checkWindow at h
  rw [List.all_eq_true] at h
  have hg := h n (List.mem_range.mpr hn)
  rw [List.all_eq_true] at hg
  have hP := hg p hp
  rw [List.all_eq_true] at hP
  have hQ := hP q hq
  rw [ha] at hQ
  simp only [Bool.false_or] at hQ
  exact far_test.mp hQ

theorem checkWindow_all {B C K : Int} {k : Nat}
    (P Q : List Vec) (allowed : Nat→Vec→Vec→Bool)
    (hP : ∀ p∈P,Future p ∧ closeSq C unitK p)
    (hQ : ∀ q∈Q,Future q ∧ closeSq C unitK q)
    (hC : 0≤C) (hB : 0≤B) (hK : 4*C*C*B≤K) (hKpos : 0<K)
    (hk : K<(2:Int)^k) (hcheck : checkWindow B k P Q allowed=true)
    {i j : Nat} (hij : i≤j) {p q : Vec} (hp : p∈P) (hq : q∈Q)
    (ha : allowed (j-i) p q=false) :
    ¬closeSq B (xTranslate i p) (xTranslate j q) := by
  have he : j=i+(j-i) := by omega
  rw [he,translation_add,translate_close]
  by_cases hn : j-i<2*k
  · exact not_close_far (checkWindow_pair hcheck hn hp hq ha)
  · exact template_long_window (hP p hp).1 (hQ q hq).1 (hP p hp).2 (hQ q hq).2
      hC hB hK hKpos (by omega) hk

/-- The same finite test excludes original edges and equal cells for
    each prohibited template pair (including those far apart). -/
theorem nonincident_pair {p q : Vec} (hnp : dot p p=Phi.one)
    (hnq : dot q q=Phi.one) (h : ¬closeSq 2 p q) :
    p≠q ∧ ¬originalEdge p q := by
  constructor
  · intro he
    subst q
    apply h
    unfold closeSq
    rw [hnp]
    exact Or.inr (by decide)
  · intro he
    apply h
    have hd := (originalEdge_data he).2.2.2.2
    unfold closeSq
    rw [hnp,hnq,hd]
    exact Or.inr (by decide)

end HyperbolicBugma.FermiWindowAtlas
