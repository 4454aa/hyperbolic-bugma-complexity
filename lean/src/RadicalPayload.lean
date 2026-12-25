import AlgebraPayload

namespace HyperbolicBugma.RadicalPayload
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep
open HyperbolicBugma.CoefficientBound HyperbolicBugma.AlgebraPayload

def rootBudget (M : Nat) := 10*(M*M)+2*M+3

theorem rootB_ge (M : Nat) : M≤rootBudget M := by unfold rootBudget; omega

theorem rootB_ge2 (M : Nat) : 2*M≤rootBudget M := by unfold rootBudget; omega

theorem rat_bound {M : Nat} {n d : Phi} (hn : pn n≤M) (hd : pn d≤M) :
    rootBound M (rat n d) := by
  unfold rat
  have hz : pn Phi.zero=0 := by decide
  split <;> simp only [rootBound,pn_neg,hz] <;> exact ⟨hn,hd,by omega,by decide⟩

theorem discrim_bound {a b c : Phi} {M : Nat}
    (ha : pn a≤M) (hb : pn b≤M) (hc : pn c≤M) :
    pn ((sq b).sub (scale (a.mul c) 4))≤10*(M*M) := by
  have H := pn_sub (sq b) (scale (a.mul c) 4)
  have B := pn_mul b b
  change pn (sq b)≤2*pn b*pn b at B
  have C := pn_mul a c
  have S := pn_scale (a.mul c) 4
  have hB := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb) hb
  have hC := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hc
  have he : (4:Int).natAbs=4 := by decide
  rw [he] at S
  simp only [Nat.mul_assoc] at B C hB hC
  omega

def quadraticRoots (a b c : Phi) : List Root :=
  let D := (sq b).sub (scale (a.mul c) 4)
  let v := sign D
  if v<0 then [] else if v=0 then [rat (neg b) (scale a 2)]
  else [⟨neg b,scale a 2,D,-1⟩,⟨neg b,scale a 2,D,1⟩]

theorem quadratic_bound {a b c : Phi} {M : Nat}
    (ha : pn a≤M) (hb : pn b≤M) (hc : pn c≤M) {r : Root}
    (hr : r∈quadraticRoots a b c) : rootBound (rootBudget M) r := by
  let D := (sq b).sub (scale (a.mul c) 4)
  have hD0 := discrim_bound ha hb hc
  have hD : pn D≤rootBudget M := by unfold D rootBudget; omega
  have hn : pn (neg b)≤rootBudget M := by rw [pn_neg]; exact Nat.le_trans hb (rootB_ge M)
  have hd : pn (scale a 2)≤rootBudget M := by
    rw [pn_scale]
    have he : (2:Int).natAbs=2 := by decide
    rw [he]
    have H := rootB_ge2 M
    omega
  unfold quadraticRoots at hr
  dsimp only at hr
  split at hr
  · simp at hr
  · split at hr
    · simp at hr
      subst r
      exact rat_bound hn hd
    · simp at hr
      rcases hr with hr|hr <;> subst r
      · exact ⟨hn,hd,hD,by simp⟩
      · exact ⟨hn,hd,hD,by simp⟩

theorem roots_bound {p : Poly} {M : Nat} (hp : polyBound M p)
    {r : Root} (hr : r∈roots p) : rootBound (rootBudget M) r := by
  obtain ⟨ha,hb,hc⟩ := hp
  by_cases h0 : sign p.a=0
  · unfold roots at hr
    simp only [h0,if_true] at hr
    split at hr
    · simp at hr
    · simp at hr
      subst r
      exact rat_bound (by rw [pn_neg]; exact Nat.le_trans hc (rootB_ge M)) (Nat.le_trans hb (rootB_ge M))
  · by_cases hn : sign p.a<0
    · have hr' : r∈quadraticRoots (neg p.a) (neg p.b) (neg p.c) := by
        simpa [roots,quadraticRoots,h0,hn] using hr
      exact quadratic_bound (by simpa [pn_neg] using ha) (by simpa [pn_neg] using hb) (by simpa [pn_neg] using hc) hr'
    · have hr' : r∈quadraticRoots p.a p.b p.c := by
        simpa [roots,quadraticRoots,h0,hn] using hr
      exact quadratic_bound ha hb hc hr'

end HyperbolicBugma.RadicalPayload
