import StripLayout
namespace HyperbolicBugma.StripSize
open HyperbolicBugma.StripLayout

theorem finite_nodup_bound (n : Nat) (xs : List Nat)
    (hn : xs.Nodup) (hb : ∀ x, x∈xs→x<n) : xs.length≤n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a as => have h:=hb a (by simp); omega
  | succ n ih =>
    by_cases h : n∈xs
    · have hnd := List.Nodup.sublist (List.erase_sublist (a:=n) (l:=xs)) hn
      have hbd : ∀ x, x∈xs.erase n→x<n := by
        intro x hx
        have hh := (List.Nodup.mem_erase_iff hn).mp hx
        have h' := hb x hh.2
        omega
      have hlen := ih _ hnd hbd
      rw [List.length_erase_of_mem h] at hlen
      omega
    · have hbd : ∀ x, x∈xs→x<n := by
        intro x hx
        have h' := hb x hx
        have hn' : x≠n := by intro he; subst x; contradiction
        omega
      have hh := ih xs hn hbd
      omega

def code (p : Port) : Nat := 4*p.block+p.side.val

theorem code_inj {p q : Port} (h : code p=code q) : p=q := by
  unfold code at h
  have hb : p.block=q.block := by omega
  have hs : p.side=q.side := Fin.ext (by omega)
  cases p; cases q; simp_all

def codes {b : Nat} (ws : List (Wire b)) : List Nat :=
  ws.flatMap (fun w=>[code w.lo,code w.hi])

theorem codes_length {b : Nat} (ws : List (Wire b)) : (codes ws).length=2*ws.length := by
  induction ws with
  | nil => simp [codes]
  | cons w ws ih => simp [codes,List.flatMap_cons,codes] at ih ⊢; omega

theorem codes_bounded {b m : Nat} (ws : List (Wire b))
    (hb : ∀ w, w∈ws→w.lo.block<m ∧ w.hi.block<m) :
    ∀ c, c∈codes ws→c<4*m := by
  intro c hc
  obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp hc
  have h := hb w hw
  simp at hm
  rcases hm with rfl|rfl <;> simp [code] <;> omega

/-- Distinct port incidences mean at most two wires per four-socket
    block on average (counting both wire endpoints). -/
theorem wire_count {b m : Nat} (ws : List (Wire b))
    (hn : (codes ws).Nodup)
    (hb : ∀ w, w∈ws→w.lo.block<m ∧ w.hi.block<m) :
    ws.length≤2*m := by
  have h := finite_nodup_bound (4*m) (codes ws) hn (codes_bounded ws hb)
  rw [codes_length] at h
  omega

theorem total_length_bound {b : Nat} (ws : List (Wire b)) :
    (ws.map edgeLength).sum ≤ ws.length*(14*b+29) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h := edge_length_bound w
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem linear_strip_size {b m : Nat} (ws : List (Wire b))
    (hn : (codes ws).Nodup)
    (hb : ∀ w, w∈ws→w.lo.block<m ∧ w.hi.block<m) :
    (ws.map edgeLength).sum ≤ 2*m*(14*b+29) := by
  exact Nat.le_trans (total_length_bound ws)
    (Nat.mul_le_mul_right (14*b+29) (wire_count ws hn hb))

end HyperbolicBugma.StripSize
