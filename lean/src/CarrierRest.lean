import HaloTransport
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.CarrierActions HyperbolicBugma.RawCarrier
open HyperbolicBugma.CarrierSettlement HyperbolicBugma.WriteFrame

/-- Literal stationary object inventory: remove the two active carrier
cells and ignore meaningless headings of empty cells. Nonempty objects
retain their exact id and direction. -/
def restCell (s : State) (p a j : Nat) : Option Entity :=
  if j=p ∨ j=a ∨ s.cells[j]!.id=0 then none else some s.cells[j]!

theorem forward_rest {s : State} {p a ah b bh j : Nat}
    (hpB : p<s.cells.size) (hj : j<s.cells.size)
    (hpa : p≠a) (hbp : b≠p) (hba : b≠a)
    (hb0 : s.cells[b]!.id=0) :
    restCell (movedHero (movedHeart s a b bh) p a ah) a b j=restCell s p a j := by
  by_cases he : j=a
  · subst j;simp [restCell]
  · by_cases hb : j=b
    · subst j;simp [restCell,hb0]
    · by_cases hp : j=p
      · subst j
        have hz : (movedHero (movedHeart s a b bh) p a ah).cells[p]!.id=0 :=
          movedHero_old_empty (by rwa [movedHeart_size]) (Ne.symm hpa)
        simp [restCell,hz]
      · rw [restCell,restCell]
        rw [movedHero_outside (by rwa [movedHeart_size]) (Ne.symm hp) (Ne.symm he),
          movedHeart_outside hj (Ne.symm he) (Ne.symm hb)]
        simp [he,hb,hp]

theorem side_rest {s : State} {p a q nh b bh j : Nat}
    (hpB : p<s.cells.size) (haB : a<s.cells.size) (hj : j<s.cells.size)
    (hpa : p≠a) (hqp : q≠p) (hqa : q≠a) (hbq : b≠q) (hba : b≠a)
    (hq0 : s.cells[q]!.id=0) (hb0 : b≠p→s.cells[b]!.id=0) :
    restCell (movedHeart (movedHero s p q nh) a b bh) q b j=restCell s p a j := by
  by_cases he : j=q
  · subst j;simp [restCell,hq0]
  · by_cases hb : j=b
    · subst j
      by_cases hbp : b=p
      · subst b;simp [restCell]
      · simp [restCell,hb0 hbp]
    · by_cases hp : j=p
      · subst j
        have hz : (movedHeart (movedHero s p q nh) a b bh).cells[p]!.id=0 := by
          rw [movedHeart_outside (by rwa [movedHero_size]) (Ne.symm hpa) (Ne.symm hb)]
          exact movedHero_old_empty hpB hqp
        simp [restCell,hz]
      · by_cases ha : j=a
        · subst j
          have hz : (movedHeart (movedHero s p q nh) a b bh).cells[a]!.id=0 :=
            movedHeart_old_empty (by rwa [movedHero_size])
          simp [restCell,hz]
        · rw [restCell,restCell]
          rw [movedHeart_outside (by rwa [movedHero_size]) (Ne.symm ha) (Ne.symm hb),
            movedHero_outside hj (Ne.symm hp) (Ne.symm he)]
          simp [he,hb,hp,ha]

end HyperbolicBugma.HaloTransport
