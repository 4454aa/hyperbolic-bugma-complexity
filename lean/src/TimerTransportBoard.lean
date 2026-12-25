import TimerTransportInventory
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.CellList HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport HyperbolicBugma.Segments
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The full state model of the physical timer, with fixed module seed
inventory and actual goal pair, satisfies the generic clean transport
invariant. -/
theorem timerBoard_clean_carrier {n p h a ah e eh v vh : Nat}
    {get : Nat→Seed} (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hf : CarryFree (fixedObjects n get (goalObjects e eh v vh)) p a)
    (C : Carrier (timerInitialGeometry n)
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) p h a ah) :
    CleanCarrier (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e eh v vh
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) p h := by
  have hne : ∀ o∈timerCarry p h a ah,enemy o.2.1=false := by
    intro o ho
    simp only [timerCarry,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl <;> rfl
  refine ⟨a,ah,C,timerBoard_sentinel hg hne hG,timerBoard_size _ _ _ _ _,?_⟩
  intro j hj
  exact timerBoard_rest_exact hf hj

/-- A clean normalized live state with the same fixed inventory is
literally the canonical timerBoard for its current carrier. This is an
equality of State (including all empty-cell directions), not just an
equivalence modulo a projection. -/
theorem clean_timerBoard_exact {n p h e eh v vh : Nat}
    {get : Nat→Seed} {s : State} (hg : StockValid n get)
    (hC : CleanCarrier (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e eh v vh s p h)
    (hN : EmptyNormalized s) :
    ∃ a ah,
      s=timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh) ∧
      Carrier (timerInitialGeometry n) s p h a ah ∧
      CarryFree (fixedObjects n get (goalObjects e eh v vh)) p a := by
  obtain ⟨a,ah,C,G,hsz,hR⟩:=hC
  have hp : p<(periodicAtlas n).rows.size := by have hp:=C.pBound; rwa [hsz] at hp
  have ha : a<(periodicAtlas n).rows.size := by have ha:=C.aBound; rwa [hsz] at ha
  have h0p : inventoryAt (fixedObjects n get (goalObjects e eh v vh)) p=none := by
    rw [←hR p hp];simp [restCell]
  have h0a : inventoryAt (fixedObjects n get (goalObjects e eh v vh)) a=none := by
    rw [←hR a ha];simp [restCell]
  have hf := carryFree_from_inventory (fixed_nonzero hg) h0p h0a
  let T:=timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)
  have Hnorm : EmptyNormalized T:=timerBoard_normalized _ _ _ _ _
  have hsize : s.cells.size=T.cells.size := hsz.trans (timerBoard_size _ _ _ _ _).symm
  have Hread :=timerBoard_carry_reads (h:=h) (ah:=ah) hp ha C.distinct hf
  have ht : s=T := by
    apply state_eq_roles (p:=p) (a:=a) Hnorm hN hsize
    · exact C.player.trans (timerBoard_player _ _ _ _ _).symm
    · exact C.status.trans (timerBoard_status _ _ _ _ _).symm
    · exact C.hero.trans Hread.1.symm
    · exact C.attach.trans Hread.2.symm
    · intro j hj
      have hj' : j<(periodicAtlas n).rows.size := by simpa [T,timerBoard_size] using hj
      exact (hR j hj').trans (timerBoard_rest_exact hf hj').symm
  exact ⟨a,ah,ht,C,hf⟩

/-- Any safe relaxed transport path is realized by an equally long
actual input sequence between two canonical timer boards with identical
fixed seed inventory and actual goal. -/
theorem timerBoard_transport_lift {n p h a ah e eh v vh k q nh : Nat}
    {get : Nat→Seed} (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hf : CarryFree (fixedObjects n get (goalObjects e eh v vh)) p a)
    (C : Carrier (timerInitialGeometry n)
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) p h a ah)
    (P : SafePosePath (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh)))
      e v (p,h) (q,nh) k) :
    ∃ b bh,
      HyperbolicBugma.Segments.Path (actualLiveAction (timerInitialGeometry n))
        (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh))
        (timerBoard n get q (timerCarry q nh b bh) (goalObjects e eh v vh)) k ∧
      Carrier (timerInitialGeometry n)
        (timerBoard n get q (timerCarry q nh b bh) (goalObjects e eh v vh)) q nh b bh ∧
      CarryFree (fixedObjects n get (goalObjects e eh v vh)) q b := by
  have hC:=timerBoard_clean_carrier hg hG hf C
  have hN:=timerBoard_normalized n get p (timerCarry p h a ah) (goalObjects e eh v vh)
  obtain ⟨t,ht,hCt,hNt⟩:=lift_safe_normalized_path P hC hN
  obtain ⟨b,bh,hEq,hCb,hfb⟩:=clean_timerBoard_exact hg hCt hNt
  rw [hEq] at ht hCb
  exact ⟨b,bh,ht,hCb,hfb⟩

end HyperbolicBugma.GlobalTransport
