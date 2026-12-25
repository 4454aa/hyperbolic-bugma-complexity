import FastWorldWire
namespace HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def directWorldBatch (i : Nat) : Bool :=
  ((safeWireWords.drop (7*i)).take 7).all (directWorldOne worldWireMap)

theorem world_wire_batch_size : safeWireWords.length=56 := by native_decide

theorem directWorldBatches_sound (hF : (List.range 32).all wireRefFrameOK=true)
    (hB : ∀ i<8,directWorldBatch i=true) : worldWireChecked=true := by
  rw [←directWorldWordsCheck_eq]
  unfold directWorldWordsCheck
  rw [hF]
  simp only [Bool.true_and]
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hw
  have hi8:i/7<8:=by rw [world_wire_batch_size] at hi;omega
  have H:=hB (i/7) hi8
  unfold directWorldBatch at H
  apply List.all_eq_true.mp H w
  have hj : i%7<((safeWireWords.drop (7*(i/7))).take 7).length := by
    simp [List.length_take,List.length_drop]
    rw [world_wire_batch_size] at hi ⊢
    omega
  apply List.mem_iff_getElem.mpr
  refine ⟨i%7,hj,?_⟩
  rw [List.getElem_take,List.getElem_drop]
  simpa only [show 7*(i/7)+i%7=i by omega] using he

end HyperbolicBugma.GlobalTransport
