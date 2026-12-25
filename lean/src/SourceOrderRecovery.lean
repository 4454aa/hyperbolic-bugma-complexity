import GlobalComponentOrder

namespace HyperbolicBugma.SourceOrderRecovery
open HyperbolicBugma.GadgetSource HyperbolicBugma.SourceGraph HyperbolicBugma.ComponentFlood
open HyperbolicBugma.GlobalComponentOrder HyperbolicBugma.RankToOrder

/-- The expensive component DP is evaluated only once per padded vertex,
not inside the subsequent sorting comparisons. -/
def keyArray {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) : Array Nat :=
  Array.ofFn (fun u : Fin N=>globalKey adj w u)

theorem keyArray_size {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) :
    (keyArray adj w).size=N := by simp [keyArray]

theorem keyArray_exact {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) (u : Fin N) :
    (keyArray adj w)[u.val]! =globalKey adj w u := by
  have h:u.val<(keyArray adj w).size:=by simpa [keyArray_size] using u.isLt
  rw [getElem!_pos (keyArray adj w) u.val h]
  simp [keyArray]

def cachedOrder {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) : Option (List (Fin N)) :=
  let keys:=keyArray adj w
  let xs:=rankOrder (fun u=>keys[u.val]!)
  if orderOK adj w xs then some xs else none

theorem cachedOrder_exact {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) :
    cachedOrder adj w=recoverOrder adj w := by
  have he:(fun u : Fin N=>(keyArray adj w)[u.val]!)=globalKey adj w:=funext (keyArray_exact adj w)
  unfold cachedOrder recoverOrder
  dsimp only
  rw [he]

/-- The input need not supply an order, only the fixed published width
bound. This deterministic recovery either constructs a checked Bandwidth
certificate or rejects the source as too wide. -/
def recoverBandwidth (S : Instance) (w : Nat) : Option (Bandwidth S w) :=
  match he:cachedOrder (adj S) w with
  | none=>none
  | some xs=>
    have h:=recoverOrder_sound ((cachedOrder_exact (adj S) w).symm.trans he)
    some (bandwidthFromOrder xs h.1 h.2.1 h.2.2)

theorem recoverBandwidth_correct {S : Instance} {w : Nat} (hw:0<w) (B:Bandwidth S w) :
    ∃ B',recoverBandwidth S w=some B' := by
  have H:HasOrder (adj S) w:=⟨source_order_exists B⟩
  obtain ⟨xs,hx⟩:=recoverOrder_complete (adj:=adj S) hw (fun h=>adj_sym h) (adj_irr S) H
  have he:cachedOrder (adj S) w=some xs:=(cachedOrder_exact _ _).trans hx
  unfold recoverBandwidth
  split
  · rename_i hn
    rw [he] at hn
    contradiction
  · exact ⟨_,rfl⟩

theorem recoverBandwidth_iff {S : Instance} {w : Nat} (hw:0<w) :
    (recoverBandwidth S w).isSome=true ↔ Nonempty (Bandwidth S w) := by
  constructor
  · intro he
    obtain ⟨B,hB⟩:=Option.isSome_iff_exists.mp he
    exact ⟨B⟩
  · rintro ⟨B⟩
    obtain ⟨B',hB⟩:=recoverBandwidth_correct hw B
    simp [hB]

end HyperbolicBugma.SourceOrderRecovery
