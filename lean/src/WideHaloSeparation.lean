import ActualArmTransport
import FermiHorizontalSplice
namespace HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.ComputedEdges
open HyperbolicBugma.LorentzCone HyperbolicBugma.SampleMargins HyperbolicBugma.FieldMetric
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualArmTransport
open HyperbolicBugma.FermiHorizontalSplice (edge_symm)

theorem walk_trans {a b c : Vec} {m n : Nat} (h : Walk a b m) (k : Walk b c n) : Walk a c (m+n) := by
  induction h with
  | nil _=>simpa using k
  | @cons u v w m he hr ih=>
    have hh:=Walk.cons he (ih k)
    rw [show m+n+1=m+1+n by omega] at hh
    exact hh

theorem walk_reverse {a b : Vec} {n : Nat} (h : Walk a b n) : Walk b a n := by
  induction h with
  | nil hf=>exact Walk.nil hf
  | @cons u v w n he hr ih=>
    obtain ⟨hf,_,_⟩:=originalEdge_close he
    exact walk_trans ih (Walk.cons (edge_symm he) (Walk.nil hf))

theorem no_short_walk {u v : Vec} (h : ¬closeSq (4^9) u v) {n : Nat} (hn : n≤9) :
    ¬Walk u v n := by
  intro hw
  obtain ⟨hu,hv,hc⟩:=walk_close hw
  have hFin : ∀ k : Fin 10,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^9:=by decide
  have hh:=hFin ⟨n,by omega⟩
  exact h (close_mono hu hv hh.1 hh.2 hc)

/-- Radius-three open neighborhoods and radius-five maneuver vacancy
    neighborhoods of separated routes do not meet and cannot be
    adjacent. This is a single uniform separation lemma for all macro
    edge and module template combinations. -/
theorem halo_no_contact {u v a b : Vec} {m n : Nat} (hGap : ¬closeSq (4^9) u v)
    (ha : Walk u a m) (hb : Walk v b n) (hmn : m+n+1≤9) :
    a≠b ∧ ¬originalEdge a b := by
  constructor
  · intro he
    subst b
    exact no_short_walk hGap (by omega) (walk_trans ha (walk_reverse hb))
  · intro he
    have hb':=walk_reverse hb
    have h:=Walk.cons he hb'
    exact no_short_walk hGap (by omega) (walk_trans ha h)

theorem no_query_open {q u x : Vec} {m : Nat}
    (hGap : ¬closeSq (4^5) q u) (hx : Walk u x m) (hm : m≤5) : q≠x := by
  intro he; subst x
  have hw:=walk_reverse hx
  obtain ⟨hq,hu,hc⟩:=walk_close hw
  have hFin : ∀ k : Fin 6,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^5:=by decide
  have hh:=hFin ⟨m,by omega⟩
  exact hGap (close_mono hq hu hh.1 hh.2 hc)

end HyperbolicBugma.WideHaloSeparation
