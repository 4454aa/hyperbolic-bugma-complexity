import ConcreteLift
namespace HyperbolicBugma.WireOwnedReach
open HyperbolicBugma.StripLayout HyperbolicBugma.StripRoutes HyperbolicBugma.RouteContraction
open HyperbolicBugma.GadgetSource HyperbolicBugma.PackedWireList HyperbolicBugma.StripStockCore
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock

theorem endpoint_reach_owned {b:Nat} (w:Wire b) {a:Node} (H:Own w a) :
    Reach (Move w) (.terminal w.lo) a := by
  have he (p:Port) (h:End w p):Reach (Move w) (.terminal w.lo) (.terminal p) := by
    rcases h with rfl|rfl
    · exact .refl _
    · exact wire_path w
  cases a with
  | terminal p => exact he p H
  | stub p k => exact reach_trans (he p H.1) (stem_path H.1 k H.2.1 H.2.2)
  | hor p =>
    obtain ⟨x0,y0⟩:=p
    obtain ⟨hy,hxl,hxh⟩:=H
    have HH:=horizontal_path w (x0-x w.lo) (by omega)
    rw [show x w.lo+(x0-x w.lo)=x0 by omega] at HH
    exact reach_trans (endpoint_to_corner (Or.inl rfl)) (hy ▸ HH)
  | ver p =>
    obtain ⟨x0,y0⟩:=p
    obtain ⟨hx,hy0,hy1⟩:=H
    have route (q:Port) (hq:End w q) (Hx:x0=x q):Reach (Move w) (.terminal w.lo) (.ver (x0,y0)) := by
      have h1:=stem_path (w:=w) hq (stemLength q.side) (len_positive q.side) (Nat.le_refl _)
      have h2:Reach (Move w) (.terminal q) (.ver (x q,3)):=.snoc h1 (Or.inl (Forward.top hq))
      have h3:=vert_path (w:=w) hq (y0-3) (by omega)
      rw [show 3+(y0-3)=y0 by omega] at h3
      rw [Hx]
      exact reach_trans (he q hq) (reach_trans h2 h3)
    rcases hx with hx|hx
    · exact route w.lo (Or.inl rfl) hx
    · exact route w.hi (Or.inr rfl) hx

theorem owned_reach {b:Nat} (w:Wire b) {a c:Node} (Ha:Own w a) (Hc:Own w c) :
    Reach (Move w) a c :=
  reach_trans (reach_reverse move_sym (endpoint_reach_owned w Ha)) (endpoint_reach_owned w Hc)

theorem physical_wire_reach {S:Instance} {w:Nat} (B:Bandwidth S w) (u:PackedWire B)
    (st:Nat→Stock) {a c:Node} (Ha:Own u.val a) (Hc:Own u.val c) :
    Reach (PhysicalStep actualLongContract B) ⟨a,st⟩ ⟨c,st⟩ := by
  have H:=owned_reach u.val Ha Hc
  clear Ha Hc
  induction H with
  | refl=>exact .refl _
  | snoc _ h ih=>exact .snoc ih (.wire u _ _ st h)
end HyperbolicBugma.WireOwnedReach
