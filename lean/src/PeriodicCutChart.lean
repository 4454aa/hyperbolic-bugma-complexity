import PeriodicCutCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry

theorem periodic_cut_chart {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hn : 3≤n) (hg : kind.good n) {p : Nat}
    (hp : p<(pFrames 4).size) (hx : kind.query (pFrames 4)[p]!.c0) :
    U.cut[windowIndex kind n p]!.isSome=T.cut[p]!.isSome := by
  have he:=window_index_frame hg hp hx
  have h0:=periodic_cut (buildPeriodic_reference hT) hp
  have h1:=periodic_cut hU he.1
  have hh := WindowKind.cut_mem_iff hn hg hx
  rw [he.2,(kind.chart n).center] at h1
  cases hq : U.cut[windowIndex kind n p]!.isSome <;> cases hr : T.cut[p]!.isSome <;> simp only [hq,hr,Bool.false_eq_true,true_iff,false_iff] at h0 h1 ⊢
  · exact False.elim (h1 (hh.mp h0))
  · exact False.elim (h0 (hh.mpr h1))


end HyperbolicBugma.GlobalTransport
