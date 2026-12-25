import WireCertificateDirect
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry

/-- The exact selected-direction world footprint, including hypothetical
wall queries, in the computation-only but definitionally identical form. -/
def extendedQueries (T : Atlas) (u : Nat) (ds : List Nat) : List Vec :=
  ds.flatMap (fun d=>wordPoints (wordBase T (u/4) (u%4)) (d%4))

theorem extendedQueries_mem {T : Atlas} {u : Nat} {ds : List Nat} {d : Fin 4}
    (hd : d.val∈ds) {x : Vec} (hx : x∈wordPoints (wordBase T (u/4) (u%4)) d.val) :
    x∈extendedQueries T u ds := by
  apply List.mem_flatMap.mpr
  refine ⟨d.val,hd,?_⟩
  rwa [Nat.mod_eq_of_lt d.isLt]
end HyperbolicBugma.GlobalTransport
