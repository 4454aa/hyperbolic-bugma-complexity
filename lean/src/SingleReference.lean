import PeriodicReference
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.Periodic

def rootSingleAt (T : Network) (root : Nat) (ls : Table) (u : Nat) : Bool :=
  if !(present ls u) then true
  else if u==win T then false
  else
    let p := if u==special T then T.ports[root]!/4 else u/4
    let code := if u==special T then T.ports[root]! else u
    if u != special T && T.cut[p]!.isSome then
      match T.ports.toList.findIdx? (fun x=>x==code) with
      | none=>false
      | some j=>[10,14].contains (j/2)
    else (queries T.atlas code).all (fun x=>decide (middleZone x))

def singleReferenceChecked : Bool := match periodicReference with
  | none=>false
  | some T=>[20,21,28,29].all (fun r=>
    let ls:=table T r
    (List.range ls.size).all (rootSingleAt T r ls))

theorem single_reference_test {T : Network} (hT : periodicReference=some T)
    (h : singleReferenceChecked=true) {r u : Nat} (hr : r∈([20,21,28,29]:List Nat))
    (hu : u<(table T r).size) : rootSingleAt T r (table T r) u=true := by
  unfold singleReferenceChecked at h
  rw [hT] at h
  have hh:=List.all_eq_true.mp h r hr
  exact List.all_eq_true.mp hh u (List.mem_range.mpr hu)

end HyperbolicBugma.GlobalTransport
