import ExtendedAllowed
import AllPrefixChart
import FastReferenceCheck
import ExtendedQueries
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances HyperbolicBugma.GlobalTransport.Thin
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def extendedAt (T : Network) (root gi : Nat) (ls : Table) (u : Nat) : Bool :=
  if !(present ls u) || u==win T then true
  else if u==special T then
    (extendedQueries T.atlas T.ports[root]! [if root%2=0 then 2 else 0]).all (extendedAllowed gi)
  else if T.cut[u/4]!.isSome then true
  else (extendedQueries T.atlas u [0,1,2,3]).all (extendedAllowed gi)

def extendedRootCheck (T : Network) (root : Nat) (ls : Table) : Bool :=
  match ownerGroup root with
  | none=>false
  | some gi=>(List.range ls.size).all (extendedAt T root gi ls)

def extendedReferenceCheck (T : Network) : Bool :=
  (List.range 64).all (fun r=>extendedRootCheck T r (table T r))

def extendedPeriodicChecked : Bool :=
  match quickPeriodicReference with
  | none=>false
  | some T=>extendedReferenceCheck T

theorem extended_reference_at {T : Network} (hT : periodicReference=some T)
    (hc : extendedPeriodicChecked=true) {r u : Nat} (hr : r<64)
    (hu : u<(table T r).size) :
    ∃ gi,ownerGroup r=some gi ∧ extendedAt T r gi (table T r) u=true := by
  unfold extendedPeriodicChecked at hc
  rw [quickPeriodicReference_eq,hT] at hc
  have H:=List.all_eq_true.mp hc r (List.mem_range.mpr hr)
  unfold extendedRootCheck at H
  cases hg:ownerGroup r with
  | none=>simp [hg] at H
  | some gi=>
    simp only [hg] at H
    exact ⟨gi,rfl,List.all_eq_true.mp H u (List.mem_range.mpr hu)⟩

theorem extended_ready_ordinary {T : Network} (hT : periodicReference=some T)
    (hc : extendedPeriodicChecked=true)
    {kind : WindowKind} {l k r u : Nat} (hl : l<4) (hk : k<8) (hr : r<2)
    (hclass : classOK kind l k r=true)
    (hp : present (table T (2*(8*l+k)+r)) u=true) (hu : u<special T)
    (hnc : T.cut[u/4]!.isSome=false) :
    ∀ x∈extendedQueries T.atlas u [0,1,2,3],kind.query x := by
  let root:=2*(8*l+k)+r
  obtain ⟨gi,hgi,hm⟩:=classOK_extract hclass
  have hb : u<(table T root).size:=by
    obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hp
    exact lookup_bound ha
  obtain ⟨gi',hg',H⟩:=extended_reference_at hT hc (by dsimp [root];omega) hb
  have he:gi'=gi:=Option.some.inj (hg'.symm.trans hgi)
  subst gi'
  have hnwin:u≠win T:=by unfold win;omega
  have hnsp:u≠special T:=by omega
  have hp' : present (table T root) u=true:=hp
  have H' : (extendedQueries T.atlas u [0,1,2,3]).all (extendedAllowed gi)=true:=by
    simpa [extendedAt,hp',hnwin,hnsp,hnc] using H
  intro x hx
  exact extended_allowed_query hm (List.all_eq_true.mp H' x hx)

theorem extended_ready_root {T : Network} (hT : periodicReference=some T)
    (hc : extendedPeriodicChecked=true)
    {kind : WindowKind} {l k r : Nat} (hl : l<4) (hk : k<8) (hr : r<2)
    (hclass : classOK kind l k r=true)
    (hp : present (table T (2*(8*l+k)+r)) (special T)=true) :
    ∀ x∈extendedQueries T.atlas T.ports[2*(8*l+k)+r]! [if (2*(8*l+k)+r)%2=0 then 2 else 0],kind.query x := by
  let root:=2*(8*l+k)+r
  obtain ⟨gi,hgi,hm⟩:=classOK_extract hclass
  have hb : special T<(table T root).size:=by
    obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hp
    exact lookup_bound ha
  obtain ⟨gi',hg',H⟩:=extended_reference_at hT hc (by dsimp [root];omega) hb
  have he:gi'=gi:=Option.some.inj (hg'.symm.trans hgi)
  subst gi'
  have hnwin:special T≠win T:=by unfold win;omega
  have hp' : present (table T root) (special T)=true:=hp
  have H' : (extendedQueries T.atlas T.ports[root]! [if root%2=0 then 2 else 0]).all (extendedAllowed gi)=true:=by
    simpa [extendedAt,hp',hnwin] using H
  intro x hx
  exact extended_allowed_query hm (List.all_eq_true.mp H' x hx)
end HyperbolicBugma.GlobalTransport
