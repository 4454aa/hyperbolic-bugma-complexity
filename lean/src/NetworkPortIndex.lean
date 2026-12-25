import PeriodicNetwork
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry

theorem mapM_getElem {α β : Type} {xs : List α} {f : α→Option β} {ys : List β}
    (h : xs.mapM f=some ys) :
    ys.length=xs.length ∧ ∀ k (hk : k<xs.length), ∃ h' : k<ys.length,f xs[k]=some ys[k] := by
  induction xs generalizing ys with
  | nil=>simp at h; subst ys; simp
  | cons x xs ih=>
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none=>simp [hx] at h
    | some z=>
      cases ht : xs.mapM f with
      | none=>simp [hx,ht] at h
      | some zs=>
        have he : z::zs=ys := by simpa [hx,ht] using h
        subst ys
        have hh:=ih ht
        refine ⟨by simp [hh.1],?_⟩
        intro k hk
        cases k with
        | zero=>exact ⟨by simp,hx⟩
        | succ k=>
          have hks : k<xs.length := by simpa using hk
          obtain ⟨hkz,he⟩:=hh.2 k hks
          exact ⟨by simpa using hkz,he⟩

theorem flatPairs_size (xs : List (Nat×Nat)) :
    (xs.flatMap (fun (a,b)=>[a,b])).length=2*xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rcases x with ⟨a,b⟩;simp [ih,Nat.mul_succ]

theorem flatPairs_get (xs : List (Nat×Nat)) {k : Nat} (hk : k<xs.length) (r : Nat) (hr : r<2) :
    (xs.flatMap (fun (a,b)=>[a,b]))[2*k+r]! = if r=0 then xs[k].1 else xs[k].2 := by
  induction xs generalizing k with
  | nil=>simp at hk
  | cons x xs ih=>
    rcases x with ⟨a,b⟩
    cases k with
    | zero=>
      have he : r=0∨r=1 := by omega
      rcases he with rfl|rfl <;> rfl
    | succ k=>
      have hks : k<xs.length := by simpa using hk
      have he : 2*(k+1)+r=(2*k+r)+2 := by omega
      rw [he]
      change (a::b::(xs.flatMap (fun (a,b)=>[a,b])))[2*k+r+2]! = if r=0 then xs[k].1 else xs[k].2
      exact ih hks

theorem portPairs_length (n : Nat) : (portPairsN n).length=8*n := by simp [portPairsN,portsN]

theorem portPairs_value {n l k : Nat} (hl : l<n) (hk : k<8) :
    (portPairsN n)[8*l+k]! = (portPoint false l k,portPoint true l k) := by
  have hi : 8*l+k<(portPairsN n).length := by rw [portPairs_length];omega
  rw [getElem!_pos (portPairsN n) (8*l+k) hi]
  unfold portPairsN portsN
  rw [List.getElem_zip]
  simp only [List.getElem_map,List.getElem_range]
  rw [show (8*l+k)/8=l by omega,show (8*l+k)%8=k by omega]

theorem periodic_ports_size {n : Nat} {T : Network} (h : buildPeriodic n=some T) : T.ports.size=16*n := by
  obtain ⟨ps,go,ht,hps,hg,hh,rfl⟩:=buildPeriodic_witness h
  change ((ps.flatMap (fun (a,b)=>[a,b])).toArray).size=_
  rw [List.size_toArray,flatPairs_size,(mapM_getElem hps).1,portPairs_length]
  omega

theorem periodic_ports_value {n l k : Nat} {T : Network} (h : buildPeriodic n=some T)
    (hl : l<n) (hk : k<8) (r : Nat) (hr : r<2) {a b : Nat}
    (hp : portPosePair n l k=some (a,b)) :
    T.ports[2*(8*l+k)+r]! = if r=0 then a else b := by
  obtain ⟨ps,go,ht,hps,hg,hh,rfl⟩:=buildPeriodic_witness h
  have hix : 8*l+k<(portPairsN n).length := by rw [portPairs_length];omega
  obtain ⟨hi,he⟩:=(mapM_getElem hps).2 _ hix
  have hpv := portPairs_value hl hk
  rw [getElem!_pos (portPairsN n) (8*l+k) hix] at hpv
  rw [hpv] at he
  change portPosePair n l k=some ps[8*l+k] at he
  rw [hp] at he
  have hs : ps[8*l+k]=(a,b) := (Option.some.inj he).symm
  change ((ps.flatMap (fun (a,b)=>[a,b])).toArray)[2*(8*l+k)+r]! = _
  rw [List.getElem!_toArray,flatPairs_get ps hi r hr,hs]

theorem mapPose_inj {f : Nat→Nat} (hf : ∀ i j,f i=f j→i=j) : ∀ a b,mapPose f a=mapPose f b→a=b := by
  intro a b h
  unfold mapPose at h
  have hh : f (a/4)=f (b/4) := by omega
  have hh':a/4=b/4 := hf _ _ hh
  omega

theorem periodic_port_chart {kind : WindowKind} {n l k : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U) (hn : 3≤n) (hg : kind.good n)
    (hl : l<4) (hk : k<8) (ha : kind.allowedLayer l)
    (hx : kind.query (portPoint false l k)) (r : Nat) (hr : r<2) :
    U.ports[2*(8*(kind.layerImage n l)+k)+r]! = mapPose (windowIndex kind n) T.ports[2*(8*l+k)+r]! := by
  obtain ⟨⟨a,b⟩,hp⟩:=reference_port_exists hT hl hk
  have he:=portPose_chart hg ha hx
  rw [hp] at he
  have hli:=kind.layerImage_lt hn hg ha
  rw [periodic_ports_value (buildPeriodic_reference hT) hl hk r hr hp,
      periodic_ports_value hU hli hk r hr he]
  split <;> rfl

end HyperbolicBugma.GlobalTransport
