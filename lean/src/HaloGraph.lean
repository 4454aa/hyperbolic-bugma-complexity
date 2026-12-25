import HaloTransport
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.CarrierProjection HyperbolicBugma.RemoteSettlement

/-- All combinatorial conditions of a genuine {5,4} cell-center graph
needed for the one-heart transport. The finite-support premise below
contains only the cells actually read by an action. -/
structure StepLaws (g : Geometry) : Prop where
  positive : 0<g.rows.size
  headings : ∀ p d q td,step g p d=some (q,td)→td<4
  noLoop : ∀ p d q td,step g p d=some (q,td)→p≠q
  injectPorts : ∀ p d e q qd qe, d<4→e<4 →
    step g p d=some (q,qd)→step g p e=some (q,qe)→d=e
  reciprocal : ∀ p d q td,step g p d=some (q,td) →
    ∃ x,step g q ((td+2)%4)=some (p,x)
  triangleFree : ∀ p d q td e a ah b bh,
    q≠a→step g p d=some (q,td)→step g p e=some (a,ah)→
      step g q b=some (a,bh)→False
  swept : ∀ p d h,g.sweep p d h 1=some (eventsAt g.rows p d h)

def stepFootprint (g : Geometry) (p h : Nat) : List Nat :=
  (step g p h).toList.flatMap fun (q,td)=>
    [q]++((step g q td).toList.flatMap (fun (b,bh)=>[b]++((step g b bh).toList.map Prod.fst)))

def movedFootprint (g : Geometry) (p h d : Nat) : List Nat :=
  let port:=(h+d)%4
  (step g p port).toList.flatMap fun (q,td)=>
    let nh:=(td+4-d)%4
    [q]++((step g q nh).toList.flatMap (fun (b,bh)=>[b]++((step g b bh).toList.map Prod.fst)))++
      (if d%2=1 then (eventsAt g.rows p port h).filterMap Event.cell else [])

def footprint (g : Geometry) (p h : Nat) : List Nat :=
  p::stepFootprint g p h++([1,2,3].flatMap (movedFootprint g p h))

theorem footprint_forward {g : Geometry} {p h a ah : Nat}
    (ha : step g p h=some (a,ah)) :
    a∈footprint g p h ∧
    ∀ b bh,step g a ah=some (b,bh)→
      b∈footprint g p h ∧ ∀ j jh,step g b bh=some (j,jh)→j∈footprint g p h := by
  constructor
  · simp [footprint,stepFootprint,ha]
  · intro b bh hb
    constructor
    · simp [footprint,stepFootprint,ha,hb]
    · intro j jh hj
      simp [footprint,stepFootprint,ha,hb,hj]

theorem footprint_other {g : Geometry} {p h d q td : Nat}
    (hd : d<4) (hd0 : d≠0) (hq : step g p ((h+d)%4)=some (q,td)) :
    q∈footprint g p h ∧
    (∀ b bh,step g q ((td+4-d)%4)=some (b,bh)→
      b∈footprint g p h ∧ ∀ j jh,step g b bh=some (j,jh)→j∈footprint g p h) ∧
    (d≠2→∀ ev∈eventsAt g.rows p ((h+d)%4) h,∀ j,ev.cell=some j→j∈footprint g p h) := by
  have hdM : d∈([1,2,3] : List Nat) := by simp;omega
  have aux (j : Nat) (hj : j∈movedFootprint g p h d) : j∈footprint g p h := by
    simp only [footprint,List.mem_cons,List.mem_append,List.mem_flatMap]
    exact Or.inr ⟨d,by simpa using hdM,hj⟩
  refine ⟨aux _ (by simp [movedFootprint,hq]),?_,?_⟩
  · intro b bh hb
    refine ⟨aux _ (by simp [movedFootprint,hq,hb]),?_⟩
    intro j jh hj
    exact aux _ (by simp [movedFootprint,hq,hb,hj])
  · intro hd2 ev hev j hj
    have hodd : d%2=1 := by omega
    apply aux
    simp only [movedFootprint,hq,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_append,hodd,beq_self_eq_true,if_true]
    exact Or.inr (List.mem_filterMap.mpr ⟨ev,hev,hj⟩)

theorem straight_noBack {g : Geometry} (L : StepLaws g) {p h a ah b bh : Nat}
    (ha : step g p h=some (a,ah)) (hb : step g a ah=some (b,bh)) : b≠p := by
  intro he;subst b
  obtain ⟨x,hx⟩:=L.reciprocal _ _ _ _ ha
  have h1:=L.injectPorts a ah ((ah+2)%4) p bh x (L.headings _ _ _ _ ha) (by omega) hb hx
  omega

theorem halo_from_graph {g : Geometry} (L : StepLaws g) {p h a ah : Nat}
    (hh : h<4) (ha : step g p h=some (a,ah)) :
    HaloGeometry (fun j=>j∈footprint g p h) g p h a ah := by
  obtain ⟨haM,hf⟩:=footprint_forward ha
  refine ⟨L.positive,by simp [footprint],haM,L.noLoop _ _ _ _ ha,hh,L.headings _ _ _ _ ha,ha,?_,?_⟩
  · intro b bh hb
    obtain ⟨hbM,hst⟩:=hf b bh hb
    refine ⟨hbM,straight_noBack L ha hb,Ne.symm (L.noLoop _ _ _ _ hb),L.headings _ _ _ _ hb,?_⟩
    intro j jh hj
    exact ⟨hst j jh hj,straight_noBack L hb hj,Ne.symm (L.noLoop _ _ _ _ hj)⟩
  · intro d hd hd0 q td hq
    obtain ⟨hqM,hf',hevs⟩:=footprint_other hd hd0 hq
    have hqa : q≠a := by
      intro h;subst q
      have he:=L.injectPorts p ((h+d)%4) h a td ah (by omega) hh hq ha
      omega
    refine ⟨hqM,Ne.symm (L.noLoop _ _ _ _ hq),hqa,?_,?_,?_⟩
    · intro b bh hb
      obtain ⟨hbM,hst⟩:=hf' b bh hb
      have hba : b≠a := by intro hh';subst b;exact L.triangleFree p ((h+d)%4) q td h a ah ((td+4-d)%4) bh hqa hq ha hb
      exact ⟨hbM,Ne.symm (L.noLoop _ _ _ _ hb),hba,
        fun j jh hj=>⟨hst j jh hj,straight_noBack L hb hj,Ne.symm (L.noLoop _ _ _ _ hj)⟩⟩
    · intro _
      obtain ⟨x,hx⟩:=L.reciprocal _ _ _ _ ha
      exact ⟨p,x,hx⟩
    · intro hd2
      exact ⟨L.swept p ((h+d)%4) h,hevs hd2⟩

end HyperbolicBugma.HaloTransport
