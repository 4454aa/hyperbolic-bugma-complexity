import NetworkFacts
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry

theorem goal_first_check : goalCells[0]! ∈ A ∧ goalCells[1]! ∈ A := by native_decide

theorem goal_first_zone : nonpos (forward seam0.v goalCells[0]!) := by native_decide

theorem goal_mem (n : Nat) : goalCells[0]! ∈ periodicMap n ∧ goalCells[1]! ∈ periodicMap n :=
  ⟨List.mem_append.mpr (Or.inl goal_first_check.1),List.mem_append.mpr (Or.inl goal_first_check.2)⟩

theorem goal_index_exists (n : Nat) :
    (∃ g,(periodicAtlas n).index.get? goalCells[0]! = some g) ∧
    (∃ h,(periodicAtlas n).index.get? goalCells[1]! = some h) := by
  have hh := goal_mem n
  have h0 := (fromFrames_index (pFrames n) goalCells[0]!).mpr (by simpa [pFrames,periodic_centers] using hh.1)
  have h1 := (fromFrames_index (pFrames n) goalCells[1]!).mpr (by simpa [pFrames,periodic_centers] using hh.2)
  exact ⟨Option.isSome_iff_exists.mp h0,Option.isSome_iff_exists.mp h1⟩

theorem goal_window_eq {kind : WindowKind} {n : Nat} {x : Vec} (hx : kind.query x) :
    (kind.chart n).pt x=goalCells[0]! ↔ x=goalCells[0]! := by
  cases kind with
  | first=>rfl
  | middle j=>
    change middleQuery x at hx
    change (chartPower j).pt x=goalCells[0]! ↔ x=goalCells[0]!
    rw [chartPower_pt]
    constructor <;> intro he
    · have hp := middle_query_grows hx j
      rw [he] at hp
      exact False.elim (pos_not_nonpos hp goal_first_zone)
    · have hp := middle_query_grows hx 0
      rw [show iterate frame 0 x=x by rfl,he] at hp
      exact False.elim (pos_not_nonpos hp goal_first_zone)
  | single j=>
    change middleZone x at hx
    change (chartPower j).pt x=goalCells[0]! ↔ x=goalCells[0]!
    rw [chartPower_pt]
    constructor <;> intro he
    · have hp:=zone_growth hx.1 j
      rw [he] at hp
      exact False.elim (pos_not_nonpos hp goal_first_zone)
    · have hp:=zone_growth hx.1 0
      rw [show iterate frame 0 x=x by rfl,he] at hp
      exact False.elim (pos_not_nonpos hp goal_first_zone)
  | last=>
    change lastQuery x at hx
    change (chartPower (n-3)).pt (shift inverse x)=goalCells[0]! ↔ x=goalCells[0]!
    rw [chartPower_pt]
    have hg : grows (shift inverse x) := by rcases hx with h|h; exact h.1; exact h.1
    constructor <;> intro he
    · have hp:=zone_growth hg (n-3)
      rw [he] at hp
      exact False.elim (pos_not_nonpos hp goal_first_zone)
    · have hp:=zone_growth hg 1
      have he' : iterate frame 1 (shift inverse x)=x := by simp [iterate,shift_inverse_r]
      rw [he',he] at hp
      exact False.elim (pos_not_nonpos hp goal_first_zone)

def portPairsN (n : Nat) := (portsN false n).zip (portsN true n)

theorem portPairs_mem {n : Nat} {p : Vec×Vec} :
    p∈portPairsN n ↔ ∃ l<n,∃ k<8,p=(portPoint false l k,portPoint true l k) := by
  unfold portPairsN portsN
  rw [List.zip_map]
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have hpair : q.1=q.2 ∧ q.1<8*n := by
      obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hq
      rw [List.getElem_zip] at he
      simp only [List.getElem_range] at he
      subst q
      simp at hi
      exact ⟨rfl,hi⟩
    exact ⟨q.1/8,by omega,q.1%8,by omega,by simp [Prod.map,hpair.1]⟩
  · rintro ⟨l,hl,k,hk,rfl⟩
    have hi : 8*l+k<((List.range (8*n)).zip (List.range (8*n))).length := by simp; omega
    have hm:=List.getElem_mem hi
    rw [List.getElem_zip] at hm
    simp only [List.getElem_range] at hm
    refine List.mem_map.mpr ⟨(8*l+k,8*l+k),hm,?_⟩
    simp [Prod.map,show (8*l+k)/8=l by omega,show (8*l+k)%8=k by omega]

theorem mapM_exists {α β : Type} (f : α→Option β) (xs : List α)
    (h : ∀ x∈xs,∃ y,f x=some y) : ∃ ys,xs.mapM f=some ys ∧ ys.length=xs.length := by
  induction xs with
  | nil=>exact ⟨[],rfl,rfl⟩
  | cons x xs ih=>
    obtain ⟨y,hy⟩:=h x (by simp)
    obtain ⟨ys,hys,hlen⟩ := ih (fun z hz=>h z (by simp [hz]))
    exact ⟨y::ys,by simp [List.mapM_cons,hy,hys],by simp [hlen]⟩

def buildPeriodic (n : Nat) : Option Network := do
  let A:=periodicAtlas n
  let ps ← (portPairsN n).mapM (fun (x,y)=>posesOf A x y)
  let go ← A.index.get? goalCells[0]!
  let ht ← A.index.get? goalCells[1]!
  return ⟨A,(ps.flatMap (fun (a,b)=>[a,b])).toArray,cutArray A.rows.size ps,(go,ht),baseArray A go⟩

theorem buildPeriodic_exists {T : Network} (hT : periodicReference=some T) {n : Nat} (hn : 3≤n) :
    ∃ U,buildPeriodic n=some U := by
  obtain ⟨ps,hps,_⟩ := mapM_exists (fun (x,y)=>posesOf (periodicAtlas n) x y) (portPairsN n)
    (by intro x hx; obtain ⟨l,hl,k,hk,rfl⟩ := portPairs_mem.mp hx; exact periodic_port_exists hT hn hl hk)
  obtain ⟨⟨go,hgo⟩,⟨ht,hht⟩⟩ := goal_index_exists n
  refine ⟨⟨periodicAtlas n,(ps.flatMap (fun (a,b)=>[a,b])).toArray,cutArray (periodicAtlas n).rows.size ps,(go,ht),baseArray (periodicAtlas n) go⟩,?_⟩
  unfold buildPeriodic
  simp only [hps,hgo,hht,bind,Option.bind,Pure.pure]

theorem buildPeriodic_witness {n : Nat} {U : Network} (h : buildPeriodic n=some U) :
    ∃ ps go ht,(portPairsN n).mapM (fun (x,y)=>posesOf (periodicAtlas n) x y)=some ps ∧
      (periodicAtlas n).index.get? goalCells[0]! = some go ∧
      (periodicAtlas n).index.get? goalCells[1]! = some ht ∧
      U=⟨periodicAtlas n,(ps.flatMap (fun (a,b)=>[a,b])).toArray,cutArray (periodicAtlas n).rows.size ps,(go,ht),baseArray (periodicAtlas n) go⟩ := by
  unfold buildPeriodic at h
  simp only [Std.HashMap.get?_eq_getElem?] at h
  cases hp : (portPairsN n).mapM (fun (x,y)=>posesOf (periodicAtlas n) x y) with
  | none=>simp only [hp,bind,Option.bind,reduceCtorEq] at h
  | some ps=>
    cases hg : (periodicAtlas n).index[goalCells[0]!]? with
    | none=>simp only [hp,hg,bind,Option.bind,reduceCtorEq] at h
    | some go=>
      cases hh : (periodicAtlas n).index[goalCells[1]!]? with
      | none=>simp only [hp,hg,hh,bind,Option.bind,reduceCtorEq] at h
      | some ht=>
        simp only [hp,hg,hh,bind,Option.bind,Pure.pure,Option.some.injEq] at h
        exact ⟨ps,go,ht,rfl,hg,hh,h.symm⟩

theorem buildPeriodic_reference {T : Network} (h : periodicReference=some T) :
    buildPeriodic 4=some T := by
  obtain ⟨ps,go,ht,hps,_,hg,hh,rfl⟩:=buildNetwork_witness h
  unfold buildPeriodic portPairsN
  rw [port_reference_checked.1,port_reference_checked.2]
  simp only [hps,hg,hh,bind,Option.bind,Pure.pure]

end HyperbolicBugma.GlobalTransport
