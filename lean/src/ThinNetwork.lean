import PeriodicBase
import PeriodicReference

namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances HyperbolicBugma.Physical

/-- Same exact geometry/ports/cuts as Network, without precomputing the
entire 4*N by 4 movement table. -/
structure ThinNetwork where
  atlas : Atlas
  ports : Array Nat
  cut : Array (Option Nat)
  goals : Nat×Nat

def thick (T : ThinNetwork) : Network :=
  ⟨T.atlas,T.ports,T.cut,T.goals,baseArray T.atlas T.goals.1⟩

def buildThin (T : Atlas) : Option ThinNetwork := do
  let pairs ← (portCenters.zip portForwards).mapM (fun (a,b)=>posesOf T a b)
  if pairs.length != 32 then none else
  let ports := (pairs.flatMap (fun (a,b)=>[a,b])).toArray
  let cut := cutArray T.rows.size pairs
  let goal ← T.index.get? goalCells[0]!
  let heart ← T.index.get? goalCells[1]!
  return ⟨T,ports,cut,(goal,heart)⟩

theorem buildNetwork_thin (A : Atlas) :
    buildNetwork A=(buildThin A).map thick := by
  unfold buildNetwork buildThin
  cases h : (portCenters.zip portForwards).mapM (fun (a,b)=>posesOf A a b) with
  | none=>rfl
  | some ps=>
    simp only [h,bind,Option.bind]
    by_cases hp : ps.length=32
    · simp only [hp,bne_self_eq_false,Bool.false_eq_true,if_false]
      cases hg : A.index.get? goalCells[0]! with
      | none=>rfl
      | some go=>
        cases hh : A.index.get? goalCells[1]! with
        | none=>rfl
        | some ht=>rfl
    · simp [hp]

def sp (T : ThinNetwork) := 4*T.atlas.rows.size
def wn (T : ThinNetwork) := sp T+1

def baseAt (T : ThinNetwork) (u : Nat) : List (Nat×Nat) :=
  if u<sp T then moveChoices T.atlas T.goals.1 (u/4) (u%4) (wn T) else []

theorem thin_baseArray_apply (A : Atlas) (go p d : Nat) (hp : p<A.rows.size) (hd : d<4) :
    (baseArray A go)[4*p+d]! = moveChoices A go p d (4*A.rows.size+1) := by
  unfold baseArray
  have hi : 4*p+d < ((Array.range (4*A.rows.size)).map
      (fun i=>moveChoices A go (i/4) (i%4) (4*A.rows.size+1))).size := by
    simp; omega
  rw [getElem!_pos ((Array.range (4*A.rows.size)).map (fun i=>moveChoices A go (i/4) (i%4) (4*A.rows.size+1))) (4*p+d) hi,Array.getElem_map,Array.getElem_range]
  rw [show (4*p+d)/4=p by omega,show (4*p+d)%4=d by omega]

theorem baseAt_correct (T : ThinNetwork) (u : Nat) :
    (thick T).base[u]? = some (baseAt T u) ∨
      ((thick T).base[u]?=none ∧ baseAt T u=[]) := by
  -- Ordinary array lookup is proved more directly below; use safe lookup
  -- to avoid any accidental dependence on out-of-bounds default values.
  unfold thick baseAt sp wn
  by_cases hu : u<4*T.atlas.rows.size
  · left
    have H : u<(baseArray T.atlas T.goals.1).size := by simpa [baseArray] using hu
    rw [Array.getElem?_eq_getElem H]
    have h := thin_baseArray_apply T.atlas T.goals.1 (u/4) (u%4) (by omega) (by omega)
    rw [show 4*(u/4)+u%4=u by omega,getElem!_pos (baseArray T.atlas T.goals.1) u H] at h
    simp [hu,h,sp]
  · right
    have H : ¬u<(baseArray T.atlas T.goals.1).size := by simpa [baseArray] using hu
    simp [Array.getElem?_eq_none (show (baseArray T.atlas T.goals.1).size≤u by omega),hu]

theorem baseAt_eq (T : ThinNetwork) (u : Nat) :
    (thick T).base[u]! = baseAt T u := by
  have h:=baseAt_correct T u
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
  rcases h with h|⟨h,h'⟩
  · rw [h]; rfl
  · rw [h,h']; rfl

def nextThin (T : ThinNetwork) (root u : Nat) : List Nat :=
  if u==sp T then
    ((baseAt T T.ports[root]!).filter (fun (d,_)=>d==(if root%2=0 then 2 else 0))).map Prod.snd
  else if u≥sp T || T.cut[u/4]!.isSome then [] else
    ((baseAt T u).map Prod.snd).filter (fun v=>v != T.ports[root]!)

theorem nextThin_eq (T : ThinNetwork) (root : Nat) :
    nextThin T root=HyperbolicBugma.GlobalTransport.next (thick T) root := by
  funext u
  unfold nextThin HyperbolicBugma.GlobalTransport.next
  rw [baseAt_eq,baseAt_eq]
  rfl

def tableThin (T : ThinNetwork) (root : Nat) : Table :=
  generate (sp T+2) (sp T) (nextThin T root)

theorem tableThin_eq (T : ThinNetwork) (root : Nat) :
    tableThin T root=table (thick T) root := by rw [tableThin,nextThin_eq]; rfl

def resultThin (T : ThinNetwork) (root : Nat) (ls : Table) : List Trip :=
  ((List.range T.ports.size).filterMap fun j=>
    (lookup ls T.ports[j]!).map fun a=>⟨root,some j,a.cost⟩)++
  ((lookup ls (wn T)).map (fun a=>⟨root,none,a.cost⟩)).toList

theorem resultThin_eq (T : ThinNetwork) (root : Nat) (ls : Table) :
    resultThin T root ls=result (thick T) root ls := rfl

def zoneThin (T : ThinNetwork) (group : List Nat) (p : Nat) : Bool :=
  let lo := (group.foldl min 32)/8
  let hi := (group.foldl max 0)/8
  let x := T.atlas.points[p]!
  if hi-lo>1 then false else
  (if lo=0 then true else ((forward seamList[lo-1]! x).sub margin).positive) &&
  (if hi≥3 then true else ((HyperbolicBugma.Physical.dot seamList[hi]! x).sub margin).positive)

theorem zoneThin_eq (T : ThinNetwork) (group : List Nat) (p : Nat) :
    zoneThin T group p=zoneOK (thick T) group p := rfl

def rootWindowThinAt (T : ThinNetwork) (root : Nat) (group : List Nat) (ls : Table) (u : Nat) : Bool :=
  if !(present ls u) then true
  else if u==wn T then group.contains 5
  else
    let p:=if u==sp T then T.ports[root]!/4 else u/4
    let code:=if u==sp T then T.ports[root]! else u
    if u != sp T && T.cut[p]!.isSome then
      match T.ports.toList.findIdx? (fun x=>x==code) with
      | none=>false
      | some j=>group.contains (j/2)
    else zoneThin T group p && (queries T.atlas code).all (windowQuery group)

theorem rootWindowThinAt_eq (T : ThinNetwork) (root : Nat) (group : List Nat) (ls : Table) (u : Nat) :
    rootWindowThinAt T root group ls u=rootWindowAt (thick T) root group ls u := rfl

def rootWindowThinOK (T : ThinNetwork) (root : Nat) (ls : Table) : Bool :=
  match ownerGroup root with
  | none=>false
  | some gi=>check ls (sp T) (nextThin T root) && (ls.size==sp T+2) &&
    (List.range ls.size).all (rootWindowThinAt T root groups[gi]! ls)

theorem rootWindowThinOK_eq (T : ThinNetwork) (root : Nat) (ls : Table) :
    rootWindowThinOK T root ls=rootWindowOK (thick T) root ls := by
  unfold rootWindowThinOK rootWindowOK
  rw [nextThin_eq]
  cases ownerGroup root with
  | none=>rfl
  | some gi=>simp only [rootWindowThinAt_eq]; rfl

def checkReferenceThin (T : ThinNetwork) : Bool :=
  (List.range 64).all fun root=>
    let ls:=tableThin T root
    rootWindowThinOK T root ls &&
    sameTrip (resultThin T root ls) (expected.filter (fun t=>t.src==root))

theorem checkReferenceThin_eq (T : ThinNetwork) :
    checkReferenceThin T=checkReference (thick T) := by
  unfold checkReferenceThin checkReference
  simp only [tableThin_eq,rootWindowThinOK_eq,resultThin_eq]

def periodicThinReferenceChecked : Bool :=
  match buildThin (periodicAtlas 4) with | none=>false | some T=>checkReferenceThin T

theorem periodicThinReference_eq :
    periodicThinReferenceChecked=periodicReferenceChecked := by
  unfold periodicThinReferenceChecked periodicReferenceChecked periodicReference
  rw [buildNetwork_thin]
  cases h : buildThin (periodicAtlas 4) with
  | none=>rfl
  | some T=>exact checkReferenceThin_eq T

end HyperbolicBugma.GlobalTransport.Thin
