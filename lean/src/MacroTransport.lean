import Timer
import Segments
namespace HyperbolicBugma.MacroTransport
open HyperbolicBugma HyperbolicBugma.Segments

def q10 : Lock := ⟨true,false⟩
def q01 : Lock := ⟨false,true⟩

structure Node where
  p : Nat -- parent ports 0..7, child exterior ports 8 and 9
  u : Lock
  v : Lock
  right : Bool
  deriving DecidableEq, Repr

instance : Inhabited Node := ⟨⟨1,q10,q01,false⟩⟩
def start : Node := ⟨1,q10,q01,false⟩
def finish : Node := ⟨5,q01,q10,false⟩

def decodePort : Nat→Port
  | 0=>.c0 | 1=>.t0 | 2=>.c1 | _=>.t1

def encodePort : Port→Nat
  | .c0=>0 | .t0=>1 | .c1=>2 | .t1=>3

def parentCross (a : Node) : Option (Node×Nat) := do
  if a.p≥8 then none else
  let (p,q) ← (if a.p<4 then a.u else a.v).cross (decodePort (a.p%4))
  let b := if a.p<4 then {a with p:=encodePort p,u:=q}
    else {a with p:=4+encodePort p,v:=q}
  return (b,if a.p%2==0 then 94 else 98)

def sym (q : Nat×Nat×Nat) : List (Nat×Nat×Nat) :=
  [q,(q.2.1,q.1,q.2.2)]

def wires (bottom : Bool) : List (Nat×Nat×Nat) :=
  let fixed := [(2,6,1454)]
  let inner := [(3,7,18),(3,8,19),(7,8,19),(0,4,1820),(0,9,9247),(4,9,9243)]
  let base := [(0,3,786),(0,4,1576),(0,7,784),(3,4,800),(3,7,18),(4,7,804)]
  (fixed++if bottom then base else inner).flatMap sym

structure Edge where
  dst : Node
  fixed : Nat
  calls : Nat
  deriving DecidableEq, Repr

def next (bottom : Bool) (a : Node) : List Edge :=
  ((wires bottom).filterMap fun (p,q,c)=>if a.p==p then some ⟨{a with p:=q},c,0⟩ else none) ++
  ((parentCross a).map (fun (b,c)=>⟨b,c,0⟩)).toList ++
  (if bottom then [] else if a.p==8 && !a.right then [⟨{a with p:=9,right:=true},0,1⟩]
    else if a.p==9 && a.right then [⟨{a with p:=8,right:=false},0,1⟩] else [])

def edge (bottom : Bool) (c : Nat) (a b : Node) (k : Nat) : Prop :=
  ∃ e∈next bottom a, e.dst=b ∧ k=e.fixed+e.calls*c

structure Label where
  node : Node
  fixed : Nat
  calls : Nat
  deriving DecidableEq, Repr

def lookup (xs : List Label) (a : Node) : Option Label :=
  xs.find? (fun x=>x.node==a)

def checkLabel (bottom : Bool) (xs : List Label) (a : Label) : Bool :=
  (if a.node.p==1 then a.node==start else true) &&
  (if a.node.p==5 then a.node==finish else true) &&
  (next bottom a.node).all (fun e=>match lookup xs e.dst with
    | none=>false
    | some b=>decide (b.fixed≤a.fixed+e.fixed ∧ b.calls≤a.calls+e.calls))

def check (bottom : Bool) (xs : List Label) : Bool :=
  xs.all (checkLabel bottom xs) &&
  decide (lookup xs start=some ⟨start,0,0⟩)

theorem lookup_mem {xs : List Label} {a : Node} {l : Label} (h : lookup xs a=some l) :
    l∈xs ∧ l.node=a := by
  induction xs with
  | nil => simp [lookup] at h
  | cons x xs ih =>
    by_cases he : x.node=a
    · simp [lookup,he] at h
      subst l
      exact ⟨by simp,he⟩
    · have hh : lookup xs a=some l := by simpa [lookup,he] using h
      exact ⟨by simp [(ih hh).1],(ih hh).2⟩

theorem label_checked {bottom : Bool} {xs : List Label} (h : check bottom xs=true)
    {a : Node} {l : Label} (hl : lookup xs a=some l) : checkLabel bottom xs l=true := by
  have hm := (lookup_mem hl).1
  simp only [check,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1 l hm

theorem bound_step {bottom : Bool} {xs : List Label} (h : check bottom xs=true)
    {c : Nat} {a b : Node} {k : Nat} {l : Label} (hl : lookup xs a=some l)
    (he : edge bottom c a b k) :
    ∃ m, lookup xs b=some m ∧ m.fixed+m.calls*c≤l.fixed+l.calls*c+k := by
  obtain ⟨e,hem,rfl,rfl⟩ := he
  have hp := label_checked h hl
  have hnode := (lookup_mem hl).2
  simp only [checkLabel,Bool.and_eq_true,hnode] at hp
  have hy := List.all_eq_true.mp hp.2 e hem
  cases hh : lookup xs e.dst with
  | none => simp [hh] at hy
  | some m =>
    have hineq : m.fixed≤l.fixed+e.fixed ∧ m.calls≤l.calls+e.calls := by simpa [hh] using hy
    have hmul := Nat.mul_le_mul_right c hineq.2
    rw [Nat.add_mul] at hmul
    exact ⟨m,rfl,by omega⟩

theorem walk_bound {bottom : Bool} {xs : List Label} (hc : check bottom xs=true)
    {c : Nat} {a b : Node} {k : Nat} {l : Label} (hl : lookup xs a=some l)
    (w : WPath (edge bottom c) a b k) :
    ∃ m, lookup xs b=some m ∧ m.fixed+m.calls*c≤l.fixed+l.calls*c+k := by
  induction w generalizing l with
  | nil => exact ⟨l,hl,by omega⟩
  | cons he _ ih =>
    obtain ⟨m,hm,hval⟩ := bound_step hc hl he
    obtain ⟨d,hd,hval'⟩ := ih hm
    exact ⟨d,hd,by omega⟩

theorem root_bound {bottom : Bool} {xs : List Label} (hc : check bottom xs=true)
    {c : Nat} {b : Node} {k : Nat} (w : WPath (edge bottom c) start b k) :
    ∃ m,lookup xs b=some m ∧ m.fixed+m.calls*c≤k := by
  have hl : lookup xs start=some ⟨start,0,0⟩ := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact hc.2
  simpa using walk_bound hc hl w

theorem endpoint_unique {bottom : Bool} {xs : List Label} (hc : check bottom xs=true)
    {c : Nat} {b : Node} {k : Nat} (w : WPath (edge bottom c) start b k) :
    (b.p=1→b=start) ∧ (b.p=5→b=finish) := by
  obtain ⟨m,hm,_⟩ := root_bound hc w
  have hd := label_checked hc hm
  have hnode := (lookup_mem hm).2
  simp only [checkLabel,Bool.and_eq_true,hnode] at hd
  constructor
  · intro h; simpa [h] using hd.1.1
  · intro h; simpa [h] using hd.1.2

def bottomLabels : List Label := [
  ⟨⟨0,⟨false,true⟩,⟨true,true⟩,false⟩,2540,0⟩,
  ⟨⟨0,⟨true,true⟩,⟨false,true⟩,false⟩,884,0⟩,
  ⟨⟨1,⟨true,false⟩,⟨false,true⟩,false⟩,0,0⟩,
  ⟨⟨2,⟨true,true⟩,⟨true,true⟩,false⟩,2446,0⟩,
  ⟨⟨3,⟨false,true⟩,⟨true,true⟩,false⟩,3326,0⟩,
  ⟨⟨3,⟨true,true⟩,⟨false,true⟩,false⟩,98,0⟩,
  ⟨⟨4,⟨false,true⟩,⟨true,true⟩,false⟩,4116,0⟩,
  ⟨⟨4,⟨true,true⟩,⟨false,true⟩,false⟩,898,0⟩,
  ⟨⟨5,⟨false,true⟩,⟨true,false⟩,false⟩,3422,0⟩,
  ⟨⟨6,⟨true,true⟩,⟨true,true⟩,false⟩,992,0⟩,
  ⟨⟨7,⟨false,true⟩,⟨true,true⟩,false⟩,3324,0⟩,
  ⟨⟨7,⟨true,true⟩,⟨false,true⟩,false⟩,116,0⟩,
]
def parentLabels : List Label := [
  ⟨⟨0,⟨false,true⟩,⟨true,true⟩,true⟩,11002,1⟩,
  ⟨⟨0,⟨true,true⟩,⟨false,true⟩,true⟩,9364,1⟩,
  ⟨⟨1,⟨true,false⟩,⟨false,true⟩,false⟩,0,0⟩,
  ⟨⟨2,⟨true,true⟩,⟨true,true⟩,true⟩,10908,1⟩,
  ⟨⟨3,⟨false,true⟩,⟨true,true⟩,false⟩,20268,2⟩,
  ⟨⟨3,⟨true,true⟩,⟨false,true⟩,false⟩,98,0⟩,
  ⟨⟨4,⟨false,true⟩,⟨true,true⟩,true⟩,12822,1⟩,
  ⟨⟨4,⟨true,true⟩,⟨false,true⟩,true⟩,9360,1⟩,
  ⟨⟨5,⟨false,true⟩,⟨true,false⟩,false⟩,20366,2⟩,
  ⟨⟨6,⟨true,true⟩,⟨true,true⟩,true⟩,9454,1⟩,
  ⟨⟨7,⟨false,true⟩,⟨true,true⟩,false⟩,20268,2⟩,
  ⟨⟨7,⟨true,true⟩,⟨false,true⟩,false⟩,116,0⟩,
  ⟨⟨8,⟨false,true⟩,⟨true,true⟩,false⟩,20249,2⟩,
  ⟨⟨8,⟨true,true⟩,⟨false,true⟩,false⟩,117,0⟩,
  ⟨⟨9,⟨false,true⟩,⟨true,true⟩,true⟩,20249,1⟩,
  ⟨⟨9,⟨true,true⟩,⟨false,true⟩,true⟩,117,1⟩,
]
theorem bottom_cert : check true bottomLabels=true := by native_decide
theorem parent_cert : check false parentLabels=true := by native_decide
theorem bottom_target : lookup bottomLabels finish=some ⟨finish,3422,0⟩ := by native_decide
theorem parent_target : lookup parentLabels finish=some ⟨finish,20366,2⟩ := by native_decide

theorem bottom_lower {k c : Nat} (w : WPath (edge true c) start finish k) : 3422≤k := by
  obtain ⟨m,hm,hval⟩ := root_bound bottom_cert w
  rw [bottom_target] at hm
  cases hm
  simpa using hval

theorem parent_lower {k c : Nat} (w : WPath (edge false c) start finish k) : 20366+2*c≤k := by
  obtain ⟨m,hm,hval⟩ := root_bound parent_cert w
  rw [parent_target] at hm
  cases hm
  exact hval

def bottomRoute : List Node := [
  start,⟨3,⟨true,true⟩,q01,false⟩,⟨4,⟨true,true⟩,q01,false⟩,
  ⟨6,⟨true,true⟩,⟨true,true⟩,false⟩,⟨2,⟨true,true⟩,⟨true,true⟩,false⟩,
  ⟨0,q01,⟨true,true⟩,false⟩,⟨7,q01,⟨true,true⟩,false⟩,finish]

def parentRoute : List Node := [
  start,⟨3,⟨true,true⟩,q01,false⟩,⟨8,⟨true,true⟩,q01,false⟩,
  ⟨9,⟨true,true⟩,q01,true⟩,⟨4,⟨true,true⟩,q01,true⟩,
  ⟨6,⟨true,true⟩,⟨true,true⟩,true⟩,⟨2,⟨true,true⟩,⟨true,true⟩,true⟩,
  ⟨0,q01,⟨true,true⟩,true⟩,⟨9,q01,⟨true,true⟩,true⟩,
  ⟨8,q01,⟨true,true⟩,false⟩,⟨7,q01,⟨true,true⟩,false⟩,finish]

def routeEdges (bottom : Bool) : List Node→List Edge
  | a::b::xs => ((next bottom a).filter (fun e=>e.dst==b)) ++ routeEdges bottom (b::xs)
  | _ => []

def checkRoute (bottom : Bool) (a : Node) : List Edge→Bool
  | []=> a==finish
  | e::es=>(next bottom a).contains e && checkRoute bottom e.dst es

theorem route_path {bottom : Bool} {a : Node} {es : List Edge}
    (h : checkRoute bottom a es=true) (c : Nat) :
    WPath (edge bottom c) a finish ((es.map (fun e=>e.fixed+e.calls*c)).sum) := by
  induction es generalizing a with
  | nil =>
    simp [checkRoute] at h
    subst a
    exact WPath.nil _
  | cons e es ih =>
    simp only [checkRoute,Bool.and_eq_true,List.contains_iff_mem] at h
    exact WPath.cons ⟨e,h.1,rfl,rfl⟩ (ih h.2)

theorem bottom_route_check : checkRoute true start (routeEdges true bottomRoute)=true := by native_decide
theorem parent_route_check : checkRoute false start (routeEdges false parentRoute)=true := by native_decide

theorem bottom_witness (c : Nat) : WPath (edge true c) start finish 3422 := by
  have h := route_path bottom_route_check c
  simpa [routeEdges,bottomRoute,next,parentCross,wires,sym,start,finish,decodePort,encodePort,q10,q01,Lock.cross] using h

theorem parent_witness (c : Nat) : WPath (edge false c) start finish (20366+2*c) := by
  have h := route_path parent_route_check c
  have he : ((routeEdges false parentRoute).map (fun e=>e.fixed+e.calls*c)).sum=20366+2*c := by
    change 98+0*c+(19+0*c+(0+1*c+(9243+0*c+(94+0*c+(1454+0*c+(94+0*c+(9247+0*c+(0+1*c+(19+0*c+(98+0*c+0))))))))))=_
    omega
  simpa only [he] using h


def allLocks : List Lock := [⟨false,false⟩,q01,q10,⟨true,true⟩]
def allNodes : List Node := (List.range 10).flatMap fun p=>
  allLocks.flatMap fun u=>allLocks.flatMap fun v=>[⟨p,u,v,false⟩,⟨p,u,v,true⟩]

theorem allLocks_mem (a : Lock) : a∈allLocks := by
  rcases a with ⟨b,t⟩
  cases b <;> cases t <;> decide

theorem allNodes_mem {a : Node} (h : a.p<10) : a∈allNodes := by
  rcases a with ⟨p,u,v,r⟩
  have hp : p∈List.range 10 := List.mem_range.mpr h
  simp only [allNodes,List.mem_flatMap]
  refine ⟨p,hp,u,allLocks_mem u,v,allLocks_mem v,?_⟩
  cases r <;> simp

def reversible (bottom : Bool) : Bool :=
  allNodes.all fun a=>(next bottom a).all fun e=>
    e.dst.p<10 && (next bottom e.dst).contains ⟨a,e.fixed,e.calls⟩

theorem rev_checked (bottom : Bool) : reversible bottom=true := by
  cases bottom <;> native_decide

theorem reverse_edge {bottom : Bool} {c : Nat} {a b : Node} {k : Nat}
    (hp : a.p<10) (h : edge bottom c a b k) : b.p<10 ∧ edge bottom c b a k := by
  obtain ⟨e,he,rfl,rfl⟩ := h
  have h' := List.all_eq_true.mp (rev_checked bottom) a (allNodes_mem hp)
  have h'' := List.all_eq_true.mp h' e he
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h''
  exact ⟨h''.1,⟨⟨a,e.fixed,e.calls⟩,h''.2,rfl,rfl⟩⟩

theorem reverse_walk {bottom : Bool} {c : Nat} {a b : Node} {k : Nat}
    (hp : a.p<10) (w : WPath (edge bottom c) a b k) :
    b.p<10 ∧ WPath (edge bottom c) b a k := by
  induction w with
  | nil => exact ⟨hp,WPath.nil _⟩
  | cons he _ ih =>
    obtain ⟨hq,hr⟩ := reverse_edge hp he
    obtain ⟨hb,hw⟩ := ih hq
    have hsingle := WPath.cons hr (WPath.nil _)
    exact ⟨hb,by simpa [Nat.add_comm] using wpath_append hw hsingle⟩

theorem from_either_unique {bottom : Bool} {c : Nat} {a b : Node} {k : Nat}
    (ha : a=start ∨ a=finish) (w : WPath (edge bottom c) a b k) :
    b.p<10 ∧ (b.p=1→b=start) ∧ (b.p=5→b=finish) := by
  have hp : a.p<10 := by rcases ha with rfl|rfl <;> decide
  have hb := (reverse_walk hp w).1
  have hproof : ∃ k', WPath (edge bottom c) start b k' := by
    rcases ha with rfl|rfl
    · exact ⟨k,w⟩
    · cases bottom with
      | false => exact ⟨_,wpath_append (parent_witness c) w⟩
      | true => exact ⟨_,wpath_append (bottom_witness c) w⟩
  obtain ⟨k',hw⟩ := hproof
  exact ⟨hb,by cases bottom with
    | true => exact endpoint_unique bottom_cert hw
    | false => exact endpoint_unique parent_cert hw⟩

end HyperbolicBugma.MacroTransport

