import StripLayout
import MetricDiscretization
import AnnulusListPrimitives
import FiniteRouteList
import ActualChartRoutes
namespace HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.StripLayout HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.AnnulusStageList (splice splice_route)
open HyperbolicBugma.FiniteRouteList HyperbolicBugma.ActualChartRoutes

abbrev Point := Nat×Nat

def GridEdge (p q : Point) : Prop :=
  (q.1=p.1+1∧q.2=p.2)∨(p.1=q.1+1∧p.2=q.2)∨
  (q.1=p.1∧q.2=p.2+1)∨(p.1=q.1∧p.2=q.2+1)

instance (p q : Point) : Decidable (GridEdge p q) := inferInstanceAs (Decidable
  ((q.1=p.1+1∧q.2=p.2)∨(p.1=q.1+1∧p.2=q.2)∨(q.1=p.1∧q.2=p.2+1)∨(p.1=q.1∧p.2=q.2+1)))

theorem grid_edge_symm {p q : Point} (h : GridEdge p q) : GridEdge q p := by
  rcases h with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

def translateBlock (k : Nat) (p : Point) : Point := (6*k+p.1,p.2)

theorem translate_edge (k : Nat) {p q : Point} (h : GridEdge p q) :
    GridEdge (translateBlock k p) (translateBlock k q) := by
  rcases h with h|h|h|h
  · exact Or.inl ⟨by simp [translateBlock]; omega,h.2⟩
  · exact Or.inr (Or.inl ⟨by simp [translateBlock]; omega,h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by simp [translateBlock]; omega,h.2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by simp [translateBlock]; omega,h.2⟩))

theorem finite_stem_route : ∀ s : Fin 4,Route GridEdge (2,2) (offset s,3) (localStem s) := by
  intro s
  have hs : s=0∨s=1∨s=2∨s=3 := by
    have h:s.val=0∨s.val=1∨s.val=2∨s.val=3 := by omega
    rcases h with h|h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  rcases hs with rfl|rfl|rfl|rfl
  · change Route GridEdge (2, 2) (2, 3) [(2, 2),(2, 3)]
    exact Route.cons (by decide) (Route.single _)
  · change Route GridEdge (2, 2) (4, 3) [(2, 2),(3, 2),(4, 2),(4, 3)]
    exact Route.cons (by decide) (Route.cons (by decide) (Route.cons (by decide) (Route.single _)))
  · change Route GridEdge (2, 2) (5, 3) [(2, 2),(2, 1),(2, 0),(3, 0),(4, 0),(5, 0),(5, 1),(5, 2),(5, 3)]
    exact Route.cons (by decide) (Route.cons (by decide) (Route.cons (by decide) (Route.cons (by decide) (Route.cons (by decide) (Route.cons (by decide) (Route.cons (by decide) (Route.cons (by decide) (Route.single _))))))))
  · change Route GridEdge (2, 2) (0, 3) [(2, 2),(1, 2),(0, 2),(0, 3)]
    exact Route.cons (by decide) (Route.cons (by decide) (Route.cons (by decide) (Route.single _)))

def center (p : Port) : Point := (6*p.block+2,2)

theorem stem_route (p : Port) : Route GridEdge (center p) (x p,3) (stem p) := by
  have h:=finite_stem_route p.side
  change Route GridEdge (translateBlock p.block (2,2)) (translateBlock p.block (offset p.side,3)) ((localStem p.side).map (translateBlock p.block))
  exact route_map h (translateBlock p.block) (fun _ _ _ _ he=>translate_edge p.block he)

def vertical (i j n : Nat) : List Point := steps (fun r=>(i,r)) n j
def horizontal (i j n : Nat) : List Point := steps (fun r=>(r,j)) n i

theorem vertical_route_macro (i j n : Nat) : Route GridEdge (i,j) (i,j+n) (vertical i j n) :=
  steps_route (E:=GridEdge) (fun r=>(i,r)) n j (fun t _ _=>Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))

theorem horizontal_route_macro (i j n : Nat) : Route GridEdge (i,j) (i+n,j) (horizontal i j n) :=
  steps_route (E:=GridEdge) (fun r=>(r,j)) n i (fun t _ _=>Or.inl ⟨rfl,rfl⟩)

theorem reverse_route_macro {a b : Point} {xs : List Point} (h : Route GridEdge a b xs) :
    Route GridEdge b a xs.reverse := by
  induction h with
  | single a=>exact Route.single a
  | @cons a c b xs he hr ih=>
    have hTail:=Route.cons (grid_edge_symm he) (Route.single a)
    have hSplice := (splice_route ih hTail).1
    have hs (zz : List Point) : splice (zz++[c]) [c,a]=zz++[c,a] := by
      induction zz with
      | nil=>rfl
      | cons d zz ih=>
        cases zz with
        | nil=>rfl
        | cons e zz=>simp only [List.cons_append,splice] at ih ⊢; rw [ih]
    have hhead : ∃ tail,xs=c::tail := by cases hr <;> exact ⟨_,rfl⟩
    obtain ⟨tail,rfl⟩:=hhead
    rw [List.reverse_cons,hs] at hSplice
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hSplice

def wirePath {b : Nat} (w : Wire b) : List Point :=
  splice (splice (splice (splice (stem w.lo) (vertical (x w.lo) 3 (row w-3)))
    (horizontal (x w.lo) (row w) (x w.hi-x w.lo)))
    (vertical (x w.hi) 3 (row w-3)).reverse) (stem w.hi).reverse

theorem wire_route {b : Nat} (w : Wire b) :
    Route GridEdge (center w.lo) (center w.hi) (wirePath w) := by
  have hrow := (row_bounds w).1
  have h1:=stem_route w.lo
  have h2:=vertical_route_macro (x w.lo) 3 (row w-3)
  rw [show 3+(row w-3)=row w by omega] at h2
  have h3:=horizontal_route_macro (x w.lo) (row w) (x w.hi-x w.lo)
  rw [show x w.lo+(x w.hi-x w.lo)=x w.hi by have :=w.ordered; omega] at h3
  have h4:=vertical_route_macro (x w.hi) 3 (row w-3)
  rw [show 3+(row w-3)=row w by omega] at h4
  have h5:=stem_route w.hi
  exact (splice_route (splice_route (splice_route (splice_route h1 h2).1 h3).1 (reverse_route_macro h4)).1
    (reverse_route_macro h5)).1

end HyperbolicBugma.MacroWireRoute
