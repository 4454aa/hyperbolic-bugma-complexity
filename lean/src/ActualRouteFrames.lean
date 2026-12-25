import FermiEdges
import FrameUniqueness

namespace HyperbolicBugma.ActualRouteFrames
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.CoefficientBound HyperbolicBugma.AllCenters HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse
open HyperbolicBugma.FermiEdges HyperbolicBugma.FermiNearestRoute HyperbolicBugma.LorentzCone
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization

def frameValid (F : Frame) : Prop :=
  gramValid F=true ∧ det F=Phi.one ∧ F.c0.k.positive=true

theorem next_frame_exists (F : Frame) (hg : gramValid F=true) {v : Vec}
    (he : originalEdge F.c0 v) :
    ∃ d : Fin 4,(nextFrame F d.val).c0=v := by
  obtain ⟨_,_,hvn,hvp,hd⟩:=originalEdge_data he
  let w := inverseShift F v
  have hw : dot w w=Phi.one := by unfold w; rwa [inverse_preserves_dot F hg]
  have hk : w.k=phi := hd
  obtain ⟨d,hdir⟩:=origin_neighbors_complete hw hk
  refine ⟨d,?_⟩
  have hh := inverseShift_right F v hg
  change shift F w=v at hh
  rw [←hdir] at hh
  change shift F (shift unitFrame (moveVec d.val unitK))=v at hh
  rw [shift_unit] at hh
  exact hh

def directionTo (F : Frame) (v : Vec) : Option (Fin 4) :=
  (List.finRange 4).find? (fun d=>(nextFrame F d.val).c0==v)

theorem directionTo_exists (F : Frame) (hg : gramValid F=true) {v : Vec}
    (he : originalEdge F.c0 v) :
    ∃ d : Fin 4,directionTo F v=some d ∧ (nextFrame F d.val).c0=v := by
  obtain ⟨d,hd⟩ := next_frame_exists F hg he
  have hsome : (directionTo F v).isSome=true := by
    unfold directionTo
    apply List.find?_isSome.mpr
    have hh : ∀ d : Fin 4,d∈List.finRange 4 := by decide
    exact ⟨d,hh d,beq_iff_eq.mpr hd⟩
  cases h:(directionTo F v) with
  | none=>simp [h] at hsome
  | some q=>
    have hh := List.find?_some (p:=fun d : Fin 4=>(nextFrame F d.val).c0==v) h
    exact ⟨q,rfl,beq_iff_eq.mp hh⟩

/-- Executable oriented frame reconstruction, using four exact
    neighbor addresses at each successive original route cell. -/
def framesFrom (F : Frame) : List Vec→Option (List Frame)
  | []=>some [F]
  | v::vs=>do
    let d ← directionTo F v
    let tail ← framesFrom (nextFrame F d.val) vs
    pure (F::tail)

theorem route_head {A : Type} {E : A→A→Prop} {a b : A} {xs : List A} (h : Route E a b xs) :
    xs.head?=some a := by cases h <;> rfl

theorem next_frame_valid {F : Frame} (hf : frameValid F) {v : Vec} (he : originalEdge F.c0 v)
    {d : Fin 4} (hd : (nextFrame F d.val).c0=v) :
    frameValid (nextFrame F d.val) := by
  obtain ⟨_,_,_,hvp,_⟩:=originalEdge_data he
  exact ⟨nextFrame_gram F d hf.1,nextFrame_det F d hf.2.1,by rw [hd]; exact hvp⟩

theorem reconstruct_route {u v : Vec} {xs : List Vec} (hr : Route originalEdge u v xs)
    (F : Frame) (hF : frameValid F) (hc : F.c0=u) :
    ∃ fs,framesFrom F xs.tail=some fs ∧ fs.map Frame.c0=xs ∧
      ∀ G∈fs,frameValid G := by
  induction hr generalizing F with
  | single a=>
    refine ⟨[F],rfl,by simp [hc],?_⟩
    intro G hG
    simp at hG
    simpa [hG] using hF
  | @cons a b c ys he r ih=>
    have he' : originalEdge F.c0 b := by rwa [hc]
    obtain ⟨d,hdir,hnext⟩ := directionTo_exists F hF.1 he'
    let G := nextFrame F d.val
    have hG := next_frame_valid hF he' hnext
    obtain ⟨gs,hgs,hmap,hvalid⟩:=ih G hG hnext
    have hhead:=route_head r
    cases ys with
    | nil=>simp at hhead
    | cons z zs=>
      simp at hhead
      subst z
      refine ⟨F::gs,?_,?_,?_⟩
      · change framesFrom F (b::zs)=some (F::gs)
        change framesFrom (nextFrame F d.val) zs=some gs at hgs
        simp [framesFrom,hdir,hgs]
      · simp only [List.map_cons,hc,hmap]
      · intro H hH
        rcases List.mem_cons.mp hH with rfl|hH
        · exact hF
        · exact hvalid H hH

/-- Raw room closure, intentionally preserving frame transport records.
    It enumerates all words of length at most r. Duplicate centers can
    be canonicalized later without losing their oriented records. -/
def roomWords : Nat→List (List (Fin 4))
  | 0=>[[]]
  | n+1=>[]::(List.finRange 4).flatMap (fun d=>(roomWords n).map (List.cons d))

def roomFrames (F : Frame) (n : Nat) : List Frame := (roomWords n).map (follow F)

theorem roomWords_mem {n : Nat} {ds : List (Fin 4)} (h : ds.length≤n) :
    ds∈roomWords n := by
  induction n generalizing ds with
  | zero=>
    have he : ds=[] := by simpa using h
    subst ds
    simp [roomWords]
  | succ n ih=>
    cases ds with
    | nil=>simp [roomWords]
    | cons d ds=>
      simp only [roomWords,List.mem_cons]
      right
      apply List.mem_flatMap.mpr
      have hd : ∀ d : Fin 4,d∈List.finRange 4 := by decide
      refine ⟨d,hd d,?_⟩
      apply List.mem_map.mpr
      exact ⟨ds,ih (by simp at h; omega),rfl⟩

theorem roomFrames_mem (F : Frame) {n : Nat} {ds : List (Fin 4)} (h : ds.length≤n) :
    follow F ds∈roomFrames F n := by
  exact List.mem_map.mpr ⟨ds,roomWords_mem h,rfl⟩

theorem room3_raw_size (F : Frame) : (roomFrames F 3).length=85 := by
  unfold roomFrames
  rw [List.length_map]
  decide

def roomClosure3 (fs : List Frame) : List Frame := fs.flatMap (fun F=>roomFrames F 3)

theorem roomClosure3_size (fs : List Frame) : (roomClosure3 fs).length=85*fs.length := by
  induction fs with
  | nil=>rfl
  | cons F fs ih=>
    unfold roomClosure3 at *
    rw [List.flatMap_cons,List.length_append,room3_raw_size,ih]
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem roomClosure3_contains {F : Frame} {fs : List Frame} (hF : F∈fs)
    {ds : List (Fin 4)} (h : ds.length≤3) :
    follow F ds∈roomClosure3 fs := by
  exact List.mem_flatMap.mpr ⟨F,hF,roomFrames_mem F h⟩

end HyperbolicBugma.ActualRouteFrames
