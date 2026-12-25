import GlobalGeometry
import PeriodicAlgebra
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.Game

theorem neighbors_shift (F H : Frame) :
    neighborsOf (compose F H)=(neighborsOf H).map (shift F) := by
  simp [neighborsOf,compose,shift_sub,shift_add,shift_scale]

theorem nextFrame_shift (F H : Frame) (d : Nat) :
    nextFrame (compose F H) d=compose F (nextFrame H d) := by
  simp [nextFrame,compose,shift_compose]

theorem frameOf_fastRow (fs : Array Frame) (ix : Index) (i : Nat) (F : Frame) :
    frameOf (fastRow fs ix i F)=F := by
  rcases F with ⟨a,b,c⟩
  rcases b with ⟨b0,b1,b2⟩
  rcases c with ⟨c0,c1,c2⟩
  rcases b0 with ⟨_,_⟩; rcases b1 with ⟨_,_⟩; rcases b2 with ⟨_,_⟩
  rcases c0 with ⟨_,_⟩; rcases c1 with ⟨_,_⟩; rcases c2 with ⟨_,_⟩
  simp [frameOf,fastRow,neighborsOf,Vec.sub,Vec.add,Vec.scale,Phi.mul,Phi.add,Phi.sub] <;> omega

theorem get_decomp {xs : List (Vec×Nat)} {ix : Index} {x : Vec} {i : Nat}
    (h : (xs.foldl (fun m (v,j)=>m.insert v j) ix).get? x=some i) :
    ix.get? x=some i ∨ (x,i)∈xs := by
  induction xs generalizing ix with
  | nil => exact Or.inl h
  | cons a xs ih =>
    rcases a with ⟨v,j⟩
    rw [List.foldl_cons] at h
    rcases ih h with h'|hm
    · simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at h' ⊢
      by_cases he : v=x
      · subst v
        simp at h'
        subst i
        exact Or.inr (by simp)
      · simp [he] at h'
        exact Or.inl h'
    · exact Or.inr (by simp [hm])

theorem index_sound {xs : Array Vec} {x : Vec} {i : Nat}
    (h : (indexOf xs).get? x=some i) : (x,i)∈xs.toList.zipIdx := by
  unfold indexOf at h
  rw [← Array.foldl_toList,Array.toList_zipIdx] at h
  rcases get_decomp h with h|h
  · simp [Std.HashMap.get?_eq_getElem?] at h
  · exact h

theorem fold_presence {xs : List (Vec×Nat)} {ix : Index} {x : Vec} :
    ((xs.foldl (fun m (v,j)=>m.insert v j) ix).get? x).isSome =
      ((ix.get? x).isSome || xs.any (fun p=>p.1==x)) := by
  induction xs generalizing ix with
  | nil => simp
  | cons a xs ih =>
    rcases a with ⟨v,j⟩
    rw [List.foldl_cons,ih]
    simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,List.any_cons]
    by_cases he : v=x
    · simp [he]
    · have hbeq : (v==x)=false := by simpa using he
      simp [he,hbeq]

theorem index_present {xs : Array Vec} {x : Vec} :
    ((indexOf xs).get? x).isSome=true ↔ x∈xs.toList := by
  unfold indexOf
  rw [← Array.foldl_toList,Array.toList_zipIdx,fold_presence]
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_emptyWithCapacity,Option.isSome_none,Bool.false_or]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q,hq,hqx⟩
    have hx : x∈(xs.toList.zipIdx).map Prod.fst := List.mem_map.mpr ⟨q,hq,beq_iff_eq.mp hqx⟩
    simpa [List.zipIdx_map_fst] using hx
  · intro hx
    have hm : x∈(xs.toList.zipIdx).map Prod.fst := by simpa [List.zipIdx_map_fst] using hx
    obtain ⟨q,hq,hqx⟩ := List.mem_map.mp hm
    exact ⟨q,hq,beq_iff_eq.mpr hqx⟩

/-- For an exact atlas, an address is available iff it belongs to the
explicit open list. This connects the finite membership proof to the
efficient hash-index implementation used by the actual row generator. -/
def fromFrames (fs : Array Frame) : Atlas :=
  let points := fs.map Frame.c0
  let index := indexOf points
  ⟨points,index,fs,fs.zipIdx.map (fun (f,i)=>fastRow fs index i f)⟩

theorem fromFrames_index (fs : Array Frame) (x : Vec) :
    ((fromFrames fs).index.get? x).isSome=true ↔ x∈fs.toList.map Frame.c0 := by
  change ((indexOf (fs.map Frame.c0)).get? x).isSome=true ↔ x∈fs.toList.map Frame.c0
  rw [index_present,Array.toList_map]


theorem baseTransform_shift (F H : Frame) (fs fs' : Array Frame) (ix ix' : Index)
    (i j d h : Nat) (x : Vec) :
    baseTransform (fastRow fs' ix' j (compose F H)) d h x=
      shift F (baseTransform (fastRow fs ix i H) d h x) := by
  simp [baseTransform,frameOf_fastRow,shift_compose]

theorem findIdx_shift (xs : List Vec) (x : Vec) :
    ((xs.map (shift frame)).findIdx? fun y=>y==shift frame x) =
      xs.findIdx? (fun y=>y==x) := by
  rw [List.findIdx?_map]
  congr 1
  funext y
  by_cases h : y=x
  · simp [Function.comp_def,h]
  · have h' : shift frame y≠shift frame x := fun hh=>h (shift_injective hh)
    have hb : (y==x)=false := by simpa using h
    have hb' : (shift frame y==shift frame x)=false := by simpa using h'
    simp [Function.comp_def,hb,hb']

def rowMatch (f : Nat→Nat) (a b : Row) : Prop :=
  b.center=shift frame a.center ∧ b.adjacent=a.adjacent.map (shift frame) ∧
  b.links=a.links.map (Option.map f) ∧ b.orient=a.orient

theorem fastRow_match {F : Frame} {fs ts : Array Frame} {ix jx : Index} {i j : Nat} {f : Nat→Nat}
    (hq : ∀ q∈neighborsOf F, jx.get? (shift frame q)=(ix.get? q).map f)
    (hh : ∀ q∈neighborsOf F,∀ k,ix.get? q=some k → ts[f k]! = compose frame fs[k]!) :
    rowMatch f (fastRow fs ix i F) (fastRow ts jx j (compose frame F)) := by
  have hl : (neighborsOf (compose frame F)).map (fun q=>jx.get? q) =
      ((neighborsOf F).map (fun q=>ix.get? q)).map (Option.map f) := by
    rw [neighbors_shift,List.map_map,List.map_map]
    apply List.map_congr_left
    exact fun q hm=>hq q hm
  refine ⟨rfl,neighbors_shift frame F,hl,?_⟩
  unfold fastRow
  simp only [hl]
  apply List.map_congr_left
  intro d hd
  have hdl : d<4 := List.mem_range.mp hd
  have hn : d<(neighborsOf F).length := by simpa [neighborsOf] using hdl
  have hmap : ((neighborsOf F).map (fun q=>ix.get? q))[d]! = ix.get? (neighborsOf F)[d]! := by
    simp [List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hn]
  have hmap' : (((neighborsOf F).map (fun q=>ix.get? q)).map (Option.map f))[d]! =
      (ix.get? (neighborsOf F)[d]!).map f := by
    simp [List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hn]
  rw [hmap,hmap']
  cases hk : ix.get? (neighborsOf F)[d]! with
  | none => rfl
  | some k =>
    have hm : (neighborsOf F)[d]!∈neighborsOf F := by
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hn]
      exact List.getElem_mem hn
    have hh' := hh _ hm k hk
    simp only [Option.map,hh',neighbors_shift]
    change (((((neighborsOf fs[k]!).map (shift frame)).findIdx? (fun v=>v==shift frame F.c0)).getD 0)+6-d)%4 = _
    rw [findIdx_shift]

end HyperbolicBugma.GlobalGeometry

