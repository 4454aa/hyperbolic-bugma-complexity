import PortPoses
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Periodic
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry

def cutArray (N : Nat) (pairs : List (Nat×Nat)) : Array (Option Nat) :=
  (pairs.zipIdx).foldl (fun xs (a,i)=>xs.set! (a.1/4) (some i)) (Array.replicate N none)
def baseArray (A : Atlas) (goal : Nat) :=
  (Array.range (4*A.rows.size)).map fun i=>moveChoices A goal (i/4) (i%4) (4*A.rows.size+1)

theorem buildNetwork_witness {A : Atlas} {T : Network} (h : buildNetwork A=some T) :
    ∃ ps go ht, (portCenters.zip portForwards).mapM (fun (a,b)=>posesOf A a b)=some ps ∧
      ps.length=32 ∧ A.index.get? goalCells[0]! = some go ∧ A.index.get? goalCells[1]! = some ht ∧
      T=⟨A,(ps.flatMap (fun (a,b)=>[a,b])).toArray,cutArray A.rows.size ps,(go,ht),baseArray A go⟩ := by
  unfold buildNetwork at h
  simp only [Std.HashMap.get?_eq_getElem?] at h
  cases hp : (portCenters.zip portForwards).mapM (fun (a,b)=>posesOf A a b) with
  | none=>simp [hp] at h
  | some ps=>
    simp only [hp,bind,Option.bind] at h
    by_cases he : ps.length=32
    · simp only [he,bne_self_eq_false,Bool.false_eq_true,if_false] at h
      cases hg : A.index[goalCells[0]!]? with
      | none=>simp only [hg,Option.bind,reduceCtorEq] at h
      | some go=>
        cases hh : A.index[goalCells[1]!]? with
        | none=>simp only [hg,hh,Option.bind,reduceCtorEq] at h
        | some ht=>
          have hh' : Network.mk A (ps.flatMap (fun (a,b)=>[a,b])).toArray (cutArray A.rows.size ps) (go,ht) (baseArray A go)=T := by
            simpa only [hg,hh,cutArray,baseArray,bind,Option.bind,Pure.pure,Option.some.injEq] using h
          exact ⟨ps,go,ht,rfl,he,hg,hh,hh'.symm⟩
    · simp [he,bind,Option.bind] at h

theorem mapM_members {α β : Type} {xs : List α} {f : α→Option β} {ys : List β}
    (h : xs.mapM f=some ys) (y : β) : y∈ys ↔ ∃ x∈xs,f x=some y := by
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
        rw [List.mem_cons,ih ht]
        constructor
        · intro h; rcases h with h|⟨a,ha,hf⟩
          · exact ⟨x,by simp,h ▸ hx⟩
          · exact ⟨a,by simp [ha],hf⟩
        · rintro ⟨a,ha,hfa⟩
          rcases List.mem_cons.mp ha with rfl|ha
          · rw [hx] at hfa
            exact Or.inl (Option.some.inj hfa).symm
          · exact Or.inr ⟨a,ha,hfa⟩

theorem posesOf_sound {fs : Array Frame} {x y : Vec} {a b : Nat}
    (h : posesOf (fromFrames fs) x y=some (a,b)) :
    ∃ i j, (fromFrames fs).index.get? x=some i ∧ i<fs.size ∧ fs[i]!.c0=x ∧ j<4 ∧
      (fromFrames fs).rows[i]!.adjacent[j]! = y ∧ a=4*i+j ∧ b=4*i+(j+2)%4 := by
  change ((fromFrames fs).index.get? x).bind (fun p => ((fromFrames fs).rows[p]!.adjacent.findIdx? (fun q=>q==y)).bind (fun h => some (4*p+h,4*p+(h+2)%4))) = some (a,b) at h
  simp only [Std.HashMap.get?_eq_getElem?] at h
  cases hi : (fromFrames fs).index[x]? with
  | none=>simp only [hi,Option.bind,reduceCtorEq] at h
  | some i=>
    have hidx:=indexed_center (fs:=fs) (x:=x) hi
    cases hj : (fromFrames fs).rows[i]!.adjacent.findIdx? (fun q=>q==y) with
    | none=>simp only [hi,hj,Option.bind,reduceCtorEq] at h
    | some j=>
      obtain ⟨hj',hpred,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
      have hj4 : j<4 := by rwa [row_adj_len fs i hidx.1] at hj'
      have he : (fromFrames fs).rows[i]!.adjacent[j]! = y := by
        rw [getElem!_pos (fromFrames fs).rows[i]!.adjacent j hj']; exact beq_iff_eq.mp hpred
      have hab : (4*i+j,4*i+(j+2)%4)=(a,b) := by simpa only [hi,hj,Option.bind,Option.some.injEq] using h
      exact ⟨i,j,hi,hidx.1,hidx.2.1,hj4,he,congrArg Prod.fst hab.symm,congrArg Prod.snd hab.symm⟩

theorem cut_fold_size (xs : List ((Nat×Nat)×Nat)) (arr : Array (Option Nat)) :
    (xs.foldl (fun a (v,i)=>a.set! (v.1/4) (some i)) arr).size=arr.size := by
  induction xs generalizing arr with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨v,i⟩
    rw [List.foldl_cons,ih]
    simp [Array.set!_eq_setIfInBounds]

theorem cut_fold_present (xs : List ((Nat×Nat)×Nat)) (arr : Array (Option Nat)) (p : Nat) (hp : p<arr.size) :
    (xs.foldl (fun a (v,i)=>a.set! (v.1/4) (some i)) arr)[p]!.isSome=true ↔
      arr[p]!.isSome=true ∨ ∃ a∈xs,a.1.1/4=p := by
  induction xs generalizing arr with
  | nil=>simp
  | cons x xs ih=>
    rcases x with ⟨v,i⟩
    rw [List.foldl_cons]
    have ha : p<(arr.set! (v.1/4) (some i)).size := by simpa [Array.set!_eq_setIfInBounds] using hp
    rw [ih _ ha]
    have he : (arr.set! (v.1/4) (some i))[p]! = if v.1/4=p then some i else arr[p]! := by
      rw [getElem!_pos (arr.set! (v.1/4) (some i)) p ha,getElem!_pos arr p hp]
      exact Array.getElem_setIfInBounds hp
    rw [he]
    by_cases hh : v.1/4=p
    · simp [hh]
    · simp [hh,List.mem_cons]

theorem cutArray_present (N : Nat) (ps : List (Nat×Nat)) {p : Nat} (hp : p<N) :
    (cutArray N ps)[p]!.isSome=true ↔ ∃ a∈ps,a.1/4=p := by
  unfold cutArray
  rw [cut_fold_present _ _ _ (by simpa using hp)]
  have h0 : (Array.replicate N (none : Option Nat))[p]!.isSome=false := by
    rw [getElem!_pos (Array.replicate N (none : Option Nat)) p (by simpa using hp),Array.getElem_replicate]; rfl
  simp only [h0,Bool.false_eq_true,false_or]
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a.1,List.fst_mem_of_mem_zipIdx ha,he⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨b,hb,hc⟩:=List.mem_map.mp (by simpa [List.zipIdx_map_fst] using ha : a∈ps.zipIdx.map Prod.fst)
    exact ⟨b,hb,by rw [hc,he]⟩

end HyperbolicBugma.GlobalTransport
