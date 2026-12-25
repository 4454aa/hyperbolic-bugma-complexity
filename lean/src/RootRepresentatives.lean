import GroupChartData
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic

structure RootRep where
  kind : WindowKind
  layer : Nat

/-- Interior ports 1 and 5 belong to the room on the previous side of
the cut, ports 2 and 6 to one slab, and the remaining ports to the room
on the next side. The bottom room uses its own checked reference. -/
def rootRep (n l k : Nat) : RootRep :=
  if l=0 then ⟨.first,0⟩
  else if l+1=n then ⟨.last,3⟩
  else if k=2∨k=6 then ⟨.single (l-1),1⟩
  else if k=1∨k=5 then
    if l=1 then ⟨.first,1⟩ else ⟨.middle (l-2),2⟩
  else if l+2=n then ⟨.last,2⟩ else ⟨.middle (l-1),1⟩

def repClass : WindowKind→List Nat
  | .first=>firstGroups
  | .middle _=>middleGroups
  | .single _=>singleGroups
  | .last=>lastGroups

def classOK (kind : WindowKind) (l k r : Nat) : Bool :=
  match ownerGroup (2*(8*l+k)+r) with
  | none=>false
  | some g=>(repClass kind).contains g

theorem classes_checked :
    (List.range 8).all (fun k=>(List.range 2).all (fun r=>
      classOK .first 0 k r && classOK .last 3 k r &&
      (if k==2||k==6 then classOK (.single 0) 1 k r else
       if k==1||k==5 then classOK .first 1 k r && classOK (.middle 0) 2 k r
       else classOK .last 2 k r && classOK (.middle 0) 1 k r)))=true := by native_decide

theorem rootRep_geometry {n l k : Nat} (hn : 3≤n) (hl : l<n) :
    (rootRep n l k).layer<4 ∧
    (rootRep n l k).kind.good n ∧
    (rootRep n l k).kind.allowedLayer (rootRep n l k).layer ∧
    (rootRep n l k).kind.layerImage n (rootRep n l k).layer=l := by
  unfold rootRep
  split
  · rename_i h; subst l; simp [WindowKind.good,WindowKind.allowedLayer,WindowKind.layerImage]
  · split
    · simp [WindowKind.good,WindowKind.allowedLayer,WindowKind.layerImage];omega
    · split
      · simp [WindowKind.good,WindowKind.allowedLayer,WindowKind.layerImage];omega
      · split
        · split
          · rename_i h; subst l;simp [WindowKind.good,WindowKind.allowedLayer,WindowKind.layerImage]
          · simp [WindowKind.good,WindowKind.allowedLayer,WindowKind.layerImage];omega
        · split <;> simp [WindowKind.good,WindowKind.allowedLayer,WindowKind.layerImage] <;> omega

theorem rootRep_class {n l k r : Nat} (hk : k<8) (hr : r<2) :
    classOK (rootRep n l k).kind (rootRep n l k).layer k r=true := by
  have ht:=List.all_eq_true.mp classes_checked k (List.mem_range.mpr hk)
  have hh:=List.all_eq_true.mp ht r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true] at hh
  unfold rootRep
  split
  · exact hh.1.1
  · split
    · exact hh.1.2
    · by_cases h26 : k=2∨k=6
      · have hb : (k==2||k==6)=true := by simpa [Bool.or_eq_true,beq_iff_eq] using h26
        simp only [h26,if_true]
        simpa [hb,classOK,repClass] using hh.2
      · have hb : (k==2||k==6)=false := by
          cases h : (k==2||k==6) <;> simp_all [Bool.or_eq_true,beq_iff_eq]
        simp only [h26,if_false]
        by_cases h15 : k=1∨k=5
        · have hc : (k==1||k==5)=true := by simpa [Bool.or_eq_true,beq_iff_eq] using h15
          have hd : classOK .first 1 k r=true ∧ classOK (.middle 0) 2 k r=true := by simpa [hb,hc] using hh.2
          simp only [h15,if_true]
          split
          · exact hd.1
          · simpa [classOK,repClass] using hd.2
        · have hc : (k==1||k==5)=false := by
            cases h : (k==1||k==5) <;> simp_all [Bool.or_eq_true,beq_iff_eq]
          have hd : classOK .last 2 k r=true ∧ classOK (.middle 0) 1 k r=true := by simpa [hb,hc] using hh.2
          simp only [h15,if_false]
          split
          · exact hd.1
          · simpa [classOK,repClass] using hd.2

theorem classOK_extract {kind : WindowKind} {l k r : Nat} (h : classOK kind l k r=true) :
    ∃ gi,ownerGroup (2*(8*l+k)+r)=some gi ∧ gi∈repClass kind := by
  unfold classOK at h
  cases hi : ownerGroup (2*(8*l+k)+r) with
  | none=>simp [hi] at h
  | some gi=>exact ⟨gi,rfl,by simpa [hi,List.contains_iff_mem] using h⟩

end HyperbolicBugma.GlobalTransport
