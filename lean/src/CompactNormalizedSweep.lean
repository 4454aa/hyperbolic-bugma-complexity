import CompactSweepPred
import CompactDirectionalDefs
import WallPortNorm
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport HyperbolicBugma.RoomTransport
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def indexedEvents (T : Atlas) (es : List CanonicalEvent) (p d h : Nat) : List Event :=
  let cs:=contactsIndexed T es p d h
  cs.map (contactEvent T.rows cs)

def compactSourceTableCheck : Bool :=
  let T:=fromFrames GlobalTransport.compactFrames
  let g:=compactGeometry
  (List.range T.rows.size).all (fun p=>
    p==231 || p==232 || (List.range 4).all (fun d=>(List.range 4).all (fun h=>
      if (d+h)%2==1 && (step g p d).isSome then
        (g.sweep p d h 1).map (List.map WallPortNorm.norm)==some (indexedEvents T events1 p d h) &&
        (g.sweep p d h 2).map (List.map WallPortNorm.norm)==some (indexedEvents T events2 p d h)
      else true)))

theorem compactSourceTable_verified : compactSourceTableCheck=true := by native_decide


theorem compactNormalizedSweep_exact {p d h : Nat} (hp : p<GlobalTransport.compactFrames.size)
    (ha : p≠231) (hb : p≠232) (hd : d<4) (hh : h<4)
    (ho : (d+h)%2=1) (hs : (step compactGeometry p d).isSome=true) :
    (compactGeometry.sweep p d h 1).map (List.map WallPortNorm.norm)=some (LongLock.contacts (fromFrames GlobalTransport.compactFrames).rows events1 p d h) ∧
    (compactGeometry.sweep p d h 2).map (List.map WallPortNorm.norm)=some (LongLock.contacts (fromFrames GlobalTransport.compactFrames).rows events2 p d h) := by
  have hp' : p<(fromFrames GlobalTransport.compactFrames).rows.size := by simpa [fromFrames] using hp
  have h1:=List.all_eq_true.mp compactSourceTable_verified p (List.mem_range.mpr hp')
  have ha' : (p==231)=false := by simpa using ha
  have hb' : (p==232)=false := by simpa using hb
  simp only [ha',hb',Bool.false_or] at h1
  have h2:=List.all_eq_true.mp (List.all_eq_true.mp h1 d (List.mem_range.mpr hd)) h (List.mem_range.mpr hh)
  simp only [ho,beq_self_eq_true,hs,Bool.true_and,if_true,Bool.and_eq_true,beq_iff_eq] at h2
  rw [long_contacts_eq,long_contacts_eq,compact_contacts_indexed,compact_contacts_indexed]
  exact h2
end HyperbolicBugma.ReadAudit
