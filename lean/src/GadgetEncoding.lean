import GadgetSource
namespace HyperbolicBugma.GadgetEncoding
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripLayout

/-- Canonical finite words. The source has no function-valued data:
device states, matching pairs and distinguished ports are finite arrays/lists.
The rank certificate is a proposition, not part of the input encoding. -/
def codeDevice : Device→Nat
  | .branch=>0
  | .lock (b,t)=>1+2*b.val+t.val

def decodeDevice : Nat→Option Device
  | 0=>some .branch
  | 1=>some (.lock (0,0))
  | 2=>some (.lock (0,1))
  | 3=>some (.lock (1,0))
  | 4=>some (.lock (1,1))
  | _=>none

theorem decodeDevice_lock : ∀ a b : Fin 2,decodeDevice (codeDevice (.lock (a,b)))=some (.lock (a,b)) := by decide
theorem decodeDevice_code (d : Device) : decodeDevice (codeDevice d)=some d := by
  cases d with
  | branch=>rfl
  | lock a=>exact decodeDevice_lock a.1 a.2

def codePort (p : Port) : List Nat := [p.block,p.side.val]

def readPort : List Nat→Option (Port×List Nat)
  | a::b::xs=>if hb:b<4 then some (⟨a,⟨b,hb⟩⟩,xs) else none
  | _=>none

theorem readPort_code (p : Port) (xs : List Nat) :
    readPort (codePort p++xs)=some (p,xs) := by
  rcases p with ⟨a,b⟩
  simp [readPort,codePort,b.isLt]

def readDevice : List Nat→Option (Device×List Nat)
  | a::xs=> (decodeDevice a).map (fun d=>(d,xs))
  | []=>none
def codeDeviceWord (d : Device) : List Nat := [codeDevice d]
theorem readDevice_code (d : Device) (xs : List Nat) :
    readDevice (codeDeviceWord d++xs)=some (d,xs) := by
  simp [readDevice,codeDeviceWord,decodeDevice_code]

def codeMatch (p : Port×Port) : List Nat := codePort p.1++codePort p.2
def readMatch (xs : List Nat) : Option ((Port×Port)×List Nat) := do
  let (p,xs)←readPort xs
  let (q,xs)←readPort xs
  pure ((p,q),xs)
theorem readMatch_code (p : Port×Port) (xs : List Nat) :
    readMatch (codeMatch p++xs)=some (p,xs) := by
  rcases p with ⟨p,q⟩
  simp [readMatch,codeMatch,List.append_assoc,readPort_code,bind,Option.bind,Pure.pure]

def readMany {A : Type} (read : List Nat→Option (A×List Nat)) :
    Nat→List Nat→Option (List A×List Nat)
  | 0,xs=>some ([],xs)
  | n+1,xs=>do
    let (a,xs)←read xs
    let (as,xs)←readMany read n xs
    pure (a::as,xs)

theorem readMany_code {A : Type} (read : List Nat→Option (A×List Nat))
    (write : A→List Nat) (h : ∀ a xs,read (write a++xs)=some (a,xs))
    (as : List A) (xs : List Nat) :
    readMany read as.length (as.flatMap write++xs)=some (as,xs) := by
  induction as with
  | nil=>rfl
  | cons a as ih=>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,readMany]
    rw [h]
    simp [bind,Option.bind,ih,Pure.pure]

def words (S : Instance) : List Nat :=
  [S.devices.size] ++ S.devices.toList.flatMap codeDeviceWord ++
  [S.matching.length] ++ S.matching.flatMap codeMatch ++ codePort S.start ++ codePort S.goal

def readWords : List Nat→Option Instance
  | []=>none
  | n::xs=>do
    let (ds,xs)←readMany readDevice n xs
    match xs with
    | []=>none
    | m::xs=>do
      let (ms,xs)←readMany readMatch m xs
      let (s,xs)←readPort xs
      let (g,xs)←readPort xs
      if xs.isEmpty then some ⟨ds.toArray,ms,s,g⟩ else none

theorem readWords_words (S : Instance) : readWords (words S)=some S := by
  rcases S with ⟨ds,ms,s,g⟩
  unfold words
  simp only [List.cons_append,List.nil_append,readWords,List.append_assoc]
  rw [←show ds.toList.length=ds.size from Array.length_toList]
  rw [readMany_code readDevice codeDeviceWord readDevice_code]
  simp only [bind,Option.bind,List.cons_append,List.nil_append]
  rw [readMany_code readMatch codeMatch readMatch_code]
  have hg : readPort (codePort g)=some (g,[]) := by simpa using readPort_code g []
  simp [bind,Option.bind,readPort_code,hg,Pure.pure]

theorem words_injective {a b : Instance} (h : words a=words b) : a=b :=
  Option.some.inj ((readWords_words a).symm.trans ((congrArg readWords h).trans (readWords_words b)))

theorem flatMap_const_length {A B : Type} (xs : List A) (f : A→List B) (n : Nat)
    (h : ∀ a,(f a).length=n) : (xs.flatMap f).length=xs.length*n := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>simp [h,ih,Nat.add_mul,Nat.add_comm]

theorem words_length (S : Instance) :
    (words S).length=S.devices.size+4*S.matching.length+6 := by
  simp only [words,List.length_append,List.length_cons,List.length_nil,codePort]
  rw [flatMap_const_length _ _ 1 (fun _=>rfl),flatMap_const_length _ _ 4 (fun _=>rfl)]
  rw [Array.length_toList]
  omega

/-- All indices are bounded in terms of the explicit source word count.
In particular unary coding, while not as compact as usual binary indices,
is polynomially equivalent to the ordinary explicit source encoding. -/
theorem codeDevice_le (d : Device) : codeDevice d≤4 := by
  cases d with
  | branch=>decide
  | lock a=>
    have hb:=a.1.isLt
    have ht:=a.2.isLt
    simp [codeDevice]
    omega

theorem word_bound {S : Instance} (hS : Valid S) {a : Nat} (ha : a∈words S) :
    a≤(words S).length := by
  have hport : ∀ p,validPort S p→∀ b∈codePort p,b≤(words S).length := by
    intro p hp b hb
    simp [codePort] at hb
    have h₁:=valid_block hp
    have h₂:=p.side.isLt
    rw [words_length]
    rcases hb with rfl|rfl <;> omega
  simp only [words,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with ha|hg
  · rcases ha with ha|hs
    · rcases ha with ha|hw
      · rcases ha with ha|hm
        · rcases ha with hn|hd
          · subst a
            rw [words_length];omega
          · obtain ⟨d,_,hd'⟩:=List.mem_flatMap.mp hd
            simp [codeDeviceWord] at hd'
            rw [hd',words_length]
            have hh:=codeDevice_le d
            omega
        · subst a
          rw [words_length];omega
      · obtain ⟨m,hm,ha⟩:=List.mem_flatMap.mp hw
        have hv:=hS.matching_valid (Or.inl hm)
        simp only [codeMatch,List.mem_append] at ha
        exact ha.elim (hport m.1 hv.1 a) (hport m.2 hv.2.1 a)
    · exact hport S.start hS.start a hs
  · exact hport S.goal hS.goal a hg

/-- Binary alphabet, with one self-delimiting unary word per natural.
All values are nonnegative and bounded polynomially in word count. -/
def writeNat (n : Nat) : List Bool := List.replicate n true++[false]
def readNat : List Bool→Option (Nat×List Bool)
  | []=>none
  | false::xs=>some (0,xs)
  | true::xs=> (readNat xs).map (fun p=>(p.1+1,p.2))

theorem readNat_writeNat (n : Nat) (xs : List Bool) :
    readNat (writeNat n++xs)=some (n,xs) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [writeNat,List.replicate_succ,List.cons_append,readNat] at *
    rw [ih]
    rfl

def writeWords (xs : List Nat) : List Bool := xs.flatMap writeNat
def readAll : List Bool→Option (List Nat)
  | []=>some []
  | x::xs=> do
    let (n,ys)←readNat (x::xs)
    if h:ys.length<(x::xs).length then
      let ns←readAll ys
      pure (n::ns)
    else none
termination_by xs => xs.length

theorem readAll_writeWords (xs : List Nat) : readAll (writeWords xs)=some xs := by
  induction xs with
  | nil=>simp [writeWords,readAll]
  | cons n xs ih=>
    have hn : writeNat n≠[] := by simp [writeNat]
    cases he : writeNat n with
    | nil=>contradiction
    | cons x ys=>
      have hr := readNat_writeNat n (writeWords xs)
      rw [he] at hr
      have hlt : (writeWords xs).length<(x::(ys++writeWords xs)).length := by simp;omega
      unfold writeWords
      rw [List.flatMap_cons,he]
      change readAll ((x::ys)++writeWords xs)=some (n::xs)
      have hr' : readNat (x::(ys++writeWords xs))=some (n,writeWords xs) := hr
      simp only [List.cons_append,readAll,hr',bind,Option.bind]
      simp [hlt,ih,Pure.pure]
      omega

def encode (S : Instance) : List Bool := writeWords (words S)
def decode (xs : List Bool) : Option Instance := (readAll xs).bind readWords
theorem decode_encode (S : Instance) : decode (encode S)=some S := by
  simp [decode,encode,readAll_writeWords,readWords_words]
theorem encode_injective {a b : Instance} (h : encode a=encode b) : a=b :=
  Option.some.inj ((decode_encode a).symm.trans ((congrArg decode h).trans (decode_encode b)))

theorem writeWords_lower (xs : List Nat) : xs.length≤(writeWords xs).length := by
  induction xs with
  | nil=>simp [writeWords]
  | cons n xs ih=>simp [writeWords,writeNat] at *;omega

theorem writeWords_upper (xs : List Nat) (M : Nat)
    (h : ∀ n∈xs,n≤M) : (writeWords xs).length≤xs.length*(M+1) := by
  induction xs with
  | nil=>simp [writeWords]
  | cons n xs ih=>
    have h₁:=h n (by simp)
    have h₂:=ih (fun m hm=>h m (List.mem_cons_of_mem _ hm))
    simp [writeWords,writeNat,Nat.add_mul] at *
    omega

theorem encode_length_bounds {S : Instance} (hS : Valid S) :
    (words S).length≤(encode S).length ∧
    (encode S).length≤(words S).length*((words S).length+1) :=
  ⟨writeWords_lower _,writeWords_upper _ _ (fun _ ha=>word_bound hS ha)⟩

/-- The exact language to which the published constant-bandwidth theorem
is applied. The input does not contain an order certificate. Invalid or
over-width instances are rejected; existence of an order expresses
bandwidth at most w. Duplicated endpoint descriptions are forbidden. -/
def endpointList (S : Instance) : List Port := S.matching.flatMap (fun m=>[m.1,m.2])
def boundedSource (w : Nat) (xs : List Bool) : Prop :=
  ∃ S,decode xs=some S ∧ Valid S ∧ (endpointList S).Nodup ∧
    Nonempty (Bandwidth S w) ∧ solvable S

/-- Interface to the *single* external complexity theorem:
MIT Gadgets Group et al., “Hardness of Traversing Gadget Systems with
Small Bandwidth”, SAND 2025, LIPIcs 330, article 11, Table 1 and Corollary 9
with k=2 and the finite verified reversible interacting gadget above.
The PSPACE-hardness predicate is supplied by the actual computational
complexity framework. No substitute notion of polynomial time is used. -/
def CitedCorollary9 (PSPACEHard : (List Bool→Prop)→Prop) : Prop :=
  ∃ w,3≤w ∧ PSPACEHard (boundedSource w)

end HyperbolicBugma.GadgetEncoding
