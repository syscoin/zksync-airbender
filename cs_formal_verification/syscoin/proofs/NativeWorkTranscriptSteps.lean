import NativeWorkArchiveReader
import NativeWorkTranscriptRead

/-! Audit the ordered transcript actions between native verifier reads.
Commitments carry exactly the unpadded input, a digest view leaves the
state unchanged, and an advance hashes the preceding eight words. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.TranscriptSteps
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf)
open RetainedEpilogue.Unified
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

inductive Action where
  | commit (seed data : Words)
  | digest (seed : Words)
  | advance (seed next : Words)
  | verify (r : FinalizeRead.Row)
  | raw (index count : Word) (ws : Words)
  | iter (offset : Word) (ws : Words)

def Action.inc : Action → Nat
  | .verify _ | .raw .. | .iter .. => 1
  | _ => 0

def Action.read : Action → Words
  | .verify r => 0 :: r.words
  | .raw i n ws => 1 :: i :: n :: ws
  | .iter i ws => 2 :: i :: ws
  | _ => []

def Action.step (n : Nat) : Action → Words
  | .commit s ws => [0,BitVec.ofNat 32 n,BitVec.ofNat 32 ws.length] ++ s ++ ws
  | .digest s => [1,BitVec.ofNat 32 n,0] ++ s
  | .advance s t => [2,BitVec.ofNat 32 n,8] ++ s ++ t
  | _ => []

def takeRead : Words → Option (Action × Words)
  | 0 :: ws => do
    let r ← FinalizeRead.unpack (ws.take 19)
    return (.verify r,ws.drop 19)
  | 1 :: i :: n :: ws => some (.raw i n (ws.take 8),ws.drop 8)
  | 2 :: i :: ws => some (.iter i (ws.take 8),ws.drop 8)
  | _ => none

def takeStep (pos : Nat) : Words → Option (Action × Words)
  | k :: j :: n :: tail => do
    guard (j.toNat == pos)
    let s := tail.take 8
    let ws := tail.drop 8
    match k.toNat with
    | 0 => return (.commit s (ws.take n.toNat), ws.drop n.toNat)
    | 1 => return (.digest s,ws)
    | 2 => return (.advance s (ws.take 8),ws.drop 8)
    | _ => none
  | _ => none

/-- The step counter inserts observations before the next verifier read. -/
def parse : Nat → Nat → Words → Words → Option (List Action)
  | 0,_,rs,ss => if rs.isEmpty && ss.isEmpty then some [] else none
  | f+1,n,rs,ss => do
    if rs.isEmpty && ss.isEmpty then return []
    if (ss[1]?).map BitVec.toNat == some n then
      let (a,t) ← takeStep n ss
      return a :: (← parse f n rs t)
    else
      let (a,t) ← takeRead rs
      return a :: (← parse f (n+1) t ss)

def steps : Nat → List Action → Words
  | _, [] => []
  | n, a::as => a.step n ++ steps (n+a.inc) as

def initial (w : Words) (n : Nat) : Option Words := do
  let role ← match n with
    | 0 => some "unified"
    | 157 => some "blake"
    | 306 => some "memory"
    | _ => none
  let src ← ArchiveReader.source w role
  return List.ofFn src.seed.get

def digestOf (s : Words) := List.ofFn (Blake.hashes.hash s).get

def transition (w : Words) (n : Nat) (s : Words) : Action → Option Words
  | .commit seed payload => do
    guard (s == seed && seed.length == 8 && payload.length < 2^32)
    return List.ofFn (Blake.hashes.chain ⟨s.toArray⟩ payload).get
  | .digest seed => if s == seed && s.length == 8 then some s else none
  | .advance seed next =>
    if s == seed && s.length == 8 && digestOf s == next then some next else none
  | .verify r => do
    let k := (initial w n).getD s
    guard (List.ofFn r.seed == k && digestOf (k ++ [r.lo,r.hi]) == List.ofFn r.output && r.passed)
    return List.ofFn r.output
  | .raw i count ws => do
    guard (i.toNat < count.toNat && ws == if i == 0 then s else digestOf s)
    return ws
  | .iter i ws => do
    guard (i.toNat < 8 && ws == if i == 0 && n != 307 then digestOf s else s)
    return ws

def run : Words → Nat → Words → List Action → Option Words
  | _, _, s, [] => some s
  | w,n,s,a::as => do
    let t ← transition w n s a
    run w (n+a.inc) t as

def reads (as : List Action) := (as.map Action.inc).sum

def shaped (as : List Action) : Bool :=
  decide (as.length = 1894 ∧ reads as = 350 ∧
    (as.filter fun a => match a with | .commit .. => true | _ => false).length = 823 ∧
    (as.filter fun a => match a with | .digest .. => true | _ => false).length = 710 ∧
    (as.filter fun a => match a with | .advance .. => true | _ => false).length = 11 ∧
    (as.filter fun a => match a with | .verify .. => true | _ => false).length = 68 ∧
    (as.filter fun a => match a with | .raw .. => true | _ => false).length = 239 ∧
    (as.filter fun a => match a with | .iter .. => true | _ => false).length = 43)

def roots (w : Words) (es : List VerifierReads.Entry) : Bool :=
  ["unified","blake","memory"].all fun role => Id.run do
    let some (idx,offset) := ArchiveReader.location w role | return false
    let some src := ArchiveReader.source w role | return false
    let some e := es[idx]? | return false
    let some lo := w[offset]? | return false
    let some hi := w[offset+1]? | return false
    let n := UInt64.ofNat (Statement.packedNonce lo hi)
    return (ArchiveReader.checkEntry src w n e).isSome

/-- The offsets and profile here apply to the 350-observation schedule. -/
def check (w : Words) (rs ss : ByteArray) : Option (List Action × Words) := do
  let p ← ArchiveReader.decode rs
  let r ← wordsOf (ArchiveReader.bytes rs)
  let v ← wordsOf (ArchiveReader.bytes ss)
  let as ← parse 1894 0 r v
  if w.length = 351541 ∧ roots w (p.1 ++ [p.2]) = true ∧ shaped as = true ∧
      ArchiveReader.bytes rs = bytesOf (as.flatMap Action.read) ∧
      ArchiveReader.bytes ss = bytesOf (steps 0 as) then
    let out ← run w 0 [] as
    return (as,out)
  else none

variable {w s t : Words} {n : Nat} {rs ss : ByteArray} {as pre post : List Action} {a : Action}

theorem evidence (ok : check w rs ss = some (as,t)) :
    w.length = 351541 ∧ shaped as = true ∧
    ArchiveReader.bytes rs = bytesOf (as.flatMap Action.read) ∧
    ArchiveReader.bytes ss = bytesOf (steps 0 as) ∧
    run w 0 [] as = some t ∧
    ∃ es m, VerifierReads.audit es m (ArchiveReader.bytes rs) = true ∧
      roots w (es ++ [m]) = true := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_right_eq_some] at ok
  obtain ⟨⟨es,m⟩,file,_,_,_,_,_,_,⟨len,origins,shape,r,v⟩,out,h,p⟩ := ok
  change some (_,out) = some (as,t) at p
  cases Option.some.inj p
  exact ⟨len,shape,r,v,h,es,m,ArchiveReader.decoded file,origins⟩

theorem cut (ok : run w n s (pre ++ post) = some t) :
    ∃ u, run w n s pre = some u ∧ run w (n + reads pre) u post = some t := by
  induction pre generalizing n s with
  | nil => exact ⟨s,rfl,by simpa [reads] using ok⟩
  | cons x xs ih =>
    rw [List.cons_append,run,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨b,h,z⟩ := ok
    obtain ⟨u,left,right⟩ := ih z
    exact ⟨u,by rw [run,h]; exact left,by simpa [reads, Nat.add_assoc] using right⟩

theorem occurrence (ok : check w rs ss = some (pre ++ a :: post,t)) :
    ∃ u v, run w 0 [] pre = some u ∧ transition w (reads pre) u a = some v ∧
      run w (reads pre + a.inc) v post = some t := by
  obtain ⟨u,p,h⟩ := cut (evidence ok).2.2.2.2.1
  rw [Nat.zero_add,run,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨v,q,r⟩ := h
  exact ⟨u,v,p,q,r⟩

theorem steps_split (n : Nat) (pre post : List Action) :
    steps n (pre ++ post) = steps n pre ++ steps (n + reads pre) post := by
  induction pre generalizing n with
  | nil => simp [reads,steps]
  | cons x xs ih =>
    rw [List.cons_append,steps,steps,ih]
    simp only [reads,List.map_cons,List.sum_cons,Nat.add_assoc,List.append_assoc]

theorem in_order (ok : check w rs ss = some (pre ++ a :: post,t)) :
    ArchiveReader.bytes rs =
        bytesOf (pre.flatMap Action.read ++ a.read ++ post.flatMap Action.read) ∧
    ArchiveReader.bytes ss =
        bytesOf (steps 0 pre ++ a.step (reads pre) ++ steps (reads pre + a.inc) post) := by
  obtain ⟨_,_,r,v,_⟩ := evidence ok
  rw [r,v,List.flatMap_append,List.flatMap_cons,steps_split,Nat.zero_add,steps]
  simp only [List.append_assoc,and_self]

variable {k seed msg val : Words} {r : FinalizeRead.Row}

theorem commitment (ok : check w rs ss = some (pre ++ .commit seed msg :: post,t)) :
    run w 0 [] pre = some seed ∧ seed.length = 8 ∧ msg.length < 2^32 ∧
    run w (reads pre) (List.ofFn (Blake.hashes.chain ⟨seed.toArray⟩ msg).get) post = some t := by
  obtain ⟨u,v,p,h,z⟩ := occurrence ok
  simp only [transition,guard,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  split at h
  · rename_i cond
    obtain ⟨⟨rfl,len⟩,bound⟩ := cond
    cases Option.some.inj h
    exact ⟨p,len,bound,z⟩
  contradiction

theorem digest_view (ok : check w rs ss = some (pre ++ .digest seed :: post,t)) :
    run w 0 [] pre = some seed ∧ seed.length = 8 ∧ run w (reads pre) seed post = some t := by
  obtain ⟨u,v,p,h,z⟩ := occurrence ok
  simp only [transition,Option.ite_none_right_eq_some,Bool.and_eq_true,
    beq_iff_eq,Option.some.injEq] at h
  obtain ⟨⟨rfl,len⟩,rfl⟩ := h
  exact ⟨p,len,z⟩

theorem checked_work (ok : check w rs ss = some (pre ++ .verify r :: post,t)) :
    ∃ u, run w 0 [] pre = some u ∧
      List.ofFn r.seed = (initial w (reads pre)).getD u ∧
      digestOf (List.ofFn r.seed ++ [r.lo,r.hi]) = List.ofFn r.output ∧
      r.passed = true ∧ run w (reads pre + 1) (List.ofFn r.output) post = some t := by
  obtain ⟨u,v,p,h,z⟩ := occurrence ok
  simp only [transition,guard,Bool.and_eq_true,beq_iff_eq] at h
  split at h
  · rename_i cond
    obtain ⟨⟨eq,d⟩,pass⟩ := cond
    cases Option.some.inj h
    exact ⟨u,p,eq,by rw [eq]; exact d,pass,z⟩
  contradiction

theorem consecutive (ok : check w rs ss = some (pre ++ .commit seed msg :: .digest val :: post,t)) :
    val = List.ofFn (Blake.hashes.chain ⟨seed.toArray⟩ msg).get := by
  have h := (commitment ok).2.2.2
  rw [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨v,view,_⟩ := h
  simp only [transition,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq] at view
  exact view.1.1.symm

theorem work_after_commit
    (ok : check w rs ss = some (pre ++ .commit seed msg :: .verify r :: post,t))
    (same : initial w (reads pre) = none) :
    List.ofFn r.seed = List.ofFn (Blake.hashes.chain ⟨seed.toArray⟩ msg).get := by
  have h := (commitment ok).2.2.2
  rw [run,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨v,work,_⟩ := h
  simp only [transition,same,Option.getD_none,guard,Bool.and_eq_true,beq_iff_eq] at work
  split at work
  · rename_i cond
    exact cond.1.1
  contradiction

#print axioms commitment
#print axioms digest_view
#print axioms checked_work
#print axioms consecutive
#print axioms work_after_commit

#print axioms evidence
#print axioms cut
#print axioms occurrence
#print axioms steps_split
#print axioms in_order
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.TranscriptSteps
