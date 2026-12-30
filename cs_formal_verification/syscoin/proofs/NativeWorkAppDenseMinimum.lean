import NativeWorkAppDenseCaller

/-!
Order the physical nonce domain for two workers. A live poll can
truncate a lane only above a published hit, and a successful lane
must publish before it is done. Track actual partial reads as well as
pass flags. The search domain ends before the serial limit.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3400000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMinimum
open RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete
open CPU.Bridge.Sequence
open Observed (Op Observation)
open CPU.Bridge.Worker.Events (Phase)
open DenseWorkers (Pool Lane)
open ProbePacket (Packet)
open NativeWorkSchedule (nonce limit)
attribute [local irreducible] Blake.hashes Statement.hash
open DenseDispatch (Oracle Input key low high)
open DenseDriver (Spec Cursor Choice Signal Controller Node Exposure Result Reason run prepend)
open DenseDispatch (Command Plan Public dispatch reservation visible mask clean)
open Observed (Pending pop idle)
open DenseLocks (Safe Valid)
variable {c : Input} {s : Pool} {t k i sid : Nat} {x : Lane} {p : Packet} {ps qs : Pending}
open DenseCaller (Segment execute Policy)
open DenseRank (cap)
open DenseSerial (passes)

def endIndex := 2 * cap
def sentinel : Nat := 2^64-1
def addr (i j : Nat) := nonce 2 i j

theorem bound (lane : i < 2) {j : Nat} (lt : j < cap) : addr i j < endIndex := by
  unfold addr nonce endIndex
  have a := DenseRank.constants.1
  omega

theorem monotone (i : Nat) : StrictMono (addr i) := by
  intro a b lt
  unfold addr nonce
  omega

theorem coordinates {n : Nat} (lt : n < endIndex) :
    ∃ i < 2, ∃ j < cap, addr i j = n := by
  have a := DenseRank.constants.1
  unfold endIndex at lt
  refine ⟨n / 65536 % 2,by omega,n / 131072 * 65536 + n % 65536,by omega,?_⟩
  unfold addr nonce
  omega

def charged (H : Oracle) (c : Input) (es : List Exposure) (n : Nat) :=
  Exposure.partialWord (key c n) (H (key c n) 0) ∈ es

def Miss (H : Oracle) (c : Input) (es : List Exposure) (n : Nat) :=
  charged H c es n ∧ DenseSerial.passes H c n = false

def Success (H : Oracle) (c : Input) (es : List Exposure) (n : Nat) :=
  n < endIndex ∧ charged H c es n ∧ DenseSerial.passes H c n = true

def Good (H : Oracle) (c : Input) (es : List Exposure) (n : Nat) :=
  n = sentinel ∨ Success H c es n

def Clear (H : Oracle) (c : Input) (es : List Exposure) (i count : Nat) :=
  ∀ j < count, Miss H c es (addr i j)

def Below (H : Oracle) (c : Input) (es : List Exposure) (i best : Nat) :=
  ∀ j < cap, addr i j < best → Miss H c es (addr i j)

def LaneOK (H : Oracle) (c : Input) (es : List Exposure)
    (best : Nat) (ps : Pending) (i : Nat) (x : Lane) : Prop :=
  match x.phase with
  | .poll | .ready => Clear H c es i x.count
  | .busy k _ => ∃ j p, x.count = j+1 ∧ Clear H c es i j ∧ (k,p) ∈ ps ∧ p.index = i ∧
      p.value = addr i j ∧ p.value < endIndex ∧ charged H c es p.value ∧
      p.passed = DenseSerial.passes H c p.value
  | .offer => ∃ n, x.hit = some n ∧ Success H c es n ∧ Below H c es i n
  | .done => Below H c es i best

structure Invariant (H : Oracle) (c : Input) (es : List Exposure) (s : Pool) : Prop where
  best : Good H c es s.best
  lanes : ∀ i x, s.lanes[i]? = some x → LaneOK H c es s.best s.pending i x

variable {H : Oracle} {es : List Exposure}

theorem initial (H : Oracle) (c : Input) (es : List Exposure) :
    Invariant H c es c.initial := by
  refine ⟨.inl rfl,?_⟩
  intro i x pos
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp (List.mem_of_getElem? pos)
  have room : 0 < c.cap := by
    unfold Input.cap
    split <;> decide +kernel
  have clear : Clear H c es i 0 := fun j lt => by omega
  simp only [Input.resume,ite_eq_left room]
  split <;> exact clear

theorem update (inv : Invariant H c es s) (pos : s.lanes[i]? = some x)
    {y : Lane} {best : Nat} (le : best ≤ s.best) (good : Good H c es best)
    (fresh : LaneOK H c es best qs i y)
    (kept : ∀ j q, (j,q) ∈ s.pending → q.index ≠ i → (j,q) ∈ qs) :
    Invariant H c es ⟨s.lanes.set i y,best,qs⟩ := by
  refine ⟨good,?_⟩
  intro j z atPos
  change (s.lanes.set i y)[j]? = some z at atPos
  by_cases eq : i = j
  · subst j
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp pos).choose] at atPos
    cases atPos
    exact fresh
  · rw [List.getElem?_set_ne eq] at atPos
    have prior := inv.lanes _ _ atPos
    cases h : z.phase <;> simp only [LaneOK,h] at prior ⊢ <;> try exact prior
    case busy =>
      obtain ⟨n,q,a,b,m,d,f⟩ := prior
      exact ⟨n,q,a,b,kept _ _ m (by omega),d,f⟩
    case done => exact fun k lt less => prior _ lt (less.trans_le le)

theorem offer {j : Nat} (clear : Clear H c es i j) :
    Below H c es i (addr i j) := by
  intro a _ less
  exact clear a ((monotone i).lt_iff_lt.mp less)

theorem halted (clear : Clear H c es i x.count) (le : s.best ≤ addr i x.count) :
    Below H c es i s.best := by
  intro a _ less
  exact clear a ((monotone i).lt_iff_lt.mp (less.trans_le le))

theorem resume (multi : 16 < c.bits) (clear : Clear H c es i k) (best : Nat) (ps : Pending) :
    LaneOK H c es best ps i ⟨c.resume k,k,none⟩ := by
  unfold Input.resume
  split
  · split <;> exact clear
  · rename_i ge
    have eq : c.cap = cap := ite_eq_right (by omega)
    exact fun j lt _ => clear j (by omega)

theorem minimum (good : Good H c es s.best) {n : Nat} (pass : Success H c es n) :
    Good H c es (min s.best n) := by
  rcases le_total s.best n with left|right
  · rw [min_eq_left left]
    exact good
  · rw [min_eq_right right]
    exact .inr pass

theorem finish (multi : 16 < c.bits) (ok : Safe c t s) (inv : Invariant H c es s)
    (found : pop k s.pending = some (p,qs)) (pos : s.lanes[p.index]? = some x) :
    Invariant H c es
      ⟨s.lanes.set p.index ⟨if p.passed then Phase.offer else c.resume x.count,
        x.count,if p.passed then some p.value else none⟩,s.best,qs⟩ := by
  obtain ⟨_,⟨y,other,phase⟩,_⟩ := DenseLocks.popped ok found
  rw [pos] at other
  cases other
  have old := inv.lanes _ _ pos
  simp only [LaneOK,phase] at old
  obtain ⟨j,q,count,clear,mem,_,value,lt,read,test⟩ := old
  obtain ⟨ys,first⟩ := DenseLocks.find_ticket ok.tickets mem
  rw [found] at first
  cases first
  apply update inv pos le_rfl inv.best
  · cases pass : p.passed
    · have miss : Miss H c es (addr p.index j) := by
        rw [← value]
        exact ⟨read,test.symm.trans pass⟩
      apply resume multi
      intro r below
      by_cases eq : r = j
      · exact eq.symm ▸ miss
      · exact clear _ (by omega)
    · exact ⟨_,rfl,⟨lt,read,test.symm.trans pass⟩,by rw [value]; exact offer clear⟩
  · intro a r h ne
    rcases List.mem_cons.mp ((Observed.pop_perm found).mem_iff.mp h) with eq|tail
    · cases eq
      contradiction
    · exact tail

theorem issue_read (multi : 16 < c.bits) (ok : Safe c t s) (inv : Invariant H c es s)
    {w : Word} (pos : s.lanes[w.toNat]? = some x) (ready : x.phase = .ready)
    (read : charged H c es (nonce c.width w.toNat x.count)) :
    Invariant H c es ((reservation c sid t s w x.count).action.run H).pool := by
  have clear := inv.lanes _ _ pos
  simp only [LaneOK,ready] at clear
  have room := ok.lanes _ _ pos
  simp only [Valid,ready] at room
  have lane := (DenseEnabled.bit_index ok pos).1
  have lim := DenseDispatch.within lane room
  have width : c.width = 2 := ite_eq_right (by omega)
  have capEq : c.cap = cap := ite_eq_right (by omega)
  have lt : nonce c.width w.toNat x.count < endIndex := by
    rw [width] at lane ⊢
    rw [capEq] at room
    exact bound lane room
  let n := nonce c.width w.toNat x.count
  let word := H (key c n) 0
  let pkt : Packet := ⟨w,low n,high n,word,HashRead.passes word c.bits⟩
  have value : pkt.value = n := DenseSerial.packed lim
  simp only [reservation,DenseDispatch.Request.run]
  apply update inv pos le_rfl inv.best
  · refine ⟨x.count,pkt,rfl,clear,List.mem_cons_self,rfl,?_,?_,?_,?_⟩
    · rw [value]
      unfold n addr
      rw [width]
    · rw [value]; exact lt
    · rw [value]; exact read
    · rw [value]; rfl
  · exact fun _ _ mem _ => List.mem_cons_of_mem _ mem

theorem advance (multi : 16 < c.bits) (ok : Safe c t s) (inv : Invariant H c es s)
    {cmd : Command} {v : Plan} (step : DenseDispatch.dispatch c sid t s cmd = some v)
    (read : ∀ e ∈ (DenseDriver.worker ⟨t,sid,.live c s⟩ c v).see H, e ∈ es) :
    Invariant H c es (v.action.run H).pool := by
  cases cmd with
  | issue w =>
    obtain ⟨y,pos,ready,_,rfl⟩ := DenseDispatch.issue step
    exact issue_read multi ok inv pos ready (read _ List.mem_cons_self)
  | poll i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,pos,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have poll := of_decide_eq_true h
    cases out
    have clear := inv.lanes _ _ pos
    simp only [LaneOK,poll] at clear
    apply update inv pos le_rfl inv.best _ (fun _ _ h _ => h)
    split
    · exact clear
    · rename_i ge
      rw [show c.width = 2 from ite_eq_right (by omega)] at ge
      exact halted (x := x) clear (Nat.le_of_not_lt ge)
  | publish i =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,guard,pure] at step
    obtain ⟨x,pos,n,hit,_,test,out⟩ := step
    split at test <;> try contradiction
    rename_i h
    have ready := of_decide_eq_true h
    cases out
    have offered := inv.lanes _ _ pos
    simp only [LaneOK,ready] at offered
    obtain ⟨m,eq,pass,below⟩ := offered
    rw [hit] at eq
    cases eq
    apply update inv pos (min_le_left ..) (minimum inv.best pass) _ (fun _ _ h _ => h)
    exact fun j lt less => below j lt (less.trans_le (min_le_right ..))
  | complete k =>
    simp only [DenseDispatch.dispatch,Bind.bind,Option.bind_eq_some_iff,pure] at step
    obtain ⟨⟨q,ys⟩,found,x,pos,_,_,out⟩ := step
    cases out
    simp only [DenseDispatch.Request.run,show ¬c.bits ≤ 16 by omega,decide_false,
      Bool.and_false,Bool.false_eq_true,↓reduceIte]
    exact finish multi ok inv found pos

structure ResultOK (H : Oracle) (c : Input) (es : List Exposure) (best : Nat) : Prop where
  best_ok : Good H c es best
  smaller : ∀ n < endIndex, n < best → Miss H c es n

theorem ending (multi : 16 < c.bits) (ok : Safe c t s) (inv : Invariant H c es s)
    (done : DenseDriver.close c s = true) : ResultOK H c es s.best := by
  have all := DenseEnabled.empty.mp ((DenseEnabled.join ok multi).mp done)
  refine ⟨inv.best,?_⟩
  intro n lt less
  obtain ⟨i,lane,j,within,rfl⟩ := coordinates lt
  have eq : s.lanes.length = 2 := ok.width.trans (ite_eq_right (by omega))
  have hit := List.getElem?_eq_getElem (show i < s.lanes.length by omega)
  have below := inv.lanes _ _ hit
  simp only [LaneOK,all _ (List.mem_of_getElem? hit)] at below
  exact below j within less

theorem closed {ns : List Signal} {os : List Observation} {reads : List Exposure}
    {last : Nat} {u : Pool} (multi : 16 < c.bits) (path : Segment H c sid t s ns os reads last u)
    (ok : Safe c t s) (inv : Invariant H c es s) (incl : ∀ e ∈ reads, e ∈ es) :
    ResultOK H c es u.best := by
  induction path with
  | done stop => exact ending multi ok inv stop
  | more step _ ih =>
    apply ih (DenseLocks.advance H ok step)
      (advance multi ok inv step (fun e h => incl e (List.mem_append_left _ h)))
    exact fun e h => incl e (List.mem_append_right _ h)

theorem first (H : Oracle) (policy : Policy) (multi : 16 < c.bits)
    (bits : c.bits ≤ 32) (start sid : Nat) :
    let z := execute H c start sid policy
    ∃ ns os es last u, Segment H c sid (start+1) c.initial ns os es last u ∧
      ResultOK H c es u.best ∧ z.reads = es ++ [.full (key c u.best) (H (key c u.best))] ∧
      z.reason = if DenseSerial.passes H c u.best then Reason.stopped else Reason.rejected := by
  obtain ⟨ns,os,es,last,u,seg,eq⟩ := DenseCaller.all_tables H policy multi bits start sid
  refine ⟨ns,os,es,last,u,seg,closed multi seg (DenseLocks.start _ _) (initial _ _ _)
    (fun _ h => h),?_⟩
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem unique {a b : Nat} {ys : List Exposure}
    (left : ResultOK H c es a) (right : ResultOK H c ys b) : a = b := by
  have minimal {xs zs : List Exposure} {x y : Nat} (hx : ResultOK H c xs x)
      (hy : ResultOK H c zs y) : x ≤ y := by
    by_contra! lt
    rcases hy.best_ok with eq|⟨room,_,pass⟩
    · have capEq := DenseRank.constants.1
      rcases hx.best_ok with other|⟨small,_⟩
      · omega
      · unfold endIndex at small
        unfold sentinel at eq
        omega
    · rw [(hx.smaller y room lt).2] at pass
      contradiction
  exact Nat.le_antisymm (minimal left right) (minimal right left)

theorem policy_independent (H : Oracle) (a b : Policy) (multi : 16 < c.bits)
    (bits : c.bits ≤ 32) (start sid : Nat) :
    let x := execute H c start sid a
    let y := execute H c start sid b
    x.reason = y.reason ∧ ∃ n, x.reads.getLast? = some (.full (key c n) (H (key c n))) ∧
      y.reads.getLast? = some (.full (key c n) (H (key c n))) := by
  obtain ⟨_,_,_,_,u,_,left,reads,stop⟩ := first H a multi bits start sid
  obtain ⟨_,_,_,_,v,_,right,other,endReason⟩ := first H b multi bits start sid
  have eq := unique left right
  refine ⟨by rw [stop,endReason,eq],v.best,?_⟩
  simp [reads,other,eq]

#print axioms bound
#print axioms monotone
#print axioms coordinates
#print axioms initial
#print axioms update
#print axioms offer
#print axioms halted
#print axioms resume
#print axioms minimum
#print axioms finish
#print axioms issue_read
#print axioms advance
#print axioms ending
#print axioms closed
#print axioms first
#print axioms unique
#print axioms policy_independent

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseMinimum
