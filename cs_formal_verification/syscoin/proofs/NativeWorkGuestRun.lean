import NativeWorkHistoryProjection
import NativeWorkHistoryRead

/-!
FF09 bounded execution on the registered guest. The four levels of the RAM
index are the four bytes of the address. No finite address window, tracked
subset or protection assumption is used. Low addresses have both ROM and
shadow RAM. Register zero's backing cell is retained even though reads of
that register are always zero.

The equality with Guest.Exit.run includes failures. The cache is built from
the same image, including the slow path for a word beyond its last complete
word. No decoded instruction, RAM snapshot or return value is supplied by
the caller. All external inputs to the guest come from a single fixed tape.

Use `c := GuestRun.compile image` with the registered binary and supply
the corresponding text, a step cap and the full LE32 tape. `replay`
discovers the middle length and returns both concrete states. `low c r.last`
is the computed 32-byte statement. `check` directly decides the existing
bounded execution predicate for an expected batch. `measure` additionally
requires no unread words and returns the first halt count. The cap counts
Guest.Exit steps, including one step per modeled delegation.

Image provenance is external. Guest.accepts is the existing instruction
inventory check. It does not assert that a binary was deployed. The
history lemmas use a separate successful HistoryRead check. They do not
infer a guest run from an accepted verifier result or vice versa.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestRun
open RV V33 V33.Guest V33.Group4
open NC4.Sparse (bytesOf wordsOf)
open NativeChain (blank)

abbrev Byte := BitVec 8
abbrev Page (α : Type) := Vector α 256
abbrev RAM := Page (Page (Page (Page Byte)))

private def digit (a : Word) (k : Nat) : Fin 256 :=
  ⟨(a.toNat / k) % 256, Nat.mod_lt _ (by decide)⟩

private theorem separate {a b : Word}
    (x : (digit a 16777216).val = (digit b 16777216).val)
    (y : (digit a 65536).val = (digit b 65536).val)
    (z : (digit a 256).val = (digit b 256).val)
    (w : (digit a 1).val = (digit b 1).val) : a = b := by
  simp only [digit,Nat.div_one] at x y z w
  apply BitVec.toNat_inj.mp
  omega

def empty : RAM :=
  Vector.replicate 256 (Vector.replicate 256 (Vector.replicate 256 (Vector.replicate 256 0)))

def get (m : RAM) (a : Word) : Byte :=
  m[(digit a 16777216).val][(digit a 65536).val][(digit a 256).val][(digit a 1).val]

def put (m : RAM) (a : Word) (v : Byte) : RAM :=
  let i := digit a 16777216
  let j := digit a 65536
  let k := digit a 256
  let l := digit a 1
  let x := m[i.val]
  let y := x[j.val]
  let z := y[k.val]
  m.set i.val (x.set j.val (y.set k.val (z.set l.val v)))

theorem get_put (m : RAM) (a b : Word) (v : Byte) :
    get (put m a v) b = if b = a then v else get m b := by
  by_cases h : b = a
  · subst b
    simp only [get,put,Vector.getElem_set,ite_true]
  rw [ite_eq_right h]
  simp only [put,get,Vector.getElem_set]
  split
  · rename_i i
    simp only [Vector.getElem_set]
    split
    · rename_i j
      simp only [Vector.getElem_set]
      split
      · rename_i k
        rw [Vector.getElem_set,ite_eq_right (fun l => h (separate i j k l).symm)]
        simp only [i,j,k]
      · simp only [i,j]
    · simp only [i]
  · rfl

def writeBytes (m : RAM) (a v : Word) : Nat → RAM
  | 0 => m
  | k+1 => writeBytes (put m a (v.setWidth 8)) (a+1) (v >>> 8) k

theorem write_exact (m : RAM) (a v : Word) (k : Nat) :
    get (writeBytes m a v k) = RV.write (get m) a v k := by
  induction k generalizing m a v with
  | zero => rfl
  | succ k ih =>
    rw [writeBytes,RV.write,ih]
    have eq : get (put m a (v.setWidth 8)) =
        fun b => if b = a then v.setWidth 8 else get m b :=
      funext fun b => get_put m a b _
    rw [eq]

structure Machine where
  pc : Word
  regs : Vector Word 32
  ram : RAM
  tape : List Word

def start (ws : List Word) : Machine := ⟨0,Vector.replicate 32 0,empty,ws⟩

def view (image : ByteArray) (s : Machine) : State :=
  ⟨s.pc,fun r => s.regs[r.toNat],Group4.Guest.rom image,get s.ram,s.tape⟩

theorem boot_exact (image : ByteArray) (ws : List Word) :
    view image (start ws) = Exit.boot image ws := by
  have zero : get empty = fun _ => 0 := by
    funext a
    simp only [get,empty,Vector.getElem_replicate]
  simp only [view,start,Exit.boot,zero,Vector.getElem_replicate]

namespace Machine

def reg (s : Machine) (r : Reg) := if r = 0 then (0 : Word) else s.regs[r.toNat]
def putReg (s : Machine) (r : Reg) (v : Word) :=
  {s with regs := s.regs.set r.toNat v}
def next (s : Machine) := {s with pc := s.pc + 4}
def jump (s : Machine) (p : Word) : Option Machine :=
  if p.toNat % 4 = 0 then some {s with pc := p} else none

def store (s : Machine) (a v : Word) (n : Nat) :=
  {s with ram := writeBytes s.ram a v n}

def puts (s : Machine) : List (Word × Word) → Machine
  | [] => s
  | (a,v)::xs => (s.store a v 4).puts xs

def apply (s : Machine) (e : Effect) : Option Machine :=
  if e.writes.all (fun aw => decide (aligned aw.1 4)) then
    some ((s.puts e.writes).putReg e.reg e.val).next
  else none

end Machine

variable {text : ByteArray} {s t : Machine}

private theorem reg_eq (image : ByteArray) (m : Machine) (r : Reg) :
    (view image m).getReg r = m.reg r := rfl

private theorem set_eq (image : ByteArray) (m : Machine) (r : Reg) (v : Word) :
    view image (m.putReg r v) = (view image m).setReg r v := by
  simp only [view,Machine.putReg,State.setReg,Vector.getElem_set,BitVec.toNat_inj,eq_comm]

private theorem next_eq (image : ByteArray) (m : Machine) :
    view image m.next = (view image m).nextInstr := rfl

private theorem store_eq (image : ByteArray) (m : Machine) (a v : Word) (n : Nat) :
    view image (m.store a v n) = (view image m).store a v n := by
  simp only [view,Machine.store,State.store,write_exact]

private theorem puts_eq (image : ByteArray) (m : Machine) (ws : List (Word × Word)) :
    view image (m.puts ws) = (view image m).storeAll ws := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih => rw [Machine.puts,State.storeAll,ih,store_eq]

private theorem apply_eq (image : ByteArray) (m : Machine) (e : Effect) :
    (m.apply e).map (view image) = (view image m).applyEffect e := by
  unfold Machine.apply State.applyEffect
  split
  · rw [Option.map_some,next_eq,set_eq,puts_eq]
  · rfl

/-- Preserve all of the original load, store, CSR and jump guards. -/
def execute (image : ByteArray) (m : Machine) : Instr → Option Machine
  | .lui rd v => some (m.putReg rd v).next
  | .auipc rd v => some (m.putReg rd (m.pc + v)).next
  | .jal rd off => (m.jump (m.pc + off)).map (·.putReg rd (m.pc + 4))
  | .jalr rd r off => (m.jump ((m.reg r + off) &&& ~~~1)).map (·.putReg rd (m.pc + 4))
  | .branch c r t off =>
    if c.holds (m.reg r) (m.reg t) then m.jump (m.pc + off) else some m.next
  | .load n signed rd r off =>
    let a := m.reg r + off
    let data := RV.read (view image m).loadView a n
    let val := if signed then (data.setWidth (8*n)).signExtend 32 else data
    if rd = 0 then some m.next
    else if aligned a n ∧ readable a n then some (m.putReg rd val).next else none
  | .store n t r off =>
    let a := m.reg r + off
    if aligned a n ∧ writable a n then some (m.store a (m.reg t) n).next else none
  | .opImm op rd r off => some (m.putReg rd (alu op (m.reg r) off)).next
  | .op op rd r t => some (m.putReg rd (alu op (m.reg r) (m.reg t))).next
  | .mop op rd r t => some (m.putReg rd (mopVal op (m.reg r) (m.reg t) (m.reg rd))).next
  | .rev8 rd r => some (m.putReg rd (rev8 (m.reg r))).next
  | .xorRot n rd r => some (m.putReg rd ((m.reg rd ^^^ m.reg r).rotateRight n.toNat)).next
  | .inputRead rd =>
    match m.tape with
    | w :: rest => some { (m.putReg rd w).next with tape := rest }
    | [] => none
  | .inputWrite _ => some m.next
  | .delegate k =>
    (Delegation.effect k (m.reg 10) (m.reg 11) (m.reg 12) (get m.ram)).bind m.apply

private theorem pc_eq (image : ByteArray) (m : Machine) : (view image m).pc = m.pc := rfl

private theorem jump_eq (image : ByteArray) (m : Machine) (p : Word) :
    (m.jump p).map (view image) = (view image m).jumpAligned p := by
  unfold Machine.jump State.jumpAligned
  split <;> rfl

private theorem link_eq (image : ByteArray) (m : Machine) (p : Word) (rd : Reg) :
    ((m.jump p).map (·.putReg rd (m.pc+4))).map (view image) =
      ((view image m).jumpAligned p).map (·.setReg rd (m.pc+4)) := by
  rw [← jump_eq]
  cases m.jump p <;> simp only [Option.map_none,Option.map_some,set_eq]

private theorem tape_eq (image : ByteArray) (m : Machine) (ws : List Word) :
    view image {m with tape := ws} = {view image m with input := ws} := rfl

theorem execute_exact (image : ByteArray) (m : Machine) (i : Instr) :
    (execute image m i).map (view image) = RV.exec (view image m) i := by
  cases i <;> simp only [execute,RV.exec,reg_eq,pc_eq,Option.map_some,
    next_eq,set_eq,link_eq]
  case branch =>
    rw [apply_ite (Option.map _)]
    simp only [jump_eq,Option.map_some,next_eq]
    rfl
  case load =>
    simp only [apply_ite (Option.map _),Option.map_some,Option.map_none,next_eq,set_eq]
    rfl
  case store =>
    simp only [apply_ite (Option.map _),Option.map_some,Option.map_none,next_eq,store_eq]
    rfl
  case inputRead =>
    rw [show (view image m).input = m.tape by rfl]
    cases m.tape <;> simp only [Option.map_none,Option.map_some,tape_eq,next_eq,set_eq]
  case delegate =>
    rw [show (view image m).delegationRAM = get m.ram by rfl]
    cases Delegation.effect _ _ _ _ _ <;>
      simp only [Option.bind_some,Option.bind_none,Option.map_none,apply_eq]

/-- The Group4 vector always comes from the pre-instruction state. -/
def scatter (p : SHA4.Caller.Layout) (w : SHA4.Caller.Words) (m : Machine) : Nat → Machine
  | 0 => m
  | n+1 =>
    let prev := scatter p w m n
    if h : n < 24 then prev.store (Execution.ptr p ⟨n,h⟩) (w ⟨n,h⟩) 4 else prev

private theorem scatter_eq (image : ByteArray) (p : SHA4.Caller.Layout)
    (w : SHA4.Caller.Words) (m : Machine) (n : Nat) :
    view image (scatter p w m n) = Execution.prefixState p w (view image m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scatter,Execution.prefixState]
    split
    · rw [store_eq,ih]
    · exact ih

def dispatch (image : ByteArray) (m : Machine) : Descriptor → Option Machine
  | .inherited i => execute image m i
  | .sha256Group4 =>
    let u := view image m
    if Execution.allowed u (2^30) then
      some (scatter (Execution.layout u) (Execution.updates u) m 24).next
    else none

theorem dispatch_exact (image : ByteArray) (m : Machine) (i : Descriptor) :
    (dispatch image m i).map (view image) = Execution.exec (2^30) (view image m) i := by
  cases i with
  | inherited i => exact execute_exact image m i
  | sha256Group4 =>
    simp only [dispatch,Execution.exec,Execution.post]
    split
    · rw [Option.map_some,next_eq,scatter_eq]
    · rfl

/-- Cache complete aligned instruction words. A fetch in the rest of the
ROM uses the identical zero-extending byte reader. -/
def decoded (image : ByteArray) (pc : Word) :=
  Group4.decode full (RV.read (Group4.Guest.rom image) pc 4)

structure Code where
  image : ByteArray
  insn : Word → Option Descriptor
  exactAt : ∀ pc : Word, pc.toNat % 4 = 0 → insn pc = decoded image pc

def compile (image : ByteArray) : Code :=
  let a := Vector.ofFn fun i : Fin (image.size / 4) =>
    decoded image (BitVec.ofNat 32 (i.val * 4))
  ⟨image,fun pc => if h : pc.toNat / 4 < image.size / 4 then a[pc.toNat / 4] else decoded image pc,
    by
      intro pc align
      split
      · simp only [a,Vector.getElem_ofFn]
        congr 1
        rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero align),BitVec.ofNat_toNat]
        simp
      · rfl⟩

def step (c : Code) (m : Machine) : Option Machine :=
  if m.pc.toNat % 4 = 0 ∧ m.pc.toNat + 4 ≤ ROM_END then
    (c.insn m.pc).bind (dispatch c.image m)
  else none

theorem step_exact (c : Code) (m : Machine) :
    (step c m).map (view c.image) = Execution.step (2^30) (view c.image m) := by
  rw [step,Execution.step]
  simp only [pc_eq,Execution.fetch_ok]
  split
  · rename_i h
    rw [c.exactAt m.pc h.1]
    change ((decoded c.image m.pc).bind _).map _ =
      (decoded c.image m.pc).bind (Execution.exec (2^30) (view c.image m))
    cases decoded c.image m.pc with
    | none => rfl
    | some d => exact dispatch_exact _ _ _
  · rfl

def run (c : Code) : Nat → Machine → Option Machine
  | 0, m => some m
  | n+1, m =>
    match step c m with
    | none => none
    | some u => run c n u

theorem run_exact (c : Code) (n : Nat) (m : Machine) :
    (run c n m).map (view c.image) = Exit.run n (view c.image m) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [run,Exit.run,← step_exact]
    cases step c m with
    | none => rfl
    | some u => exact ih u

theorem from_boot (c : Code) (n : Nat) (ws : List Word) :
    (run c n (start ws)).map (view c.image) = Exit.run n (Exit.boot c.image ws) := by
  rw [run_exact,boot_exact]

/-- Stop before executing the target instruction, also checking the PC
at the last permitted state. The accumulator is for tail recursion. -/
def seek (c : Code) (target : Word) : Nat → Nat → Machine → Option (Nat × Machine)
  | 0, i, m => if m.pc = target then some (i,m) else none
  | k+1, i, m =>
    if m.pc = target then some (i,m)
    else match step c m with
         | none => none
         | some u => seek c target k (i+1) u

theorem seek_sound {c : Code} {pc : Word} {fuel i j : Nat}
    (ok : seek c pc fuel i s = some (j,t)) :
    i ≤ j ∧ j ≤ i+fuel ∧ t.pc = pc ∧ run c (j-i) s = some t := by
  induction fuel generalizing i s with
  | zero =>
    rw [seek] at ok
    split at ok
    · cases Option.some.inj ok
      simp_all only [Nat.le_refl,Nat.sub_self,Nat.add_zero,run,and_self]
    · contradiction
  | succ k ih =>
    rw [seek] at ok
    split at ok
    · rename_i hit
      cases Option.some.inj ok
      exact ⟨by omega,by omega,hit,by rw [Nat.sub_self]; rfl⟩
    · cases h : step c s with
      | none => simp [h] at ok
      | some u =>
        rw [h] at ok
        obtain ⟨a,b,p,r⟩ := ih ok
        refine ⟨by omega,by omega,p,?_⟩
        rw [show j-i = (j-(i+1))+1 by omega,run,h]
        exact r

/-- Start with unmodified guest boot, including empty RAM, not with a
deserialized mid-execution state. -/
def beginBody (c : Code) (f : Metadata.Fields) (rest : List Word) :=
  run c 86708 (start (Boot.batchHeader ++ Metadata.reply f rest))

def reach (c : Code) (fuel : Nat) (f : Metadata.Fields) (rest : List Word) :=
  (beginBody c f rest).bind (seek c 0x35294 fuel 0)

theorem begin_exact (c : Code) (f : Metadata.Fields) (rest : List Word)
    (ok : HistoryProjection.imageOK c.image) (enough : 2048 ≤ rest.length) :
    (beginBody c f rest).map (view c.image) =
      some (HistoryProjection.checkpoint c.image f rest) := by
  rw [beginBody,from_boot,HistoryProjection.fromBoot ok enough]

theorem body_exact (c : Code) (f : Metadata.Fields) (rest : List Word)
    (ok : HistoryProjection.imageOK c.image) (enough : 2048 ≤ rest.length) (n : Nat) :
    ((beginBody c f rest).bind (run c n)).map (view c.image) =
      Exit.run n (HistoryProjection.checkpoint c.image f rest) := by
  obtain ⟨u,h,e⟩ := Option.map_eq_some_iff.mp (begin_exact c f rest ok enough)
  rw [h,Option.bind_some,run_exact,e]

variable {c : Code} {n budget : Nat} {bs : Buf} {b : Batch}

private theorem seek_complete {pc : Word} (steps : run c n s = some t)
    (endPC : t.pc = pc) (le : n ≤ budget) (i : Nat) :
    ∃ j u k, seek c pc budget i s = some (j,u) ∧ run c k u = some t := by
  induction n generalizing s budget i with
  | zero =>
    have eq : s = t := Option.some.inj steps
    subst s
    exact ⟨i,t,0,by cases budget <;> rw [seek,ite_eq_left endPC],rfl⟩
  | succ n ih =>
    cases budget with
    | zero => omega
    | succ k =>
      by_cases atPC : s.pc = pc
      · exact ⟨i,s,n+1,by rw [seek,ite_eq_left atPC],steps⟩
      rw [run] at steps
      cases h : step c s with
      | none => simp [h] at steps
      | some v =>
        rw [h] at steps
        obtain ⟨j,u,d,r,post⟩ := ih (s := v) steps (budget := k) (by omega) (i+1)
        exact ⟨j,u,d,by rw [seek,ite_eq_right atPC,h]; exact r,post⟩

/-- The first visit to the terminal PC suffices even for a budget larger
than the actual runtime. The instruction at that PC is checked separately. -/
def haltRun (c : Code) (budget : Nat) (bs : Buf) : Option (Nat × Machine) :=
  (wordsOf bs).bind fun ws => seek c Exit.halt budget 0 (start ws)

theorem halt_sound (hit : haltRun c budget bs = some (n,t)) :
    n ≤ budget ∧ t.pc = Exit.halt ∧
    ∃ ws, bytesOf ws = bs ∧ Exit.run n (Exit.boot c.image ws) = some (view c.image t) := by
  obtain ⟨ws,parse,trace⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,le,pc,steps⟩ := seek_sound trace
  rw [Nat.sub_zero] at steps
  rw [Nat.zero_add] at le
  exact ⟨le,pc,ws,NC4.Sparse.bytes_words parse,by rw [← from_boot c,steps]; rfl⟩

private theorem stopped_before {k : Nat} (steps : run c k s = some t)
    (pc : s.pc = Exit.halt) (done : Exit.fullOutput (view c.image t) b) :
    Exit.fullOutput (view c.image s) b := by
  have stop : Exit.stopped (view c.image s) := by
    refine ⟨pc,?_⟩
    have eq : (view c.image s).pc = (view c.image t).pc := pc.trans done.1.1.symm
    rw [eq]
    exact done.1.2
  have rv : Exit.run k (view c.image s) = some (view c.image t) := by
    rw [← run_exact c,steps]; rfl
  have regs (i : Nat) : Exit.result (view c.image t) i = Exit.result (view c.image s) i :=
    funext fun _ => (Exit.hold stop k rv).2.1 _
  exact ⟨stop,(regs 10).symm.trans done.2.1,(regs 18).symm.trans done.2.2⟩

/-- Exact criterion on arbitrary input bytes. No one-block format or
successful decode is assumed. This also covers a shorter stopping time
than the requested budget without executing the self-loop many times. -/
theorem halt_iff :
    Boot.InputExecution c.image text budget bs b ↔
      Group4.Guest.accepts c.image text = true ∧
      ∃ j u, haltRun c budget bs = some (j,u) ∧ Exit.fullOutput (view c.image u) b := by
  constructor
  · rintro ⟨inv,ws,n,v,bytes,le,ran,done⟩
    rw [← from_boot c] at ran
    obtain ⟨t,h,eq⟩ := Option.map_eq_some_iff.mp ran
    subst v
    obtain ⟨j,u,k,r,tail⟩ := seek_complete h (pc := Exit.halt) done.1.1 le 0
    exact ⟨inv,j,u,by rw [haltRun,← bytes,NC4.Sparse.words_bytes,Option.bind_some]; exact r,
      stopped_before (c := c) tail (seek_sound r).2.2.1 done⟩
  · rintro ⟨inv,j,u,hit,done⟩
    obtain ⟨le,_,ws,bytes,ran⟩ := halt_sound hit
    exact ⟨inv,ws,j,view c.image u,bytes,le,ran,done⟩

def low (c : Code) (m : Machine) := bytesOf (List.ofFn (Exit.result (view c.image m) 10))

def outputOK (c : Code) (m : Machine) (expected : Buf) : Bool :=
  let u := view c.image m
  Exit.successPC u && low c m == expected && List.ofFn (Exit.result u 18) == List.ofFn blank

theorem output_iff :
    outputOK c s (outputBytes b) = true ↔ Exit.fullOutput (view c.image s) b := by
  simp only [outputOK,Bool.and_eq_true,beq_iff_eq,Exit.successPC_iff,low,outputBytes_eq]
  constructor
  · rintro ⟨⟨h,lo⟩,hi⟩
    exact ⟨h,Exit.result_of_bytes lo.symm,NativeChain.Boundary.ofFn_eq hi⟩
  · rintro ⟨h,lo,hi⟩
    exact ⟨⟨h,by rw [lo,regs_bytes]⟩,by rw [hi]⟩

def check (c : Code) (text : ByteArray) (budget : Nat) (bs expected : Buf) : Bool :=
  Group4.Guest.accepts c.image text &&
    ((haltRun c budget bs).map (fun x => outputOK c x.2 expected)).getD false

theorem check_iff :
    check c text budget bs (outputBytes b) = true ↔ Boot.InputExecution c.image text budget bs b := by
  rw [check,Bool.and_eq_true,halt_iff]
  cases haltRun c budget bs with
  | none => simp
  | some z =>
    obtain ⟨j,u⟩ := z
    simp [output_iff]

theorem host_iff {host : Buf} (eq : outputBytes b = host) :
    check c text budget bs host = true ↔ Boot.InputExecution c.image text budget bs b := by
  rw [← eq,check_iff]

/-- A route witness is produced by the search itself. The caller does
not supply a PC, an intermediate machine or a step-count hint. -/
structure Report where
  middle : Nat
  copy : Machine
  last : Machine

def replay (c : Code) (text : ByteArray) (budget : Nat) (bs : Buf) : Option Report := do
  if !(Group4.Guest.accepts c.image text) || budget < 86840 then none else
    let (f,rest) ← HistoryProjection.inspect c.image bs
    let (n,u) ← reach c (budget - 86840) f rest
    if HistoryProjection.resumeOK (view c.image u) then
      let v ← run c 132 u
      some ⟨n,u,v⟩
    else none

variable {r : Report} {f : Metadata.Fields} {rest : List Word}

theorem reach_sound {fuel : Nat} (ok : HistoryProjection.imageOK c.image)
    (enough : 2048 ≤ rest.length) (hit : reach c fuel f rest = some (n,s)) :
    n ≤ fuel ∧ s.pc = 0x35294 ∧
    Exit.run n (HistoryProjection.checkpoint c.image f rest) = some (view c.image s) := by
  obtain ⟨u,pre,search⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,le,pc,ran⟩ := seek_sound search
  rw [Nat.zero_add] at le
  rw [Nat.sub_zero] at ran
  refine ⟨le,pc,?_⟩
  rw [← body_exact c f rest ok enough n,pre,Option.bind_some,ran]
  rfl

/-- The open R6 step equality is now a conclusion for the concrete input
and the actual pre-copy state. The final report also contains the state
computed by continuing the same fast machine for 132 more instructions. -/
theorem linked (hit : replay c text budget bs = some r) :
    Group4.Guest.accepts c.image text = true ∧ 86708 + r.middle + 132 ≤ budget ∧
    HistoryProjection.resumeOK (view c.image r.copy) = true ∧
    Exit.run 132 (view c.image r.copy) = some (view c.image r.last) ∧
    ∃ f rest, HistoryProjection.inspect c.image bs = some (f,rest) ∧
      Exit.run r.middle (HistoryProjection.checkpoint c.image f rest) =
        some (view c.image r.copy) := by
  unfold replay at hit
  split at hit
  · contradiction
  · rename_i guards
    simp only [Bool.or_eq_true,Bool.not_eq_true,decide_eq_true_eq,not_or,not_lt] at guards
    simp only [Bind.bind,Option.bind_eq_some_iff,Prod.exists] at hit
    obtain ⟨f,rest,parse,n,u,reached,out⟩ := hit
    split at out
    · rename_i frame
      obtain ⟨v,tail,eq⟩ := Option.bind_eq_some_iff.mp out
      cases Option.some.inj eq
      obtain ⟨code,_,enough⟩ := HistoryProjection.inspect_sound parse
      obtain ⟨le,_,runMiddle⟩ := reach_sound code enough reached
      refine ⟨by simpa using guards.1,?_,frame,?_,f,rest,parse,runMiddle⟩
      · dsimp only
        omega
      · dsimp only
        rw [← run_exact c,tail]; rfl
    · contradiction

theorem complete (hit : replay c text budget bs = some r) :
    let u := view c.image r.copy
    let v := view c.image r.last
    (∃ ws, wordsOf bs = some ws ∧
      Exit.run (86708+r.middle+132) (Exit.boot c.image ws) = some v) ∧
    86708+r.middle+132 ≤ budget ∧
    Exit.stopped v ∧ Exit.result v 10 = HistoryProjection.source u ∧
    Exit.result v 18 = blank ∧ v.input = u.input.tail := by
  obtain ⟨_,le,frame,tail,f,rest,parse,body⟩ := linked hit
  obtain ⟨code,src,enough⟩ := HistoryProjection.inspect_sound parse
  have all := Exit.run_join (HistoryProjection.fromBoot code enough f) body
  obtain ⟨v,h,post⟩ := HistoryProjection.terminal code (Exit.run_rom all) frame
  rw [tail,Option.some.injEq] at h
  subst v
  exact ⟨⟨_,by rw [← JobTape.split_iff.mp src,NC4.Sparse.words_bytes],Exit.run_join all tail⟩,
    le,post⟩

/-- No output comparison participates in selecting the run. The supplied
batch can be the independent reconstructed host batch. -/
theorem replay_iff (hit : replay c text budget bs = some r) :
    Boot.InputExecution c.image text budget bs b ↔ outputBytes b = low c r.last := by
  obtain ⟨inv,le,frame,_,f,rest,parse,body⟩ := linked hit
  obtain ⟨code,src,enough⟩ := HistoryProjection.inspect_sound parse
  have lo := (complete hit).2.2.2.1
  rw [HistoryProjection.source_iff code inv enough src le body frame,low,lo]

/-- Return the exact positive premise used by R6 correspondence,
including its concrete middle length. -/
theorem projected (hit : replay c text budget bs = some r)
    (agree : outputBytes b = low c r.last) :
    HistoryProjection.check c.image text budget bs b r.middle = true := by
  obtain ⟨inv,le,frame,_,f,rest,parse,body⟩ := linked hit
  rw [low,(complete hit).2.2.2.1] at agree
  rw [HistoryProjection.check,Bool.and_eq_true]
  refine ⟨inv,?_⟩
  rw [parse]
  change HistoryProjection.checkBody _ _ _ _ _ _ = true
  rw [HistoryProjection.checkBody,ite_eq_left le,body,Option.map_some,Option.getD_some]
  exact Bool.and_eq_true_iff.mpr ⟨frame,beq_iff_eq.mpr agree⟩

/-- Search is stable at every budget covering the discovered first hit. -/
theorem seek_stable {pc : Word} {i j fuel k : Nat}
    (hit : seek c pc fuel i s = some (j,t)) (enough : j ≤ i + k) :
    seek c pc k i s = some (j,t) := by
  induction fuel generalizing i k s with
  | zero =>
    rw [seek] at hit
    split at hit
    · rename_i eq
      cases k <;> rw [seek,ite_eq_left eq] <;> exact hit
    · contradiction
  | succ n ih =>
    rw [seek] at hit
    split at hit
    · rename_i eq
      cases k <;> rw [seek,ite_eq_left eq] <;> exact hit
    · rename_i miss
      cases h : step c s with
      | none => simp [h] at hit
      | some u =>
        rw [h] at hit
        have lower := (seek_sound (s := u) (i := i+1) hit).1
        cases k with
        | zero => omega
        | succ k =>
          rw [seek,ite_eq_right miss,h]
          exact ih (s := u) (i := i+1) hit (by omega)

theorem halt_stable {limit : Nat} (hit : haltRun c limit bs = some (n,t)) (le : n ≤ budget) :
    haltRun c budget bs = some (n,t) := by
  obtain ⟨ws,dec,found⟩ := Option.bind_eq_some_iff.mp hit
  exact Option.bind_eq_some_iff.mpr ⟨ws,dec,seek_stable found (by omega)⟩

/-- One successful search determines bounded execution for *every* budget
and every proposed batch. No output or tape-exhaustion premise is needed. -/
theorem threshold {limit : Nat} (hit : haltRun c limit bs = some (n,t)) :
    Boot.InputExecution c.image text budget bs b ↔
      Group4.Guest.accepts c.image text = true ∧ n ≤ budget ∧
        outputOK c t (outputBytes b) = true := by
  rw [halt_iff,output_iff]
  constructor
  · rintro ⟨inv,j,u,other,done⟩
    have h := halt_stable hit (budget := n+j) (by omega)
    have h' := halt_stable other (budget := n+j) (by omega)
    have eq := Option.some.inj (h.symm.trans h')
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨inv,(halt_sound other).1,done⟩
  · rintro ⟨inv,le,done⟩
    exact ⟨inv,n,t,halt_stable hit le,done⟩

/-- A stricter diagnostic for a complete capture. The model itself does
not require an empty tail, so this is separate from `check`. -/
def measure (c : Code) (text : ByteArray) (limit : Nat) (bs expected : Buf) : Option Nat := do
  if Group4.Guest.accepts c.image text then
    let (n,m) ← haltRun c limit bs
    if m.tape.isEmpty && outputOK c m expected then some n else none
  else none

theorem measured {limit : Nat} {host : Buf} (pass : measure c text limit bs host = some n)
    (eq : outputBytes b = host) :
    n ≤ limit ∧
    (∀ k, Boot.InputExecution c.image text k bs b ↔ n ≤ k) ∧
    ∃ ws v, wordsOf bs = some ws ∧ Exit.run n (Exit.boot c.image ws) = some v ∧
      Exit.fullOutput v b ∧ v.input = [] := by
  subst host
  unfold measure at pass
  split at pass
  · rename_i inv
    obtain ⟨⟨j,m⟩,found,ok⟩ := Option.bind_eq_some_iff.mp pass
    dsimp only at ok
    split at ok
    · rename_i good
      cases Option.some.inj ok
      obtain ⟨emptyTail,output⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨le,_,ws,bytes,ran⟩ := halt_sound found
      refine ⟨le,fun k => ?_,ws,view c.image m,by rw [← bytes,NC4.Sparse.words_bytes],
        ran,output_iff.mp output,List.isEmpty_iff.mp emptyTail⟩
      rw [threshold found,and_iff_right inv,and_iff_left output]
    · contradiction
  · contradiction

section History
open NativeChain.Boundary (payload)
open V33.NativeRoute.Finalized (Provider guestBatch)

variable {α J K : Type} [DecidableEq J] {job : Scenario J K} {plan : Plan J}
  {rs : List (Chronology.Record J)} {g : GuestInput.Data} {p : Provider}
  {o : HistoryRead.Observation α} {ticket : WorkStops.CPU.Reservation.Output α}
  {h : ReleaseStream.History} {d : ReleaseStream.Report}

/-- The captured Core value is key first, then statement. Only its
second half is compared with the guest's lower register bank. -/
theorem history_data (seen : HistoryRead.check job plan rs g p o = some (ticket,h,d)) :
    let j := guestBatch o.call.old o.call.pending
    o.call.tapeLE = g.raw ∧ d.value.drop 32 = outputBytes j ∧
      d.pair = (regs key,regs (outputStatement j)) := by
  obtain ⟨_,_,bo,_,cpu,_⟩ := HistoryRead.checks seen
  obtain ⟨_,_,_,_,tape,_,_,_,_,_,batch⟩ := HistoryRead.batch bo
  obtain ⟨_,_,_,_,_,_,_,record⟩ := HistoryRead.cpu_checked cpu
  obtain ⟨_,id,claim,_⟩ := ReleaseStream.validate_iff.mp (ReleaseStream.cpu_checked record).1
  rw [batch] at claim
  refine ⟨tape,claim,Prod.ext id ?_⟩
  have split : payload d.tr.answer.digest d.tr.answer.statement =
      bytesOf (List.ofFn d.tr.answer.digest) ++ bytesOf (List.ofFn d.tr.answer.statement) :=
    List.flatMap_append
  rw [ReleaseStream.Report.value,NativeRoute.copy_exact,split,
    List.drop_left' (NativeRoute.digest_length _),outputBytes_eq,← regs_bytes] at claim
  have words := congrArg wordsOf claim
  rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes] at words
  exact NativeChain.Boundary.ofFn_eq (Option.some.inj words)

/-- R5's execution predicate on the actual returned pair is decidable by
replay from the call bytes. The recorded verifier return alone cannot be
used to infer that the guest executed. -/
theorem history_iff (seen : HistoryRead.check job plan rs g p o = some (ticket,h,d)) :
    check (compile g.image) g.text g.budget o.call.tapeLE (d.value.drop 32) = true ↔
      GuestInput.runs g d.pair.2 := by
  obtain ⟨tape,eq,pair⟩ := history_data seen
  rw [tape,eq,pair,check_iff]
  exact (GuestInput.input_iff g _).symm

/-- Closed-tape variant. Now even the step count and the exact end of
the input are derived, on the same decoded `g.tape` as the launch. -/
theorem history_run (seen : HistoryRead.check job plan rs g p o = some (ticket,h,d))
    (pass : measure (compile g.image) g.text g.budget o.call.tapeLE (d.value.drop 32) = some n) :
    let j := guestBatch o.call.old o.call.pending
    GuestInput.runs g d.pair.2 ∧ n ≤ g.budget ∧
    (∀ k, Boot.InputExecution g.image g.text k o.call.tapeLE j ↔ n ≤ k) ∧
    ∃ v, Exit.run n (Exit.boot g.image g.tape) = some v ∧ Exit.stopped v ∧
      Exit.result v 10 = d.pair.2 ∧ Exit.result v 18 = blank ∧ v.input = [] := by
  obtain ⟨tape,eq,pair⟩ := history_data seen
  obtain ⟨le,bounds,ws,v,decoded,ran,stop,emptyTail⟩ := measured pass eq.symm
  rw [tape,g.decoded,Option.some.injEq] at decoded
  subst ws
  rw [pair]
  refine ⟨(GuestInput.input_iff g _).mpr ?_,le,bounds,v,ran,stop.1,stop.2.1,stop.2.2,emptyTail⟩
  rw [← tape]
  exact (bounds _).mpr le

end History

/-- The CSR words seen along a successful path, in instruction order.
The decoder reads ROM at the current PC. Ordinary memory accesses, CSR
writes, delegations and Group4 calls contribute no tape words. -/
def takeInput (a : State) : Descriptor → List Word
  | .inherited i => a.input.take i.readsInput.toNat
  | .sha256Group4 => []

inductive Reads : Nat → State → List Word → State → Prop
  | done (a : State) : Reads 0 a [] a
  | more {n : Nat} {a u v : State} {d : Descriptor} {xs : List Word}
      (loaded : Group4.decode full (RV.read a.rom a.pc 4) = some d)
      (one : Execution.step (2^30) a = some u) (rest : Reads n u xs v) :
      Reads (n+1) a (takeInput a d ++ xs) v

private theorem read_step {a u : State} {d : Descriptor}
    (loaded : Group4.decode full (RV.read a.rom a.pc 4) = some d)
    (one : Execution.step (2^30) a = some u) :
    a.input = takeInput a d ++ u.input := by
  rw [Execution.step,loaded,Option.bind_some] at one
  split at one
  · cases d with
    | inherited i =>
      rw [takeInput,Boot.instruction_input (i := i) one,List.take_append_drop]
    | sha256Group4 =>
      rw [Execution.exec] at one
      split at one
      · rename_i ok
        rw [← Option.some.inj one,takeInput,List.nil_append,(Execution.post_frame ok).2.2.2.1]
      · contradiction
  · contradiction

theorem trace_exists {a v : State} (ran : Exit.run n a = some v) :
    ∃ ys, Reads n a ys v ∧ a.input = ys ++ v.input := by
  induction n generalizing a with
  | zero =>
    rw [Exit.run,Option.some.injEq] at ran
    subst a
    exact ⟨[],.done _,rfl⟩
  | succ n ih =>
    obtain ⟨u,one,tail⟩ := Option.bind_eq_some_iff.mp ran
    have fetched := one
    rw [Execution.step] at fetched
    split at fetched
    · obtain ⟨d,loaded,_⟩ := Option.bind_eq_some_iff.mp fetched
      obtain ⟨ys,witness,h⟩ := ih tail
      exact ⟨_,.more loaded one witness,by rw [read_step loaded one,h,List.append_assoc]⟩
    · contradiction

theorem read_exact {a v : State} {xs : List Word} :
    Reads n a xs v ↔ Exit.run n a = some v ∧ a.input = xs ++ v.input := by
  constructor
  · intro witness
    induction witness with
    | done => exact ⟨rfl,rfl⟩
    | more loaded one _ ih =>
      refine ⟨by rw [Exit.run,one,Option.bind_some,ih.1],?_⟩
      rw [read_step loaded one,ih.2,List.append_assoc]
  · rintro ⟨ran,eq⟩
    obtain ⟨ys,witness,h⟩ := trace_exists ran
    rw [List.append_cancel_right (eq.symm.trans h)]
    exact witness

private theorem byte_count (ws : List Word) : (bytesOf ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (NC4.Sparse.le x ++ bytesOf xs).length = _
    rw [List.length_append,show (NC4.Sparse.le x).length = 4 from rfl,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- Even if the supplied tape has an extra tail, the middle reads just
the indicated bytes. The terminal CSR reads exactly the following zero.
A full 15,544-byte sample with no tail therefore has 1,788 middle reads. -/
theorem middle_reads (hit : replay c text budget bs = some r) :
    r.copy.tape = 0 :: r.last.tape ∧
    ∃ f rest xs, HistoryProjection.inspect c.image bs = some (f,rest) ∧
      Reads r.middle (HistoryProjection.checkpoint c.image f rest) xs (view c.image r.copy) ∧
      Reads 132 (view c.image r.copy) [0] (view c.image r.last) ∧
      bs.drop 8388 = bytesOf (xs ++ 0 :: r.last.tape) ∧
      bs.length - 8388 = 4 * (xs.length + 1 + r.last.tape.length) := by
  obtain ⟨_,_,frame,tail,f,rest,parse,body⟩ := linked hit
  obtain ⟨ok,src,enough⟩ := HistoryProjection.inspect_sound parse
  have last : r.last.tape = r.copy.tape.tail := (complete hit).2.2.2.2.2
  have hd : r.copy.tape.head? = some 0 := eq_of_beq (Bool.and_eq_true_iff.mp frame).2
  have finalWord : r.copy.tape = 0 :: r.last.tape := by
    rw [last]
    cases h : r.copy.tape with
    | nil => rw [h] at hd; contradiction
    | cons w ws =>
      rw [h,List.head?_cons,Option.some.injEq] at hd
      rw [hd]; rfl
  have endRead : Reads 132 (view c.image r.copy) [0] (view c.image r.last) :=
    read_exact.mpr ⟨tail,finalWord⟩
  obtain ⟨xs,reads,consume⟩ := trace_exists body
  have bytes := (HistoryProjection.remaining ok enough src).symm
  rw [consume,show (view c.image r.copy).input = 0 :: r.last.tape from finalWord] at bytes
  refine ⟨finalWord,f,rest,xs,parse,reads,endRead,bytes,?_⟩
  have len := congrArg List.length bytes
  rw [List.length_drop,byte_count,List.length_append,List.length_cons] at len
  omega

#print axioms get_put
#print axioms write_exact
#print axioms boot_exact
#print axioms execute_exact
#print axioms dispatch_exact
#print axioms step_exact
#print axioms run_exact
#print axioms from_boot
#print axioms seek_sound
#print axioms begin_exact
#print axioms body_exact
#print axioms halt_sound
#print axioms halt_iff
#print axioms output_iff
#print axioms check_iff
#print axioms host_iff
#print axioms reach_sound
#print axioms linked
#print axioms complete
#print axioms replay_iff
#print axioms projected
#print axioms seek_stable
#print axioms halt_stable
#print axioms threshold
#print axioms measured
#print axioms history_data
#print axioms history_iff
#print axioms history_run
#print axioms trace_exists
#print axioms read_exact
#print axioms middle_reads

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.GuestRun
