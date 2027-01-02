import NativeFinalizedLink
import CountChildStore
import GuestMetadataStatement
import Proven.KernelRfl

/-!
FF09, one-block registered guest. Two instruction sequences on the same RV
machine reduce the remaining bounded execution obligation. The earlier one
runs from boot through the 256 groups of eight input words. The later one
starts after the body has produced its result and includes its final CSR
read, the return through the caller, the stores and the exit loop.

The code lists name actual executed PCs in app.bin. The loader and inventory
checks, the fixed input, the budget and the intervening computation matter.
The statement at the later cut must be independently established. There is
no inference of an RV run from proof acceptance.
-/
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2800000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.HistoryProjection
open RV V33.Guest V33.Guest.Exit V33.Guest.Boot
open V33.Guest.Metadata (Fields afterFields reply metadataOK restored restored_eq)
open NativeChain (Digest blank)
open NC4.Sparse (bytesOf wordsOf)

variable {image text : ByteArray} {s t : State} {b : Batch} {budget : Nat}

/-- From the first load after the final delegated operation to the
instruction immediately before the 31-step success tail. -/
def deliver : Program :=
  block 0x035294 [0x28092503, 0x28492583, 0x28892683, 0x28c92703, 0x29092783,
    0x29492803, 0x29892883, 0x29c92283, 0x00105337, 0xf8030313,
    0x00610333, 0x08a32023, 0x08b32223, 0x08d32423, 0x08e32623,
    0x08f32823, 0x09032a23, 0x09132c23, 0x08532e23, 0x40000537,
    0x7c051073, 0x7c061073, 0x7c001573, 0x3a051663, 0x09032503,
    0x09432583, 0x09832603, 0x09c32683, 0x08032703, 0x08432783,
    0x08832803, 0x08c32883, 0x0fc12283, 0x00a2a823, 0x00b2aa23,
    0x00c2ac23, 0x00d2ae23, 0x00e2a023, 0x00f2a223, 0x0102a423,
    0x0112a623, 0x81040113, 0x7ec12083, 0x7e812403, 0x7e412483,
    0x7e012903, 0x7dc12983, 0x7d812a03, 0x7d412a83, 0x7d012b03,
    0x7cc12b83, 0x7c812c03, 0x7c412c83, 0x7c012d03, 0x7bc12d83,
    0x7f010113, 0x00008067] ++
  block 0x08002c [0x00810513, 0x790700ef] ++
  block 0x0f07c0 [0xff010113, 0x00112623, 0x00812423, 0x01010413, 0x7652b0ef] ++
  block 0x11c734 [0xfb010113, 0x04112623, 0x04812423, 0x05010413, 0x00052583,
    0x00452603, 0x00852683, 0x00c52703, 0x02012c23, 0x02012e23,
    0x04012023, 0x04012223, 0x00b12423, 0x00c12623, 0x00d12823,
    0x00e12a23, 0x01052583, 0x01452603, 0x01852683, 0x01c52503,
    0x02012423, 0x02012623, 0x02012823, 0x02012a23, 0x00b12c23,
    0x00c12e23, 0x02d12023, 0x02a12223, 0x00810513, 0x004000ef,
    0xff010113, 0x00112623, 0x00812423, 0x01010413, 0x00050293,
    0x0240e337, 0xb7830313]

def source (s : State) : Digest :=
  fun i => RV.read s.mem (BitVec.ofNat 32 (0x2379600 + 4*i.val)) 4

def slots : List Word :=
  [0x22f8cfc,0x22f8cfd,0x22f8cfe,0x22f8cff,0x23fffac,0x23fffad,0x23fffae,0x23fffaf]

/-- Saved result pointer 0x23fffb8 and return address 0x8002c, both LE. -/
def saved : Buf := [0xb8,0xff,0x3f,2,0x2c,0,8,0]

def resumeOK (s : State) : Bool :=
  s.pc == 0x35294 && s.getReg 2 == 0x22f8c00 && s.getReg 8 == 0x23fffb0 &&
    s.getReg 18 == 0x2379380 && slots.map s.mem == saved && s.input.head? == some 0

private def normalizeExit (s : State) : State :=
  { s with
    pc := 0x35294
    input := 0 :: s.input.tail
    regFile := fun i => if i = 2 then 0x22f8c00 else if i = 8 then 0x23fffb0
      else if i = 18 then 0x2379380 else s.regFile i
    mem := fun a => if a = 0x22f8cfc then 0xb8 else if a = 0x22f8cfd then 0xff
      else if a = 0x22f8cfe then 0x3f else if a = 0x22f8cff then 2
      else if a = 0x23fffac then 0x2c else if a = 0x23fffad then 0
      else if a = 0x23fffae then 8 else if a = 0x23fffaf then 0 else s.mem a }

private theorem restoreExit (ok : resumeOK s) : normalizeExit s = s := by
  simp only [resumeOK,Bool.and_eq_true,beq_iff_eq,slots,saved,List.map_cons,List.map_nil,
    List.cons.injEq] at ok
  obtain ⟨⟨⟨⟨⟨pc,sp⟩,fp⟩,ptr⟩,mem⟩,inp⟩ := ok
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,_⟩ := mem
  have reg : (normalizeExit s).regFile = s.regFile := by
    funext i
    simp only [normalizeExit]
    split_ifs
    · subst i; exact sp.symm
    · subst i; exact fp.symm
    · subst i; exact ptr.symm
    · rfl
  have ram : (normalizeExit s).mem = s.mem := by
    funext a
    simp only [normalizeExit]
    split_ifs <;> first | rfl | (subst a; symm; assumption)
  have tape : 0 :: s.input.tail = s.input := by
    cases h : s.input <;> simp [h] at inp ⊢
    exact inp.symm
  change { s with
    pc := 0x35294
    input := 0 :: s.input.tail
    regFile := (normalizeExit s).regFile
    mem := (normalizeExit s).mem } = s
  rw [reg,ram,tape,← pc]

private def resultView (s : State) :=
  (s.pc,s.getReg 5,s.getReg 6,List.ofFn (blockAt s 5 0),List.ofFn (blockAt s 5 32),s.input)

private def carried (w : Word) := restored ((w.setWidth (8*4)).signExtend 32)

private theorem deliveryTrace (s : State) :
    (Boot.replay deliver (normalizeExit s)).map resultView =
      some (enter,0x23fff58,((0x240e000 : Word) + 0xfffffb78),List.ofFn (source s),List.ofFn blank,s.input.tail) := by
  have trace : (Boot.replay deliver (normalizeExit s)).map resultView =
      some (enter,0x23fff58,((0x240e000 : Word) + 0xfffffb78),
        (List.ofFn (source s)).map (fun w => carried (carried (carried w))),
        List.ofFn blank,s.input.tail) := by kernel_rfl
  have ident : (fun w => carried (carried (carried w))) = id := by
    funext w
    have once (w : Word) : carried w = w := by
      unfold carried
      rw [restored_eq]
      change (w.setWidth 32).signExtend 32 = _
      simp
    rw [once,once,once]
    rfl
  rw [ident,List.map_id] at trace
  exact trace

/-- The zeroing call clears 8192 bytes. The loop head at 0x2f1b4
executes on every pass, including the last one. -/
def pushFrame : Program :=
  block 0x02f154 [0x00081537, 0xa0050513, 0x00a10533, 0x00002637, 0x00000593,
    0x00002a37, 0x0e8f10ef] ++
  Metadata.zeroHead

def popFrame := Metadata.zeroEnd ++
  block 0x02f170 [0x00000513, 0x80048913, 0xfda48593, 0xfe290913, 0xfdb48613,
    0xfd548693, 0xfd648713, 0xfd748793, 0xfd848813, 0xfd948893,
    0x02c00293, 0x00081337, 0xa1030313, 0x00610333, 0x000803b7,
    0x78038393, 0x00710db3]

def group : Program :=
  block 0x02f1b4 [0x02400393, 0x00a59463] ++
  block 0x02f1c0 [0x7c001e73, 0x00a89463] ++
  block 0x02f1cc [0x7c001ef3, 0x00a81463] ++
  block 0x02f1d8 [0x7c001f73, 0x00a79463] ++
  block 0x02f1e4 [0x7c001ff3, 0x00a71463] ++
  block 0x02f1f0 [0x7c001af3, 0x00a69463] ++
  block 0x02f1fc [0x7c001b73, 0x00549463] ++
  block 0x02f208 [0x00850513, 0x7c0013f3, 0x00a61463] ++
  block 0x02f218 [0xfe0a0a13, 0x7c001bf3, 0xffc32823, 0xffd32a23, 0xffe32c23,
    0xfff32e23, 0x01532023, 0x01632223, 0x00732423, 0x01732623,
    0x02030313, 0x00828293, 0xf60a16e3]

def loopPC (i : Nat) : Word := if i < 256 then 0x2f1b4 else 0x2f24c

def window (s : State) := (s.pc,([2,5,6,9,10,11,12,13,14,15,16,17,18,20,27] : List Reg).map s.getReg)

def normalizeStart (s : State) : State :=
  {s with pc := 0x2f154, regFile := fun i =>
    if i = 2 then 0x22f8c00 else if i = 9 then 2102 else s.regFile i}

def control (i : Nat) : List Word :=
  [0x22f8c00,BitVec.ofNat 32 (44+8*i),BitVec.ofNat 32 (0x2379610+32*i),2102,
    BitVec.ofNat 32 (8*i),2064,2065,2059,2060,2061,2062,2063,24,
    BitVec.ofNat 32 (8192-32*i),0x2379380]

def clearPC (i : Nat) : Word := if i < 128 then 0x1202f0 else 0x12033c
def clearRegs (i : Nat) : List Word :=
  [0x22f8bf0,2102,63,BitVec.ofNat 32 (0x2379600+64*i),BitVec.ofNat 32 (8192-64*i),8192]
def clearView (s : State) :=
  (s.pc,([2,9,12,13,14,20] : List Reg).map s.getReg,
    [s.mem 0x22f8bfc,s.mem 0x22f8bfd,s.mem 0x22f8bfe,s.mem 0x22f8bff],s.input)
def clearing (i : Nat) (ws : List Word) := (clearPC i,clearRegs i,([0x70,0xf1,2,0] : Buf),ws)

private def normalizeClear (s : State) (i : Nat) : State :=
  {s with pc := clearPC i
          regFile := fun j => if j = 2 then 0x22f8bf0 else if j = 9 then 2102
            else if j = 12 then 63 else if j = 13 then
            BitVec.ofNat 32 (0x2379600+64*i) else if j = 14 then BitVec.ofNat 32 (8192-64*i)
            else if j = 20 then 8192 else s.regFile j
          mem := fun a => if a = 0x22f8bfc then 0x70 else if a = 0x22f8bfd then 0xf1
            else if a = 0x22f8bfe then 2 else if a = 0x22f8bff then 0 else s.mem a }

private def branchClear (i : Nat) : Word :=
  if i < 128 then (0x120338 : Word) + 0xffffffb8 else 0x12033c

private def scratch (s : State) (i : Nat) := {normalizeClear s i with mem := s.mem}

private def raw : List Word :=
  [0x22f8c00+0xfffffff0,2102,63,0x22f8c00+(0x81000+0xfffffa00),8192,8192]
private theorem pushTrace (s : State) :
    (Boot.replay pushFrame (normalizeStart s)).map clearView = some (clearPC 0,raw,([0x70,0xf1,2,0] : Buf),s.input) := by kernel_rfl

private def lineView (u : State) :=
  (u.pc,(clearView u).2.1,[u.mem 0x22f8bfc,u.mem 0x22f8bfd,u.mem 0x22f8bfe,u.mem 0x22f8bff])
private theorem clearSteps (s : State) :
    (List.range 128).map (fun i => (Boot.replay zeroLine (scratch s i)).map lineView) =
    (List.range 128).map (fun i =>
      some (branchClear (i+1),clearRegs (i+1),
        [s.mem 0x22f8bfc,s.mem 0x22f8bfd,s.mem 0x22f8bfe,s.mem 0x22f8bff])) := by kernel_rfl

private def straight : List Word :=
  [0x22f8c00,44,0x22f8c00 + (0x81000 + 0xfffffa10),2102,
   0,2102+0xffffffda,2102+0xffffffdb,2102+0xffffffd5,2102+0xffffffd6,2102+0xffffffd7,2102+0xffffffd8,2102+0xffffffd9,
   2102+0xfffff800+0xffffffe2,8192,0x22f8c00+(0x80000+0x780)]
private theorem clearLeave (s : State) :
    (Boot.replay popFrame (normalizeClear s 128)).map (fun u => (window u,u.input)) =
      some ((loopPC 0,straight),s.input) := by kernel_rfl
private theorem straight_eq : straight = control 0 := by decide +kernel

abbrev Memory := Word → BitVec 8

def address (n : Nat) := BitVec.ofNat 32 (0x2379610+32*(n/8)) + BitVec.ofNat 32 ((2^32-16+4*(n%8))%2^32)

def fill (m : Memory) (n : Nat) : List Word → Memory
  | [] => m
  | v :: vs => fill (RV.write m (address n) v 4) (n+1) vs

private def groupFile (s : State) (i : Nat) (j : Reg) : Word :=
      if j = 2 then 0x22f8c00 else
      if j = 5 then BitVec.ofNat 32 (44+8*i) else
      if j = 6 then BitVec.ofNat 32 (0x2379610+32*i) else
      if j = 9 then 2102 else
      if j = 10 then BitVec.ofNat 32 (8*i) else
      if j = 11 then 2064 else
      if j = 12 then 2065 else
      if j = 13 then 2059 else
      if j = 14 then 2060 else
      if j = 15 then 2061 else
      if j = 16 then 2062 else
      if j = 17 then 2063 else
      if j = 18 then 24 else
      if j = 20 then BitVec.ofNat 32 (8192-32*i) else
      if j = 27 then 0x2379380 else
      s.regFile j

private def normalizeGroup (s : State) (i : Nat) (w : Digest) (rest : List Word) : State :=
  {s with pc := loopPC i, input := List.ofFn w ++ rest, regFile := groupFile s i}

private def effect (s : State) := (window s,s.input,s.mem)

/-- Check every loop index on arbitrary RAM and eight symbolic words.
The expected memory is a sequence of actual little-endian word stores. -/
def branch (i : Nat) : Word := if i < 256 then ((0x2f248 : Word) + 0xffffff6c) else 0x2f24c
private theorem blocks (s : State) (w : Digest) (rest : List Word) :
      (List.range 256).map (fun j => (Boot.replay group (normalizeGroup s j w rest)).map effect) =
      (List.range 256).map (fun j =>
        some ((branch (j+1),control (j+1)),rest,fill s.mem (8*j) (List.ofFn w))) := by kernel_rfl
private theorem address_nat {i : Nat} (hi : i ≤ 2048) :
    (address i).toNat = 0x2379600 + 4*i := by
  simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem groupTrace (s : State) (w : Digest) (rest : List Word) (i : Nat) (h : i < 256) :
    (Boot.replay group (normalizeGroup s i w rest)).map effect =
      some ((loopPC (i+1),control (i+1)),rest,fill s.mem (8*i) (List.ofFn w)) := by
  have pt : branch (i+1) = loopPC (i+1) := by
    unfold branch loopPC
    split <;> decide +kernel
  have tr := List.map_inj_left.mp (blocks s w rest) i (List.mem_range.mpr h)
  rw [pt] at tr
  exact tr

private theorem restoreGroup {i : Nat} {w : Digest} {rest : List Word}
    (win : window s = (loopPC i,control i)) (inp : s.input = List.ofFn w ++ rest) :
    normalizeGroup s i w rest = s := by
  simp only [window,control,Prod.mk.injEq,List.map_cons,List.map_nil,List.cons.injEq] at win
  obtain ⟨pc,a,b,c,d,e,f,g,h,k,l,m,n,o,p,q,_⟩ := win
  have reg : (normalizeGroup s i w rest).regFile = s.regFile := by
    funext j
    change groupFile s i j = s.regFile j
    unfold groupFile
    by_cases hit : j = 2
    · subst j; exact a.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 5
    · subst j; exact b.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 6
    · subst j; exact c.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 9
    · subst j; exact d.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 10
    · subst j; exact e.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 11
    · subst j; exact f.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 12
    · subst j; exact g.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 13
    · subst j; exact h.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 14
    · subst j; exact k.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 15
    · subst j; exact l.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 16
    · subst j; exact m.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 17
    · subst j; exact n.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 18
    · subst j; exact o.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 20
    · subst j; exact p.symm
    rw [ite_eq_right hit]
    by_cases hit : j = 27
    · subst j; exact q.symm
    rw [ite_eq_right hit]
  change { s with
    pc := loopPC i
    regFile := (normalizeGroup s i w rest).regFile
    input := List.ofFn w ++ rest } = s
  rw [reg,← inp,← pc]


private theorem one_group {i : Nat} {w : Digest} {rest : List Word} (hi : i < 256)
    (load : loaded s.rom group)
    (win : window s = (loopPC i,control i)) (inp : s.input = List.ofFn w ++ rest) :
    ∃ u, Exit.run 30 s = some u ∧ window u = (loopPC (i+1),control (i+1)) ∧
      u.input = rest ∧ u.mem = fill s.mem (8*i) (List.ofFn w) := by
  have eq := groupTrace s w rest i hi
  rw [restoreGroup win inp] at eq
  obtain ⟨u,run,post⟩ := Option.map_eq_some_iff.mp eq
  simp only [effect,Prod.mk.injEq] at post
  have step := replay_run load run
  rw [show group.length = 30 by decide +kernel] at step
  exact ⟨u,step,post⟩

private theorem fill_append (m : Memory) (n : Nat) (vs ws : List Word) :
    fill m n (vs ++ ws) = fill (fill m n vs) (n+vs.length) ws := by
  induction vs generalizing m n with
  | nil => rfl
  | cons v vs ih =>
    rw [List.cons_append,fill,ih,fill,List.length_cons]
    congr 1
    omega

private theorem earlier (m : Memory) {i n : Nat} {ws : List Word}
    (bound : n + ws.length ≤ 2048) (lt : i < n) :
    RV.read (fill m n ws) (address i) 4 = RV.read m (address i) 4 := by
  induction ws generalizing m n with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons] at bound
    have a := address_nat (i := i) (by omega)
    have c := address_nat (i := n) (by omega)
    rw [fill,ih _ (by omega) (by omega)]
    exact read_write_disjoint _ _ _ _ _ _ (by omega) (by omega) (by omega)

theorem filled (m : Memory) {n j : Nat} {ws : List Word}
    (bound : n + ws.length ≤ 2048) (hj : j < ws.length) :
    RV.read (fill m n ws) (address (n+j)) 4 = ws[j] := by
  induction ws generalizing m n j with
  | nil => contradiction
  | cons v vs ih =>
    rw [List.length_cons] at bound hj
    cases j with
    | zero =>
      rw [Nat.add_zero,fill,earlier _ (by omega) (by omega),read_write_same4]
      rfl
    | succ j =>
      rw [fill,show n+(j+1) = n+1+j by omega,List.getElem_cons_succ]
      exact ih _ (by omega) (by omega)

private theorem pack {n : Nat} (ws : List Word) (len : ws.length = n) :
    ∃ f : Fin n → Word, List.ofFn f = ws := by
  subst n
  exact ⟨ws.get,List.ofFn_get ws⟩



/-- Induction keeps the whole RAM, including bytes outside the input buffer. -/
private theorem many (s : State) (load : loaded s.rom group)
    (start : window s = (loopPC 0,control 0)) (k : Nat) (bound : k ≤ 256)
    (enough : 8*k ≤ s.input.length) :
    ∃ u, Exit.run (30*k) s = some u ∧ window u = (loopPC k,control k) ∧
      u.input = s.input.drop (8*k) ∧ u.mem = fill s.mem 0 (s.input.take (8*k)) := by
  induction k with
  | zero => exact ⟨s,rfl,start,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨u,ru,win,tape,mem⟩ := ih (by omega) (by omega)
    have inp : 8 ≤ u.input.length := by rw [tape,List.length_drop]; omega
    obtain ⟨w,words⟩ := pack (n := 8) (u.input.take 8) (by rw [List.length_take]; omega)
    have ready : u.input = List.ofFn w ++ u.input.drop 8 := by rw [words,List.take_append_drop]
    obtain ⟨v,rv,next,left,cells⟩ := one_group (by omega : k < 256)
      (by rw [run_rom ru]; exact load) win ready
    rw [Nat.mul_succ 30,Nat.mul_succ 8]
    refine ⟨v,run_join ru rv,next,?_,?_⟩
    · rw [left,tape,List.drop_drop]
    · rw [cells,words,mem,tape,List.take_add,fill_append,List.length_take,
        Nat.min_eq_left (by omega),Nat.zero_add]


/-- All executed words are checked on the same ROM as the boot path.
The static inventory in GuestInput.Data is checked independently. -/
def imageOK (image : ByteArray) : Bool :=
  let rom := V33.Group4.Guest.rom image
  metadataOK image && loaded rom pushFrame && loaded rom zeroLine &&
    loaded rom popFrame && loaded rom group && loaded rom deliver && atPC rom enter 32 == code

theorem program (ok : imageOK image) (inv : V33.Group4.Guest.accepts image text) :
    V33.NativeRoute.Execution.Program image text := by
  simp only [imageOK,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨head,_⟩,_⟩,_⟩,_⟩,_⟩,exitCode⟩ := ok
  simp only [metadataOK,Metadata.queryOK,headerOK,countOK,Bool.and_eq_true] at head
  exact ⟨inv,head.1.1.1.1.1,exitCode⟩

/-- No exit-register, alignment or padding hypothesis. The input read by
the final CSR must actually be present. Extra words need not be consumed. -/
theorem delivery (ok : imageOK image) (rom : s.rom = V33.Group4.Guest.rom image)
    (ready : resumeOK s) :
    ∃ u, Exit.run 101 s = some u ∧ u.pc = enter ∧
      u.getReg 5 = 0x23fff58 ∧ u.getReg 6 = 0x240db78 ∧
      blockAt u 5 0 = source s ∧ blockAt u 5 32 = blank ∧ u.input = s.input.tail := by
  have tr := deliveryTrace s
  rw [restoreExit ready] at tr
  obtain ⟨u,steps,post⟩ := Option.map_eq_some_iff.mp tr
  have loadedCode : loaded s.rom deliver := by
    rw [rom]
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  have run := replay_run loadedCode steps
  rw [show deliver.length = 101 by decide +kernel] at run
  simp only [resultView,Prod.mk.injEq] at post
  obtain ⟨pc,p,q,lo,hi,left⟩ := post
  exact ⟨u,run,pc,p,q.trans (by decide +kernel),NativeChain.Boundary.ofFn_eq lo,
    NativeChain.Boundary.ofFn_eq hi,left⟩

theorem terminal (ok : imageOK image) (rom : s.rom = V33.Group4.Guest.rom image)
    (ready : resumeOK s) :
    ∃ u, Exit.run 132 s = some u ∧ stopped u ∧
      result u 10 = source s ∧ result u 18 = blank ∧ u.input = s.input.tail := by
  obtain ⟨v,rv,pc,p,q,lo,hi,left⟩ := delivery ok rom ready
  have bytes : atPC v.rom enter 32 = code := by
    rw [run_rom rv,rom]
    exact eq_of_beq (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨u,ru,done,low,high,_,_,endTape⟩ := success_tail v pc bytes
    (by rw [p]; decide) (by rw [q]; decide)
  exact ⟨u,run_join rv ru,done,low.trans lo,high.trans hi,endTape.trans left⟩


private theorem clearSetup {i : Nat} {ws : List Word} (start : clearView s = clearing i ws) :
    normalizeClear s i = s := by
  simp only [clearView,clearing,clearRegs,Prod.mk.injEq,List.map_cons,List.map_nil,
    List.cons.injEq] at start
  obtain ⟨pc,⟨a,b,c,d,e,f,_⟩,⟨m,n,p,q,_⟩,_⟩ := start
  have regs : (normalizeClear s i).regFile = s.regFile := by
    funext j
    simp only [normalizeClear]
    split_ifs
    · subst j; exact a.symm
    · subst j; exact b.symm
    · subst j; exact c.symm
    · subst j; exact d.symm
    · subst j; exact e.symm
    · subst j; exact f.symm
    · rfl
  have mem : (normalizeClear s i).mem = s.mem := by
    funext x
    simp only [normalizeClear]
    split_ifs <;> first | rfl | (subst x; symm; assumption)
  change {s with pc := clearPC i, regFile := (normalizeClear s i).regFile, mem := (normalizeClear s i).mem} = s
  rw [regs,mem,← pc]

private theorem clearLoop (load : loaded s.rom zeroLine)
    (start : clearView s = clearing 0 s.input) (i : Nat) (hi : i ≤ 128) :
    ∃ t, Exit.run (19*i) s = some t ∧ clearView t = clearing i s.input := by
  induction i with
  | zero => exact ⟨s,rfl,start⟩
  | succ i ih =>
    obtain ⟨u,r,mark⟩ := ih (by omega)
    have prev : scratch u i = u := by rw [scratch,clearSetup mark]
    have tr := List.map_inj_left.mp (clearSteps u) i (List.mem_range.mpr hi)
    have branchPC : branchClear (i+1) = clearPC (i+1) := by
      unfold branchClear clearPC
      split <;> decide +kernel
    simp only [prev,branchPC] at tr
    obtain ⟨v,hv,post⟩ := Option.map_eq_some_iff.mp tr
    have fromROM : loaded u.rom zeroLine := by rw [run_rom r]; exact load
    have step := replay_run fromROM hv
    rw [show zeroLine.length = 19 by decide +kernel] at step
    have left := remaining_input hv
    rw [show inputCost zeroLine = 0 by decide +kernel,List.drop_zero] at left
    simp only [lineView,clearView,clearing,Prod.mk.injEq] at post mark
    rw [Nat.mul_succ]
    exact ⟨v,run_join r step,by
      simp only [clearView,clearing,post.1,post.2.1,post.2.2,mark.2.2.1,left,mark.2.2.2]⟩

private theorem frame (ok : imageOK image) (rom : s.rom = V33.Group4.Guest.rom image)
    (pc : s.pc = 0x2f154) (sp : s.getReg 2 = 0x22f8c00) (len : s.getReg 9 = 2102) :
    ∃ t, Exit.run 2490 s = some t ∧ window t = (loopPC 0,control 0) ∧ t.input = s.input := by
  simp only [imageOK,Bool.and_eq_true,← rom] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,push⟩,body⟩,pop⟩,_⟩,_⟩,_⟩ := ok
  have ready : normalizeStart s = s := by
    have eq : (normalizeStart s).regFile = s.regFile := by
      funext j
      simp only [normalizeStart]
      split_ifs
      · subst j; exact sp.symm
      · subst j; exact len.symm
      · rfl
    change {s with pc := 0x2f154, regFile := (normalizeStart s).regFile} = s
    rw [eq,← pc]
  have entry := pushTrace s
  rw [ready,show raw = clearRegs 0 by decide +kernel] at entry
  obtain ⟨u,ru,m⟩ := Option.map_eq_some_iff.mp entry
  have r := replay_run push ru
  rw [show pushFrame.length = 29 by decide +kernel] at r
  have input : u.input = s.input := congrArg (fun v => v.2.2.2) m
  have mark : clearView u = clearing 0 u.input := by rw [input]; exact m
  obtain ⟨v,rv,next⟩ := clearLoop (by rw [run_rom r]; exact body) mark 128 (by decide)
  have left : v.input = u.input := congrArg (fun v => v.2.2.2) next
  have tr := clearLeave v
  rw [clearSetup next,straight_eq,left,input] at tr
  obtain ⟨t,rt,post⟩ := Option.map_eq_some_iff.mp tr
  have exitStep := replay_run (by rw [run_rom rv,run_rom r]; exact pop : loaded v.rom popFrame) rt
  rw [show popFrame.length = 29 by decide +kernel] at exitStep
  exact ⟨t,run_join (run_join r rv) exitStep,Prod.mk.inj post⟩


variable {f : Fields} {rest : List Word} {bs : Buf}

private theorem spTrace (s : State) (f : Fields) (rest : List Word) :
    (Boot.replay Metadata.firstFields (Metadata.setup s f rest)).map (fun u => u.getReg 2) =
      some 0x22f8c00 := by kernel_rfl

private theorem stack (ok : metadataOK image) (f : Fields) (rest : List Word) :
    (afterFields image f rest).getReg 2 = 0x22f8c00 := by
  obtain ⟨pre,fields⟩ := Bool.and_eq_true_iff.mp ok
  have head := (read_config (Bool.and_eq_true_iff.mp pre).1 (reply f rest)).1
  obtain ⟨run,inp,query⟩ := Metadata.to_query pre (reply f rest)
  have tr := spTrace (Metadata.beforeQuery image (reply f rest)) f rest
  rw [Metadata.setup_eq query inp] at tr
  obtain ⟨u,step,post⟩ := Option.map_eq_some_iff.mp tr
  have codeHere : loaded (Metadata.beforeQuery image (reply f rest)).rom Metadata.firstFields := by
    rw [run_rom run,run_rom head]
    exact fields
  have total := run_join run (replay_run codeHere step)
  rw [show 318 + Metadata.firstFields.length = 462 by decide +kernel,
    (Metadata.read_metadata ok f rest).1,Option.some.injEq] at total
  rw [total]
  exact post

/-- This state is a function of the registered bytes and the actual tape.
The fallback is unreachable under the length and image checks. -/
def checkpoint (image : ByteArray) (f : Fields) (rest : List Word) :=
  let m := afterFields image f rest
  (Exit.run 10170 m).getD m

private theorem metadata (ok : imageOK image) : metadataOK image := by
  simp only [imageOK,Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.1

theorem buffer (ok : imageOK image) (enough : 2048 ≤ rest.length) (f : Fields) :
    let s := checkpoint image f rest
    Exit.run 10170 (afterFields image f rest) = some s ∧
    s.pc = 0x2f24c ∧ s.input = rest.drop 2048 ∧
    ∀ (i : Nat) (hi : i < 2048),
      RV.read s.mem (BitVec.ofNat 32 (0x2379600 + 4*i)) 4 = rest[i]'(by omega) := by
  have metaOK := metadata ok
  have head := Metadata.from_boot metaOK f rest
  obtain ⟨_,tape,info⟩ := Metadata.read_metadata metaOK f rest
  have pc : (afterFields image f rest).pc = 0x2f154 := congrArg Prod.fst info
  have len : (afterFields image f rest).getReg 9 = 2102 := congrArg (fun v => v.2.1) info
  obtain ⟨s,run,start,inp⟩ := frame ok (run_rom head) pc (stack metaOK f rest) len
  have codeHere : loaded s.rom group := by
    rw [run_rom run,run_rom head]
    simp only [imageOK,Bool.and_eq_true] at ok
    exact ok.1.1.2
  rw [tape] at inp
  obtain ⟨u,step,win,left,ram⟩ := many s codeHere start 256 (by decide) (by rw [inp]; exact enough)
  have total : Exit.run 10170 (afterFields image f rest) = some u := run_join run step
  have reached : checkpoint image f rest = u := by rw [checkpoint,total,Option.getD_some]
  dsimp only
  rw [reached]
  rw [inp] at left ram
  refine ⟨total,congrArg Prod.fst win,left,?_⟩
  intro i hi
  have size : (rest.take 2048).length = 2048 := by rw [List.length_take,Nat.min_eq_left enough]
  have eq : address i = BitVec.ofNat 32 (0x2379600 + 4*i) := by
    apply BitVec.eq_of_toNat_eq
    rw [address_nat (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [ram,← eq]
  have h := filled s.mem (n := 0) (ws := rest.take 2048) (j := i)
    (by rw [size]) (by omega)
  rw [Nat.zero_add,List.getElem_take] at h
  exact h

theorem fromBoot (ok : imageOK image) (enough : 2048 ≤ rest.length) (f : Fields) :
    Exit.run 86708 (boot image (batchHeader ++ reply f rest)) =
      some (checkpoint image f rest) :=
  run_join (Metadata.from_boot (metadata ok) f rest) (buffer ok enough f).1

theorem remaining (ok : imageOK image) (enough : 2048 ≤ rest.length)
    (src : JobTape.splitInput bs = some (reply f rest)) :
    bytesOf (checkpoint image f rest).input = bs.drop 8388 := by
  have raw := (Metadata.remaining (metadata ok) src).1
  rw [(Metadata.read_metadata (metadata ok) f rest).2.1] at raw
  rw [(buffer ok enough f).2.2.1,← Metadata.drop_bytes,raw,List.drop_drop]

theorem input_iff (ok : imageOK image) (enough : 2048 ≤ rest.length)
    (src : JobTape.splitInput bs = some (reply f rest)) :
    InputExecution image text budget bs b ↔
    V33.Group4.Guest.accepts image text = true ∧
      ∃ n t, 86708 + n ≤ budget ∧ Exit.run n (checkpoint image f rest) = some t ∧ fullOutput t b := by
  obtain ⟨cut,pc,_⟩ := buffer ok enough f
  rw [Metadata.input_iff (metadata ok) src]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨n,u,le,run,post⟩
    obtain ⟨k,eq,steps⟩ := past_cut cut (by rw [pc]; decide) run post
    exact ⟨k,u,by omega,steps,post⟩
  · rintro ⟨n,u,le,run,post⟩
    exact ⟨10170+n,u,by omega,run_join cut run,post⟩


/-- The open interval is a bounded RV execution starting at the derived
checkpoint. Both the checkpoint and return state refer to one fixed tape. -/
theorem segment {j : Job} {n : Nat}
    (ok : imageOK image) (enough : 2048 ≤ rest.length)
    (middle : Exit.run n (checkpoint image f rest) = some s)
    (ready : resumeOK s) (claim : outputBytes j.batch = bytesOf (List.ofFn (source s))) :
    ∃ x : V33.NativeRoute.Execution.Segment image j,
      x.tape = batchHeader ++ reply f rest ∧ x.n = 11010 + n + 101 ∧
      Exit.run 101 s = some x.s ∧ x.s.input = s.input.tail := by
  have prefixRun := fromBoot ok enough f
  have lay : layoutOK image := by
    have h := metadata ok
    simp only [metadataOK,Metadata.queryOK,headerOK,countOK,Bool.and_eq_true] at h
    exact h.1.1.1.1.1
  have short : Exit.run 11010 (initialized image (batchHeader ++ reply f rest)) =
      some (checkpoint image f rest) := by
    change Exit.run (initSteps + 11010) _ = _ at prefixRun
    rw [run_append,(relocate_all lay (batchHeader ++ reply f rest)).1,
      Option.bind_some] at prefixRun
    exact prefixRun
  obtain ⟨u,ru,pc,p,q,lo,hi,left⟩ := delivery ok (run_rom (run_join prefixRun middle)) ready
  have digest : bytesAt u 0 = outputStatement j.batch := by
    apply regs_inj
    rw [← read_bytes,lo]
    exact result_of_bytes ((outputBytes_eq _).symm.trans claim)
  have pad : bytesAt u 32 = fun _ => 0 := by
    apply regs_inj
    rw [← read_bytes,hi]
    funext i
    fin_cases i <;> rfl
  exact ⟨⟨_,_,u,run_join (run_join short middle) ru,pc,by rw [p]; decide,
    by rw [q]; decide,digest,pad⟩,rfl,rfl,ru,left⟩

/-- Every successful read pins the same canonical header, 37 metadata
fields, oracle length, sentinel and at least the words consumed here.
The remaining 16 metadata words and any later responses are left to the
subsequent execution. No invented values are appended to the tape. -/
def parse (ws : List Word) : Option (Fields × List Word) :=
  let f : Fields := fun i => ws[11+i.val]?.getD 0
  let rest := ws.drop 49
  if ws = batchHeader ++ reply f rest ∧ 2048 ≤ rest.length then some (f,rest) else none

theorem parse_sound {ws : List Word} (hit : parse ws = some (f,rest)) :
    ws = batchHeader ++ reply f rest ∧ 2048 ≤ rest.length := by
  unfold parse at hit
  dsimp only at hit
  split at hit
  · rename_i checks
    rw [Option.some.injEq,Prod.mk.injEq] at hit
    rw [← hit.1,← hit.2]
    exact checks
  contradiction

/-- A candidate middle length is only a hint. The actual steps must
succeed within the external budget. The comparison uses pre-copy RAM,
never a caller-provided final register file or purported exit state. -/
def checkBody (image : ByteArray) (budget : Nat) (b : Batch) (n : Nat)
    (f : Fields) (rest : List Word) : Bool :=
  if 86708 + n + 132 ≤ budget then
    ((Exit.run n (checkpoint image f rest)).map fun u =>
      resumeOK u && outputBytes b == bytesOf (List.ofFn (source u))).getD false
  else false

theorem checkBody_sound {n : Nat} (pass : checkBody image budget b n f rest) :
    86708 + n + 132 ≤ budget ∧
    ∃ s, Exit.run n (checkpoint image f rest) = some s ∧ resumeOK s ∧
      outputBytes b = bytesOf (List.ofFn (source s)) := by
  unfold checkBody at pass
  split at pass
  · rename_i bound
    cases run : Exit.run n (checkpoint image f rest) with
    | none => simp [run] at pass
    | some s =>
      simp only [run,Option.map_some,Option.getD_some,Bool.and_eq_true,beq_iff_eq] at pass
      exact ⟨bound,s,rfl,pass⟩
  contradiction


private theorem sameResult {a c : Nat} {u v : State} (p : Exit.run a s = some u)
    (pu : stopped u) (q : Exit.run c s = some v) (pv : stopped v) : result u 10 = result v 10 := by
  rcases Nat.le_total a c with le | le
  · obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le le
    rw [h,run_append,p,Option.bind_some] at q
    exact funext fun _ => ((hold pu k q).2.1 _).symm
  · obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le le
    rw [h,run_append,q,Option.bind_some] at p
    exact funext fun _ => (hold pv k p).2.1 _

/-- Conditional on reaching the last copy in time, *all* bounded successful
executions of these bytes have this same result. This equivalence concerns
one tape. It does not require a unique halting step or a hash assumption. -/
theorem source_iff {n : Nat} (ok : imageOK image)
    (inv : V33.Group4.Guest.accepts image text)
    (enough : 2048 ≤ rest.length) (src : JobTape.splitInput bs = some (reply f rest))
    (limit : 86708 + n + 132 ≤ budget)
    (middle : Exit.run n (checkpoint image f rest) = some s) (ready : resumeOK s) :
    InputExecution image text budget bs b ↔
      outputBytes b = bytesOf (List.ofFn (source s)) := by
  have all := run_join (fromBoot ok enough f) middle
  obtain ⟨v,tail,pc,lo,hi,_⟩ := terminal ok (run_rom all) ready
  rw [input_iff ok enough src]
  constructor
  · rintro ⟨_,k,u,_,run,stop,claim,_⟩
    have eq := sameResult run stop (run_join middle tail) pc
    rw [← lo,← eq,claim,regs_bytes,outputBytes_eq]
  · intro h
    exact ⟨inv,n+132,v,by omega,run_join middle tail,pc,
      lo.trans (result_of_bytes ((outputBytes_eq _).symm.trans h)),hi⟩



-- Raw serialized guest input. HistoryRead.correspondence already identifies
-- its GuestInput.runs goal with this very InputExecution on call.tapeLE.
variable {n : Nat}

def inspect (image : ByteArray) (bs : Buf) : Option (Fields × List Word) :=
  if imageOK image then (wordsOf bs).bind parse else none

theorem inspect_sound (hit : inspect image bs = some (f,rest)) :
    imageOK image ∧ JobTape.splitInput bs = some (reply f rest) ∧ 2048 ≤ rest.length := by
  unfold inspect at hit
  split at hit
  · rename_i ok
    obtain ⟨ws,decoded,shape⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tape,enough⟩ := parse_sound shape
    rw [tape] at decoded
    exact ⟨ok,JobTape.split_iff.mpr (NC4.Sparse.bytes_words decoded),enough⟩
  contradiction

theorem residual (hit : inspect image bs = some (f,rest))
    (inv : V33.Group4.Guest.accepts image text) :
    bytesOf (checkpoint image f rest).input = bs.drop 8388 ∧
    (InputExecution image text budget bs b ↔ ∃ k u, 86708 + k ≤ budget ∧
      Exit.run k (checkpoint image f rest) = some u ∧ fullOutput u b) := by
  obtain ⟨ok,src,enough⟩ := inspect_sound hit
  exact ⟨remaining ok enough src,(input_iff ok enough src).trans (and_iff_right inv)⟩

def check (image text : ByteArray) (budget : Nat) (bs : Buf) (b : Batch) (n : Nat) : Bool :=
  V33.Group4.Guest.accepts image text &&
    match inspect image bs with
    | none => false
    | some (f,rest) => checkBody image budget b n f rest

theorem checked (pass : check image text budget bs b n) :
    InputExecution image text budget bs b ∧
    ∃ tape t, wordsOf bs = some tape ∧ Exit.run (86708+n+132) (boot image tape) = some t ∧
      86708+n+132 ≤ budget ∧ fullOutput t b := by
  obtain ⟨inv,go⟩ := Bool.and_eq_true_iff.mp pass
  cases hit : inspect image bs with
  | none => simp [hit] at go
  | some pair =>
    obtain ⟨f,rest⟩ := pair
    rw [hit] at go
    obtain ⟨ok,src,enough⟩ := inspect_sound hit
    obtain ⟨le,u,run,ready,claim⟩ := checkBody_sound go
    have head := run_join (fromBoot ok enough f) run
    obtain ⟨v,tail,stop,lo,hi,_⟩ := terminal ok (run_rom head) ready
    refine ⟨(source_iff ok inv enough src le run ready).mpr claim,
      batchHeader ++ reply f rest,v,?_,run_join head tail,le,stop,?_,hi⟩
    · rw [← JobTape.split_iff.mp src,NC4.Sparse.words_bytes]
    · exact lo.trans (result_of_bytes ((outputBytes_eq _).symm.trans claim))

open V33.NativeRoute (Index Context prior)
open V33.NativeRoute.Finalized (Stored Pending Address guestBatch execution eligible)

/-- Use only the eight real output registers. The identity belongs to
the release registration, not to the guest's zero upper registers. -/
def registerId (t : State) :=
  keccak (List.ofFn key ++ bytesOf (List.ofFn (result t 10)))

/-- The value reconstructed by the finalized dispatch has the same typed
key as the one derived from the RV output. The index hit, eligibility and
activation are separate from guest execution. -/
theorem correspondence (db : Index) (tx : Context) (a : Address) (old : Stored) (p : Pending)
    (pass : check image text budget bs (guestBatch old p) n) :
    InputExecution image text budget bs (guestBatch old p) ∧
    ∃ tape t, wordsOf bs = some tape ∧ Exit.run (86708+n+132) (boot image tape) = some t ∧
      86708+n+132 ≤ budget ∧ stopped t ∧ result t 18 = blank ∧
      registerId t = receiptId (guestBatch old p) ∧
      (execution db tx a old p = some true ↔ eligible a old p ∧
        registerId t ≠ V33.NativeRoute.zero ∧ tx.active = true ∧
        V33.NativeRoute.readAt db (prior tx) (NativeChain.Boundary.typed (registerId t)) =
          some true) := by
  obtain ⟨exec,tape,t,words,run,le,stop,lo,hi⟩ := checked pass
  have idEq : registerId t = receiptId (guestBatch old p) := by
    rw [registerId,lo,regs_bytes]
    rfl
  refine ⟨exec,tape,t,words,run,le,stop,hi,idEq,?_⟩
  rw [V33.NativeRoute.Finalized.execution_iff,V33.NativeRoute.verify_iff,idEq]
  rfl


/-- This independently checks the packed NC1 counter of the recursive
child. Its real entry state and ROM must still come from that launch.
Do not identify this state with the application machine above. -/
def counterOK (p : V33.Counter.Image.Program) (s : State) (wire : NC1.Regs) : Bool :=
  p.loaded s.rom && p.storeLoaded s.rom &&
    decide (s.pc = p.start ∧ RV.aligned (s.getReg p.source) 4 ∧ RV.aligned (s.getReg 2) 4 ∧
      ROM_END ≤ (p.destination s).toNat ∧
      NC1.decode wire = some (NC1.U32.view (p.registers s),(p.total s).toNat))

theorem counter (p : V33.Counter.Image.Program) {wire : NC1.Regs}
    (ok : counterOK p s wire) :
    ∃ u, RV.run (p.ops.length+5) s = some u ∧ u.pc = p.stop+20 ∧
      u.rom = s.rom ∧ u.input = s.input ∧
      (RV.read u.loadView (p.destination s) 4).toNat = wire.word := by
  simp only [counterOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨load,tail⟩,entry,base,sp,ram,decoded⟩ := ok
  have small := ((NC1.decode_spec ..).mp decoded).2.2.2.2
  have cap : p.total s ≤ 4095 := BitVec.le_def.mpr small
  have output := p.placement entry load base sp cap
  rw [(NC1.finish_spec small).mpr decoded,Option.map_some] at output
  obtain ⟨t,run,word⟩ := Option.map_eq_some_iff.mp output
  have write := p.storeAfter entry load tail run
  rw [ite_eq_left ram] at write
  obtain ⟨u,done,pc,rom,input,_,read⟩ := write
  exact ⟨u,done,pc,rom,input,by rw [read]; exact word⟩

#print axioms counter

#print axioms filled
#print axioms program
#print axioms delivery
#print axioms terminal
#print axioms buffer
#print axioms fromBoot
#print axioms remaining
#print axioms input_iff
#print axioms segment
#print axioms parse_sound
#print axioms checkBody_sound
#print axioms source_iff
#print axioms inspect_sound
#print axioms checked
#print axioms residual
#print axioms correspondence
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.HistoryProjection
