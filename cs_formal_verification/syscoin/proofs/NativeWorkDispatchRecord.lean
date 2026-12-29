import NativeWorkFixedExecution

/-! Compare complete CPU request snapshots with the caller interpreter.
Each occurrence retains the machine tag, both image buffers, the exact
input vector, returned shape and corresponding history row. The child
encoder, actual observations and settlement selection remain external. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.DispatchRecord
open FixedExecution WorkView WorkStops.CPU
open V33.Guest (Buf)
open NC4.Sparse (bytesOf wordsOf)
open NC4.Sidecar (Words Word)
open V33.NativeRoute.Finalized (Provider)
attribute [local irreducible] FixedExecution.driver FixedExecution.atView
  FixedExecution.compile FixedExecution.stopped FixedInputs.checkReturn

structure Snapshot where
  header : Words
  bin : ByteArray
  text : ByteArray
  tape : Buf
  deriving DecidableEq

def tag : FixedExecution.Machine → Word
  | .unrolledFullUnsigned => 0
  | .unrolledReduced => 1
  | .unifiedReduced => 2

def word (n : Nat) := BitVec.ofNat 32 n

def observe (u : Call) (machines delegations : Nat) : Snapshot :=
  ⟨[word u.id.toNat, word (u.id.toNat / 2^32), tag u.machine,
    word machines,word delegations,word (u.program.bin.size / 4),
    word (u.program.text.size / 4),word u.nd.length],
   u.program.bin,u.program.text,bytesOf u.nd⟩

def fits (u : Call) (machines delegations : Nat) : Bool :=
  decide (machines < 2^32 ∧ delegations < 2^32 ∧
    u.program.bin.size % 4 = 0 ∧ u.program.text.size % 4 = 0 ∧
    u.program.bin.size / 4 < 2^32 ∧ u.program.text.size / 4 < 2^32 ∧ u.nd.length < 2^32)

variable {C B K A : Type}

def row (a : App C) (f : Fsv B) (r : FixedExecution.Row B) :=
  observe (request a f r.task) r.product.machines r.product.delegations

def good (a : App C) (f : Fsv B) (r : FixedExecution.Row B) :=
  fits (request a f r.task) r.product.machines r.product.delegations

def checkRows (a : App C) (f : Fsv B) (rows : List (FixedExecution.Row B))
    (frames : List Buf) (snapshots : List Snapshot) : Bool :=
  rows.all (good a f) && decide (frames = rows.map (FixedExecution.Row.frame a.id)) &&
    decide (snapshots = rows.map (row a f))

variable {a : App C} {f : Fsv B} {rows : List (FixedExecution.Row B)}
  {frames : List Buf} {xs : List Snapshot}

theorem exact_rows (ok : checkRows a f rows frames xs = true) :
    (∀ r ∈ rows, good a f r = true) ∧ frames = rows.map (FixedExecution.Row.frame a.id) ∧
      xs = rows.map (row a f) := by
  simp only [checkRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,ok.2⟩

theorem occurrence (ok : checkRows a f rows frames xs = true)
    {i : Nat} {r : FixedExecution.Row B} (atRow : rows[i]? = some r) :
    frames[i]? = some (FixedExecution.Row.frame a.id r) ∧ xs[i]? = some (row a f r) ∧
    (xs[i]?.bind fun z => wordsOf z.tape) = some (request a f r.task).nd ∧
    good a f r = true := by
  obtain ⟨bounds,left,right⟩ := exact_rows ok
  rw [left,right,List.getElem?_map,List.getElem?_map,atRow]
  exact ⟨rfl,rfl,NC4.Sparse.words_bytes _,bounds _ (List.mem_of_getElem? atRow)⟩

theorem lengths (ok : checkRows a f rows frames xs = true) :
    frames.length = rows.length ∧ xs.length = rows.length := by
  obtain ⟨_,l,r⟩ := exact_rows ok
  simp [l,r]

private theorem original {n : Nat} (h : n < 2^32) : (word n).toNat = n := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem unambiguous {u v : Call} {i j k l : Nat}
    (left : fits u i j = true) (right : fits v k l = true)
    (same : observe u i j = observe v k l) :
    u = v ∧ i = k ∧ j = l := by
  simp only [fits,decide_eq_true_eq] at left right
  simp only [observe,Snapshot.mk.injEq,List.cons.injEq,and_true] at same
  obtain ⟨⟨lo,hi,m,mu,nu,_⟩,bin,text,tape⟩ := same
  have a := congrArg BitVec.toNat mu
  have b := congrArg BitVec.toNat nu
  rw [original left.1,original right.1] at a
  rw [original left.2.1,original right.2.1] at b
  have nd := congrArg wordsOf tape
  rw [NC4.Sparse.words_bytes,NC4.Sparse.words_bytes,Option.some.injEq] at nd
  have id : u.id = v.id := by
    have x := congrArg BitVec.toNat lo
    have y := congrArg BitVec.toNat hi
    simp only [word,BitVec.toNat_ofNat] at x y
    apply BitVec.eq_of_toNat_eq
    have hu := u.id.isLt
    have hv := v.id.isLt
    omega
  have machine : u.machine = v.machine := by
    cases x : u.machine <;> cases y : v.machine <;> simp [x,y,tag] at m ⊢
  refine ⟨?_,a,b⟩
  cases u with
  | mk a p g n =>
    cases v with
    | mk b q t w =>
      cases p
      cases q
      simp only [Call.mk.injEq,Image.mk.injEq]
      exact ⟨id,⟨bin,text⟩,machine,nd⟩

variable (b : Bound C) (m : Engine B K A)
def check (v : Seen Request) (frames : List Buf) (xs : List Snapshot) : Bool :=
  checkRows b.app m.fsv (atView (driver b.app m) v).state.frames.reverse frames xs

theorem frame_check {v : Seen Request} (ok : check b m v frames xs = true) :
    sameFrames b (driver b.app m) v frames = true :=
  decide_eq_true (exact_rows ok).2.1

theorem app {r : FixedExecution.Row B} (ok : checkRows b.app m.fsv rows frames xs = true)
    (first : rows[0]? = some r) (base : r.task = .app) :
    ∃ x, xs[0]? = some x ∧ x.bin = b.guest.image ∧ x.text = b.guest.text ∧
      x.tape = b.guest.raw ∧ wordsOf x.tape = some b.guest.tape := by
  obtain ⟨_,atCall,_,_⟩ := occurrence ok first
  obtain ⟨_,bin,text,nd,raw,_⟩ := app_request b m.fsv
  refine ⟨_,atCall,?_⟩
  rw [row,base]
  exact ⟨bin,text,raw,by rw [observe,raw]; exact b.guest.decoded⟩

theorem first {r : FixedExecution.Row B} {rs : List (FixedExecution.Row B)}
    (chain : FixedExecution.Chain (r :: rs)) :
    ∃ u, (r :: rs).reverse[0]? = some u ∧ u.task = .app := by
  induction rs generalizing r with
  | nil =>
    cases chain with
    | cons _ edge =>
      have e : Task.app = r.task := FixedExecution.Phase.proving.inj edge
      exact ⟨r,rfl,e.symm⟩
  | cons a rs ih =>
    cases chain with
    | cons old _ =>
      obtain ⟨u,p,q⟩ := ih old
      refine ⟨u,?_,q⟩
      rw [List.reverse_cons,List.getElem?_append_left (by simp)]
      exact p

theorem published_calls {δ : Type} {rs : List (Chronology.Record Request)}
    {provider : Provider} {o : HistoryRead.Observation δ} {ticket : Reservation.Output δ}
    {hist : ReleaseStream.History} {report : ReleaseStream.Report} {bits : Nat}
    (width : 32 ≤ bits) (fallback : Adapter.Reader)
    (ok : FixedInputs.checkReturn (selection b) (FixedExecution.compile (driver b.app m)) rs provider o =
      some (ticket,hist,report))
    (snap : check b m (Chronology.seen rs) o.frames xs = true) :
    let u := driver b.app m
    let v := fixed (FixedExecution.stopped b u)
    let z := (atView u v).state
    (∃ x, xs[0]? = some x ∧ x.bin = b.guest.image ∧ x.text = b.guest.text ∧
      x.tape = o.call.tapeLE ∧ wordsOf x.tape = some b.guest.tape) ∧
    xs = z.frames.reverse.map (row b.app m.fsv) ∧
    List.Forall₂ (HistoryRead.Launched b.app.id) o.frames.reverse
      (ticket.layers.zip ticket.runs.reverse) ∧
    ReleaseCertificate.Capture (FixedInputs.game (selection b) (FixedExecution.compile u))
      (FixedInputs.plan (FixedExecution.compile u)) bits fallback rs (HistoryRead.fromCore o.call.core) := by
  intro u v z
  obtain ⟨stop,_,_,_,tape,_,launches,_,_,⟨child,vis,_⟩,cap⟩ :=
    covered b m width fallback ok (frame_check b m snap)
  rw [stop] at snap
  have exactSnap : checkRows b.app m.fsv z.frames.reverse o.frames xs = true := snap
  refine ⟨?_,(exact_rows exactSnap).2.2,launches,cap⟩
  have safe : FixedExecution.Safe z := (handoff b u v).1
  obtain ⟨r,rs,eq,old,edge,_⟩ := FixedExecution.source safe vis
  have same : z.frames = r :: rs := eq
  rw [same] at exactSnap
  obtain ⟨r0,i,base⟩ := first (.cons old edge)
  obtain ⟨x,k,bin,text,raw,read⟩ := app b m exactSnap i base
  exact ⟨x,k,bin,text,raw.trans (by rw [tape,← b.tape,NC4.Sparse.bytes_words b.guest.decoded]),read⟩

#print axioms first
#print axioms published_calls

#print axioms exact_rows
#print axioms occurrence
#print axioms lengths
#print axioms unambiguous
#print axioms frame_check
#print axioms app
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.DispatchRecord
