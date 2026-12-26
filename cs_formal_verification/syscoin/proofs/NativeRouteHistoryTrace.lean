import NativeRouteHistoryCounts
import NativeRouteAcceptance

/-! SYSCOIN. Positive transition model. A certified replay cites the
original carrier including its Core and NEVM block identities. The archive
is proof history, not an assumption that the node keeps old sidecar bytes.
A pending import, wallet check or buffered acknowledgement is not a step. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

namespace V33.NativeRoute.History
open NativeChain NativeChain.Boundary
open NC4.Sidecar (Word Plan)
open NC4.Sidecar.Setup (Cache)
open RetainedEpilogue
open V33.Guest (Buf)

structure Carrier where
  height : Nat
  coreHeight : Nat
  source : Block
  nevm : Block
  predecessor : Block
  ordinary : List Hash
  keys : List Hash

def Carrier.row (b : Carrier) : Row :=
  b.ordinary.map (fun h => List.ofFn h) ++ b.keys.map typed

theorem typed_row (b : Carrier) (q : Hash) : typed q ∈ b.row ↔ q ∈ b.keys := by
  rw [Carrier.row,List.mem_append]
  constructor
  · rintro (ordinary|proof)
    · obtain ⟨h,_,eq⟩ := List.mem_map.mp ordinary
      have size := congrArg List.length eq
      simp [typed] at size
    · obtain ⟨h,mem,eq⟩ := List.mem_map.mp proof
      have same : h = q := ofFn_eq (List.cons.inj eq).2
      exact same ▸ mem
  · intro mem
    exact .inr (List.mem_map.mpr ⟨q,mem,rfl⟩)

structure Input where
  id : Hash
  wire : Buf

/-- The chain supplies authenticated carrier identities. 'attached' means
that these bytes and this commitment were published together in that Core
carrier. Projection only forgets the extra Core identity. -/
structure Policy where
  count : Nat → Nat
  hash : Keccak
  bad : Word → Word
  cache : Cache
  plan : Plan Receipt
  first : Nat
  active : Nat → Prop
  authentic : Carrier → Prop
  attached : Carrier → Buf → Buf → Prop
  paired : Paired
  project : ∀ b w e, authentic b → attached b w e → paired b.height b.nevm w e

/-- All supplied native sidecars are checked, before commit IDs are
deduplicated. The exact commitment set is part of the accepted pairing. -/
structure Checked (p : Policy) (b : Carrier) (inputs : List Input) : Prop where
  unique : b.keys.Nodup
  keys : ∀ q, q ∈ b.keys ↔ ∃ x ∈ inputs, x.id = q
  passed : ∀ x ∈ inputs, p.attached b x.wire (typed x.id) ∧
    ABI.accepts p.count p.hash p.bad p.cache p.plan x.wire (typed x.id) = true

structure State where
  head : Nat
  floor : Nat
  canonical : Nat → Block
  journal : Journal
  live : Buf → Nat

def genesis (g : Block) : State :=
  ⟨0,0,fun h => if h = 0 then g else 0,fun _ => [],fun _ => 0⟩

def advance (s : State) (b : Carrier) : State where
  head := s.head+1
  floor := nextFloor s.floor (s.head+1)
  canonical := fun h => if h = s.head+1 then b.nevm else s.canonical h
  journal := write s.journal (s.head+1) b.row
  live := fun e => s.live e - edge s.journal (s.head+1) e + b.row.count e

def rewind (s : State) : State where
  head := s.head-1
  floor := s.floor
  canonical := fun h => if h = s.head then 0 else s.canonical h
  journal := erase s.journal s.head
  live := fun e => s.live e - (s.journal s.head).count e + edge s.journal s.head e

/-- Counts are rebuilt from all occurrences in the new active window.
Rows above the recovered head remain outside the visible branch. -/
def rebuild (s : State) (n : Nat) : State :=
  {s with head := n, floor := if n = 0 then 0 else s.floor, live := total s.journal n}

def Fits (s : State) : Prop := s.head < 2^64 ∧ ∀ e, s.live e < 2^64

structure Extends (p : Policy) (s : State) (b : Carrier) : Prop where
  next : b.height = s.head+1
  started : p.first ≤ b.coreHeight
  position : b.height = b.coreHeight - p.first + 1
  parent : b.predecessor = s.canonical s.head
  nonzero : b.nevm ≠ 0
  auth : p.authentic b
  enabled : b.keys ≠ [] → p.active b.height
  fits : Fits (advance s b)

/-- Replay can cite a prior fresh check on the exact pair or an external
certificate of the same check. In the latter case checked provenance is
an explicit obligation on the retained history, never inferred from a key. -/
inductive Trace (p : Policy) : State → List Carrier → Prop
  | initial (g : Block) : Trace p (genesis g) []
  | fresh {s a b inputs} (old : Trace p s a) (link : Extends p s b)
      (run : Checked p b inputs) : Trace p (advance s b) (b :: a)
  | replay {s a b} (old : Trace p s a) (link : Extends p s b)
      (known : b ∈ a) : Trace p (advance s b) a
  | certified {s a b} (old : Trace p s a) (link : Extends p s b)
      (history : ∃ inputs, Checked p b inputs) : Trace p (advance s b) (b :: a)
  | retry {s a} (old : Trace p s a) (b : Carrier) (same : b.height = s.head)
      (id : b.nevm = s.canonical s.head) (exactRow : b.row = s.journal s.head) :
      Trace p s a
  | pop {s a} (old : Trace p s a) (tail : 0 < s.head)
      (restore : 50001 < s.head → s.floor ≤ s.head-50001) (fits : Fits (rewind s)) :
      Trace p (rewind s) a
  | recover {s a} (old : Trace p s a) (n : Nat) (le : n ≤ s.head)
      (kept : n = 0 ∨ s.floor ≤ start n) (fits : Fits (rebuild s n)) :
      Trace p (rebuild s n) a

/-- A trace invariant relating journal rows to individual carriers,
independent of any query, selected view or proof hash. -/
structure Sound (p : Policy) (s : State) (a : List Carrier) : Prop where
  empty : s.journal 0 = []
  counts : ∀ e, s.live e = total s.journal s.head e
  certified : ∀ b ∈ a, p.authentic b ∧ ∃ xs, Checked p b xs
  published : ∀ h, h ≤ s.head → ∀ q, typed q ∈ s.journal h →
    ∃ b ∈ a, b.height = h ∧ b.nevm = s.canonical h ∧ q ∈ b.keys

variable {p : Policy} {s : State} {a : List Carrier} {b : Carrier}

theorem Sound.extend (good : Sound p s a) (link : Extends p s b)
    {a' : List Carrier} (old : ∀ c ∈ a, c ∈ a') (mem : b ∈ a')
    (auth : ∀ c ∈ a', p.authentic c ∧ ∃ xs, Checked p c xs) :
    Sound p (advance s b) a' := by
  refine ⟨?_,?_,auth,?_⟩
  · change write s.journal (s.head+1) b.row 0 = []
    rw [write,ite_eq_right (by omega : 0 ≠ s.head+1),retire,ite_eq_right (by omega),good.empty]
  · intro e
    change s.live e - edge s.journal (s.head+1) e + b.row.count e =
      total (write s.journal (s.head+1) b.row) (s.head+1) e
    rw [good.counts]
    exact (add_count _ _ _ _ good.empty).2
  · intro h le q yes
    change h ≤ s.head+1 at le
    change typed q ∈ write s.journal (s.head+1) b.row h at yes
    rw [write] at yes
    split at yes
    · rename_i top
      subst h
      exact ⟨b,mem,link.next,by simp [advance],(typed_row _ _).mp yes⟩
    · rename_i prev
      unfold retire at yes
      split at yes
      · contradiction
      obtain ⟨c,hc,level,hash,hit⟩ := good.published h (by omega) q yes
      exact ⟨c,old _ hc,level,by simpa [advance,prev] using hash,hit⟩

theorem Sound.record (good : Sound p s a) (link : Extends p s b)
    (cert : ∃ xs, Checked p b xs) : Sound p (advance s b) (b::a) := by
  apply good.extend link (fun _ h => List.mem_cons_of_mem _ h) (List.mem_cons_self ..)
  intro c hc
  rcases List.mem_cons.mp hc with rfl | known
  · exact ⟨link.auth,cert⟩
  · exact good.certified _ known

theorem Sound.pop (good : Sound p s a) (tail : 0 < s.head) :
    Sound p (rewind s) a := by
  refine ⟨?_,?_,good.certified,?_⟩
  · simp [rewind,erase,show 0 ≠ s.head by omega,good.empty]
  · intro e
    simp only [rewind,good.counts]
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show s.head ≠ 0 by omega)
    rw [hm]
    exact (remove_count s.journal m e good.empty).2
  · intro h le q yes
    change h ≤ s.head-1 at le
    have lt : h ≠ s.head := by omega
    simp only [rewind,erase,ite_eq_right lt] at yes ⊢
    exact good.published h (by omega) q yes

theorem sound (run : Trace p s a) : Sound p s a := by
  induction run with
  | initial g =>
    refine ⟨rfl,?_,by simp,?_⟩
    · intro e
      simp [genesis,total,start,tally]
    · simp [genesis]
  | fresh _ link checked ih => exact ih.record link ⟨_,checked⟩
  | certified _ link history ih => exact ih.record link history
  | replay _ link known ih => exact ih.extend link (fun _ h => h) known ih.certified
  | retry _ _ _ _ _ ih => exact ih
  | pop _ tail _ _ ih => exact ih.pop tail
  | recover _ n le _ _ ih =>
    exact ⟨ih.empty, fun _ => rfl, ih.certified,
      fun h hl q yes => ih.published h (Nat.le_trans hl le) q yes⟩

#print axioms typed_row
#print axioms Sound.extend
#print axioms Sound.pop
#print axioms sound

end V33.NativeRoute.History
