import NativeWorkProducer

/-!
F09D records are emitted in request order. The insertion counter is
independent. Only the column-export occurrence indexes the scope. Sort
whole delivery records and leave the callback tape in arrival order.
A bounded capture may exercise this parser. Only the full standard
geometry can enter the commitment book.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.Deliveries
open NC4.Sidecar (Word Words)
open DelegationCells (height width blocks)
open ChunkEvidence
open CPU.Bridge.Sequence
open RetainedEpilogue.Unified
open Blocks.Concrete
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

structure Row where
  issue : Nat
  insertion : Nat
  used : Nat
  receipt : Delivery

def encode (r : Row) : Words :=
  let d := r.receipt
  let p := d.plan
  [0x44393046,word d.owner,word r.issue,word r.insertion,d.id,p.batch.lo,p.batch.hi,
    p.sequence,if p.unified then 128 else 1991,word r.used,word p.rows,
    word (width p.unified),word d.ram,word d.sets,word d.lde,word d.capSize] ++
    d.cosets.flatten

def parse (ws : Words) : Row :=
  let w := fun (i : Nat) => ws[i]?.getD 0
  let n := fun i => (w i).toNat
  let u := w 8 == 128
  let p : Plan := ⟨⟨w 5,w 6⟩,w 7,w 4,u,n 10 / height⟩
  let caps := (List.range (count u)).map fun i =>
    (ws.drop (16+i*span u)).take (span u)
  ⟨n 2,n 3,n 9,⟨n 1,p,n 12,n 13,n 14,n 15,caps⟩⟩

def decode (ws : Words) : Option Row :=
  let r := parse ws
  if ws.length == 144 && decide (ws = encode r) then some r else none

theorem canonical {ws : Words} {r : Row} (h : decode ws = some r) :
    ws.length = 144 ∧ r = parse ws ∧ ws = encode r := by
  simp only [decode,Option.ite_none_right_eq_some,Option.some.injEq,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨len,eq⟩,rfl⟩ := h
  exact ⟨len,rfl,eq⟩

def occKey (d : Delivery) : Nat := d.id.toNat

def canonicalOrder (ds : List Delivery) :=
  ds.mergeSort fun a b => decide (occKey a ≤ occKey b)

def usage (ps : List Packet) (r : Row) : Bool :=
  let d := r.receipt
  match d.plan.read (project d.id ps) with
  | some piece => decide (r.used = piece.tape.used)
  | none => false

def assemble (n : Nat) (ps : List Packet) (rs : List Row) : Option Scope :=
  let s : Scope := ⟨n,canonicalOrder (rs.map Row.receipt),ps⟩
  if decide (rs.map Row.issue = List.range n ∧
        (rs.map Row.insertion).mergeSort = List.range n) &&
      rs.all (usage ps) && s.audit then some s else none

def load (n : Nat) (ps : List Packet) (raw : List Words) : Option Scope := do
  let rs ← raw.mapM decode
  assemble n ps rs

variable {n : Nat} {ps : List Packet} {s : Scope} {rs : List Row} {raw : List Words}

theorem assembled (h : assemble n ps rs = some s) :
    s.audit = true ∧ s.issued = n ∧ s.packets = ps ∧
    s.jobs.Perm (rs.map Row.receipt) ∧
    rs.map Row.issue = List.range n ∧
    (rs.map Row.insertion).Perm (List.range n) ∧
    ∀ r ∈ rs, usage ps r = true := by
  simp only [assemble,Option.ite_none_right_eq_some,Option.some.injEq,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨iss,ins⟩,use⟩,audit⟩,rfl⟩ := h
  refine ⟨audit,rfl,rfl,?_,iss,?_,use⟩
  · apply List.mergeSort_perm
  · rw [← ins]
    exact (List.mergeSort_perm _ _).symm

theorem issue_coverage {ds : List Delivery}
    (ok : s.audit = true) (p : s.jobs.Perm ds) :
    (ds.map Delivery.slot).Nodup ∧
    (∀ i, (ds.map occKey).count i = if i < s.issued then 1 else 0) ∧
    ∀ d ∈ ds, d.id.toNat < s.issued ∧ s.jobs[d.id.toNat]? = some d := by
  have ord : s.jobs.map occKey = List.range s.issued := (issued_exact ok).2.2.1
  have q := p.symm.map occKey
  rw [ord] at q
  refine ⟨(p.map Delivery.slot).nodup_iff.mp (inserted_once ok),?_,?_⟩
  · intro i
    split
    · rename_i hi
      exact List.count_eq_one_of_mem (q.nodup_iff.mpr List.nodup_range)
        (q.mem_iff.mpr (List.mem_range.mpr hi))
    · rename_i hi
      exact List.count_eq_zero.mpr
        (fun m => hi (List.mem_range.mp (q.mem_iff.mp m)))
  · intro d hd
    exact index ok (p.mem_iff.mpr hd)

theorem loaded (h : load n ps raw = some s) :
    ∃ rows, raw.mapM decode = some rows ∧ assemble n ps rows = some s ∧
      raw = rows.map encode ∧ rows.map Row.issue = List.range n ∧
      (rows.map Row.insertion).Perm (List.range n) ∧
      s.jobs.Perm (rows.map Row.receipt) := by
  rw [load,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨rows,rd,a⟩ := h
  obtain ⟨_,_,_,p,iss,ins,used⟩ := assembled a
  refine ⟨rows,rd,a,?_,iss,ins,p⟩
  clear a p iss ins used
  induction raw generalizing rows with
  | nil => simp [List.mapM_nil] at rd; subst rows; rfl
  | cons ws tail ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at rd
    obtain ⟨r,hr,rs,hrs,rfl⟩ := rd
    rw [List.map_cons,← (canonical hr).2.2,ih rs hrs]

/-- Each callback in the supplied stream has exactly one original delivery,
including callbacks for an owner without any subsequent search. -/
theorem packet_owner (h : load n ps raw = some s) (x : Packet) (hx : x ∈ ps) :
    ∃! d : Delivery, d ∈ s.jobs ∧ x ∈ project d.id ps := by
  obtain ⟨_,_,a,_⟩ := loaded h
  obtain ⟨ok,_,p,_⟩ := assembled a
  subst ps
  exact unique_owner ok x hx

theorem receipt (h : assemble n ps rs = some s) {r : Row} (m : r ∈ rs) :
    let d := r.receipt
    s.jobs[d.id.toNat]? = some d ∧
    ∃ piece, d.plan.read (project d.id ps) = some piece ∧
      piece.tape.used = r.used ∧ d.cosets = splitCap d.plan.unified piece.cap ∧
      d.flat = piece.cap ∧ project d.id ps = d.plan.encode piece := by
  obtain ⟨ok,_,p,perm,_,_,used⟩ := assembled h
  subst ps
  have mem := perm.mem_iff.mpr (List.mem_map_of_mem (f := Row.receipt) m)
  obtain ⟨piece,rd,eq,flat,tape⟩ := delivered ok mem
  have u := used r m
  rw [usage,rd] at u
  exact ⟨(index ok mem).2,piece,rd,(of_decide_eq_true u).symm,eq,flat,tape⟩

theorem full_rows (h : assemble n ps rs = some s) (standard : s.standard = true)
    {r : Row} (m : r ∈ rs) :
    let d := r.receipt
    d.plan.rows = (if d.plan.unified then 2^24 else 2^20) ∧
    d.ram = (if d.plan.unified then 3 else 43) ∧
    d.sets = (if d.plan.unified then 2 else 0) ∧
    d.lde = (if d.plan.unified then 4 else 8) ∧ d.capSize = 16 := by
  obtain ⟨_,_,_,perm,_⟩ := assembled h
  have mem := perm.mem_iff.mpr (List.mem_map_of_mem (f := Row.receipt) m)
  have profile := List.all_eq_true.mp (Bool.and_eq_true_iff.mp standard).2 _ mem
  rw [Delivery.profile,decide_eq_true_eq] at profile
  obtain ⟨cnt,ram,sets,lde,size⟩ := profile
  refine ⟨?_,ram,sets,?_,size⟩
  · rw [Plan.rows,cnt]
    cases r.receipt.plan.unified <;> decide
  · rw [lde]
    cases r.receipt.plan.unified <;> decide

theorem original {r : Row} (h : assemble n ps rs = some s) (m : r ∈ rs) :
    rs[r.issue]? = some r ∧ r.insertion < n ∧
      (rs.map Row.insertion).count r.insertion = 1 ∧
      ((rs.map Row.receipt).map occKey).count (occKey r.receipt) = 1 := by
  obtain ⟨ok,_,_,perm,iss,ins,_⟩ := assembled h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp m
  have bound : i < n := by
    have len := congrArg List.length iss
    rw [List.length_map,List.length_range] at len
    rw [← len]
    exact (List.getElem?_eq_some_iff.mp hi).choose
  have eq := congrArg (fun xs : List Nat => xs[i]?) iss
  rw [List.getElem?_map,hi,Option.map_some,List.getElem?_range bound] at eq
  have im := List.mem_map_of_mem (f := Row.insertion) m
  have lt := (index ok (perm.mem_iff.mpr (List.mem_map_of_mem (f := Row.receipt) m))).1
  refine ⟨by rw [Option.some.inj eq]; exact hi,
      List.mem_range.mp (ins.mem_iff.mp im),
      List.count_eq_one_of_mem (ins.nodup_iff.mpr List.nodup_range) im,?_⟩
  rw [(issue_coverage ok perm).2.1]
  change occKey r.receipt < s.issued at lt
  simp only [lt,↓reduceIte]

private theorem read_index {i : Nat} {w : Words} (rd : raw.mapM decode = some rs)
    (atW : raw[i]? = some w) :
    ∃ r, decode w = some r ∧ rs[i]? = some r := by
  induction raw generalizing i rs with
  | nil => simp at atW
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at rd
    obtain ⟨r,hr,tail,ht,rfl⟩ := rd
    cases i with
    | zero =>
      have eq : x = w := Option.some.inj atW
      subst w
      exact ⟨r,hr,rfl⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at atW ⊢
      exact ih ht atW

/-- The externally supplied request index determines the whole delivery
at its original column occurrence and the exact active prefix of its tape. -/
theorem from_request (h : load n ps raw = some s)
    {i : Nat} {ws : Words} (atW : raw[i]? = some ws) :
    ∃ r, decode ws = some r ∧ ws = encode r ∧ r.issue = i ∧ r.insertion < n ∧
      s.jobs[r.receipt.id.toNat]? = some r.receipt ∧
      ∃ piece, r.receipt.plan.read (project r.receipt.id ps) = some piece ∧
        piece.tape.used = r.used ∧
        r.receipt.cosets = splitCap r.receipt.plan.unified piece.cap ∧
        r.receipt.flat = piece.cap ∧ project r.receipt.id ps = r.receipt.plan.encode piece := by
  obtain ⟨rows,rd,a,_,iss,_⟩ := loaded h
  obtain ⟨r,hr,atR⟩ := read_index rd atW
  have m := List.mem_of_getElem? atR
  have bound : i < n := by
    have len := congrArg List.length iss
    rw [List.length_map,List.length_range] at len
    rw [← len]
    exact (List.getElem?_eq_some_iff.mp atR).choose
  have eq := congrArg (fun xs : List Nat => xs[i]?) iss
  rw [List.getElem?_map,atR,Option.map_some,List.getElem?_range bound] at eq
  exact ⟨r,hr,(canonical hr).2.2,Option.some.inj eq,(original a m).2.1,receipt a m⟩

/-- The caller supplies the reservation table length independently of
the exporter's issued count. The smaller tape tests check the same RAM,
teardown and cap dimensions as the standard path. -/
def dimensions (upper : Nat) (d : Delivery) : Bool :=
  decide (d.owner < upper ∧ d.ram = (if d.plan.unified then 3 else 43) ∧
    d.sets = (if d.plan.unified then 2 else 0) ∧ d.lde = count d.plan.unified ∧
    d.capSize = 16)

def checked (upper n : Nat) (ps : List Packet) (raw : List Words) : Option Scope := do
  let s ← load n ps raw
  if s.jobs.all (dimensions upper) then some s else none

theorem owner_bound {upper : Nat} (ok : checked upper n ps raw = some s) :
    load n ps raw = some s ∧ ∀ d ∈ s.jobs, d.owner < upper := by
  simp only [checked,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq,List.all_eq_true,
    dimensions,decide_eq_true_eq] at ok
  obtain ⟨_,l,all,rfl⟩ := ok
  exact ⟨l,fun d m => (all d m).1⟩

theorem request_owner {upper : Nat} (ok : checked upper n ps raw = some s)
    {i : Nat} {ws : Words} (atW : raw[i]? = some ws) :
    ∃ r, decode ws = some r ∧ r.issue = i ∧ r.receipt.owner < upper ∧
      s.jobs[r.receipt.id.toNat]? = some r.receipt := by
  obtain ⟨l,bound⟩ := owner_bound ok
  obtain ⟨r,d,_,e,_,m,_⟩ := from_request l atW
  exact ⟨r,d,e,bound _ (List.mem_of_getElem? m),m⟩

/-- Recover the request-order record for a selected entry, without
assuming either an issue index or a relationship with the cap value. -/
theorem at_delivery (h : load n ps raw = some s) {d : Delivery} (m : d ∈ s.jobs) :
    ∃ r : Row, raw[r.issue]? = some (encode r) ∧ decode (encode r) = some r ∧
      r.receipt = d ∧ r.insertion < n ∧
      ∃ piece, d.plan.read (project d.id ps) = some piece ∧
        piece.tape.used = r.used ∧ d.cosets = splitCap d.plan.unified piece.cap ∧
        d.flat = piece.cap ∧ project d.id ps = d.plan.encode piece := by
  obtain ⟨rs,rd,a,eq,_,_,p⟩ := loaded h
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp (p.mem_iff.mp m)
  obtain ⟨idx,ins,_⟩ := original a mr
  have pos : raw[r.issue]? = some (encode r) := by
    rw [eq,List.getElem?_map,idx]; rfl
  obtain ⟨y,hy,atY⟩ := read_index rd pos
  rw [idx] at atY
  cases Option.some.inj atY
  exact ⟨r,pos,hy,rfl,ins,(receipt a mr).2⟩

/-- Join both typed deliveries back to their original packet subsequences
and the independent launch referenced by the registration. -/
theorem launch {upper k i : Nat} {batch binary : ChunkEvidence.Batch} {ws : Words}
    {x : Producer.View} {t : Observed.Capture} {bs : List Boundary}
    {ids : List (Option Nat)} {os : Roles} {es : List Entry}
    (scope : checked upper n ps raw = some s)
    (ok : Producer.decode k batch binary ws = some x)
    (reg : Registration.attach upper t bs ids = some os)
    (book : build s t os = some es) (member : x.boundary ∈ bs)
    (tag : ids[i]? = some (some k)) (caps : Producer.link s x = true) :
    (∀ u : Bool, ∃ r : Row, raw[r.issue]? = some (encode r) ∧
      decode (encode r) = some r ∧ r.receipt.owner = k ∧
      r.receipt.plan.unified = u ∧ r.receipt.plan.batch = batch ∧
      r.receipt.cosets = (if u then x.main else x.delegation) ∧
      ∃ piece, r.receipt.plan.read (project r.receipt.id ps) = some piece ∧
        piece.tape.used = r.used ∧ r.receipt.flat = piece.cap) ∧
    ∃ r, t.starts[i]? = some r ∧ r.seed = Producer.digest x ∧ r.bits = 19 ∧
      0 < r.cores ∧ r.cores ≤ CPU.workers ∧
      t.obs[ticket t i]? = some (.start i) ∧ t.obs.count (.start i) = 1 := by
  refine ⟨?_,Producer.reservation ok reg book member tag caps⟩
  intro u
  unfold Producer.link at caps
  split at caps
  · rename_i p hp
    have q := of_decide_eq_true caps
    obtain ⟨m,owner,kind,b,_⟩ := routing hp u
    obtain ⟨r,pos,dec,same,_,piece,read,used,_,flat,_⟩ :=
      at_delivery (owner_bound scope).1 m
    have matchCap : (p.get u).cosets = (if u then x.main else x.delegation) := by
      cases u
      · exact q.2
      · exact q.1
    refine ⟨r,pos,dec,?_⟩
    rw [same]
    exact ⟨owner.trans (Producer.decoded ok).2.1,kind,b.trans (Producer.decoded ok).2.2.1,
      matchCap,piece,read,used,flat⟩
  · contradiction

#print axioms at_delivery
#print axioms launch
#print axioms owner_bound
#print axioms request_owner
#print axioms canonical
#print axioms assembled
#print axioms issue_coverage
#print axioms loaded
#print axioms packet_owner
#print axioms receipt
#print axioms full_rows
#print axioms original
#print axioms from_request

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.Deliveries
