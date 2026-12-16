import NativeBlakeInitial
import NativeWhirBudget

/-! SYSCOIN. The initial oracle uses one field per column at depth 21.
The upper bound counts all three caps irrespective of cache identity,
a repeated query, or the number of successful sibling requests. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace RetainedEpilogue.Unified.Delegation
open NC4.Sidecar (Word Words Event Plan Walk stream)
open NC4.Sidecar.Setup (Cache)
open Counted (explicit_stream)
open ABI (Limit implicitWords charge_append charge_reads)
open Whir (Pending Leaf Triple Paths Query)
variable {A : Type} {t : Cache} {es : List Event} {h : Hashes} {o : Gkr.Output}
  {p : Initial} {i j n : Nat} {prev : Option Nat} {ws : Words} {s : Whir.Saved}

def recover (n : Nat) := 8*(n%4194304) + reverseThree (n/4194304)

theorem draw_address (raw : Nat) (lt : raw < 2^25) :
    treeIndex raw < 2^25 ∧ recover (treeIndex raw) = raw := by
  unfold recover treeIndex
  have branches : raw%8 = 0 ∨ raw%8 = 1 ∨ raw%8 = 2 ∨ raw%8 = 3 ∨
      raw%8 = 4 ∨ raw%8 = 5 ∨ raw%8 = 6 ∨ raw%8 = 7 := by omega
  rcases branches with e|e|e|e|e|e|e|e <;> rw [e] <;> unfold reverseThree <;> omega

theorem query_data (h : Hashes) (seed : Seed) (q : Query)
    (mem : q ∈ ordered ((Gkr.draw h seed 17).1.drop 1)) :
    let words := (Gkr.draw h seed 17).1.drop 1
    q.q < 164 ∧ Whir.offset q.q + 1 < words.length ∧
    q.raw = Whir.bitsAt words q.q ∧ q.tree = treeIndex q.raw ∧
    q.tree < 2^25 ∧ recover q.tree = q.raw := by
  rw [ordered,List.mem_mergeSort,List.mem_map] at mem
  obtain ⟨r,lt,rfl⟩ := mem
  have l := List.mem_range.mp lt
  refine ⟨l,?_,rfl,rfl,draw_address _ (Nat.mod_lt _ (by decide +kernel))⟩
  change r*25/32+1 < ((Gkr.draw h seed 17).1.drop 1).length
  rw [List.length_drop,Whir.drawn]
  omega

theorem leaf_fact {x : Leaf}
    (read : Walk t (readFields n (Whir.path ws i j prev s)) es x) :
    x.data.length = n ∧ x.data.all canonical = true ∧
      (∀ enc, n ≤ (stream enc es).length) ∧ implicitWords es ≤ 96 := by
  obtain ⟨ys,tail,len,valid,rfl,walk⟩ := fields_iff.mp read
  have data : x.data = ys := by
    unfold Whir.path at walk
    obtain ⟨_,path⟩ := splitGuard walk
    split at path
    · cases path; rfl
    · rw [Whir.rise_eq] at path
      exact Whir.climb_data path
  refine ⟨by rwa [data],by rwa [data],?_,?_⟩
  · intro enc
    rw [stream_cat,List.length_append,explicit_stream,len]
    omega
  · rw [charge_append,charge_reads,Nat.zero_add]
    unfold Whir.path at walk
    obtain ⟨_,path⟩ := splitGuard walk
    split at path
    · exact Limit.done _ path
    · rw [Whir.rise_eq] at path
      exact Limit.path (m:=0) _ _ _ _ (fun _ => Limit.done _) _ _ _ _ path

theorem interleave {ps : Paths} {x : Triple} (w : Walk t (openThree p i j prev ps) es x) :
    x.mem.data.length = 57 ∧ x.wit.data.length = 135 ∧ x.setup.data.length = 2 ∧
    x.words.length = 194 ∧ x.words.all canonical = true ∧
    (∀ enc, 194 ≤ (stream enc es).length) ∧ implicitWords es ≤ 288 := by
  obtain ⟨m,_,_,rfl,mem,w0⟩ := splitBind w
  obtain ⟨v,_,_,rfl,wit,w1⟩ := splitBind w0
  obtain ⟨u,_,_,rfl,setup,last⟩ := splitBind w1
  cases last
  obtain ⟨a,c,l,cl⟩ := leaf_fact mem
  obtain ⟨b,d,j,cj⟩ := leaf_fact wit
  obtain ⟨f,g,k,ck⟩ := leaf_fact setup
  refine ⟨a,b,f,?_,?_,?_,?_⟩
  · simp only [Triple.words,List.length_append,a,b,f]
  · simp only [Triple.words,List.all_append,c,d,g,Bool.and_self]
  · intro enc
    rw [List.append_nil,stream_cat,stream_cat,List.length_append,List.length_append]
    specialize l enc
    specialize j enc
    specialize k enc
    omega
  · rw [List.append_nil,charge_append,charge_append]
    omega

theorem scan_cost {s : Begin} {qs : List Query} {a b : Pending} (walk : Walk t (scan p s qs a) es b) :
    (∀ enc, 194*qs.length ≤ (stream enc es).length) ∧
    implicitWords es ≤ 288*qs.length := by
  induction qs generalizing a es with
  | nil =>
    rw [scan] at walk
    cases walk
    exact ⟨fun _ => Nat.zero_le _,Nat.le_refl _⟩
  | cons q qs ih =>
    rw [scan] at walk
    obtain ⟨x,_,_,rfl,ahead,rest⟩ := splitBind walk
    obtain ⟨_,_,_,_,_,lo,hi⟩ := interleave ahead
    obtain ⟨low,high⟩ := ih rest
    constructor
    · intro enc
      rw [List.length_cons,stream_cat,List.length_append]
      specialize lo enc
      specialize low enc
      omega
    · rw [List.length_cons,charge_append]
      omega

structure PreambleRead (h : Hashes) (o : Gkr.Output) (x : Input) : Prop where
  cap : x.cap.length = 128
  ood : x.oodNonce.length = 2
  value : x.value.length = 6
  fields : x.value.all canonical = true
  query : x.queryNonce.length = 2
  powOod : Whir.work 9 (x.oodSeed h o) = true
  powQuery : Whir.work 19 (x.querySeed h o) = true

theorem first_reads {k : Input → Plan A} {out : A} (w : Walk t (preamble h o k) es out) :
    ∃ x tail, es = x.words.map Event.explicit ++ tail ∧ PreambleRead h o x ∧
      x.words.length = 138 ∧ Walk t (k x) tail out := by
  obtain ⟨c,_,lc,rfl,w0⟩ := splitRead w
  obtain ⟨n,_,ln,rfl,w1⟩ := splitRead w0
  obtain ⟨pow,w2⟩ := splitGuard w1
  obtain ⟨v,_,lv,canon,rfl,w3⟩ := fields_iff.mp w2
  obtain ⟨q,tail,lq,rfl,w4⟩ := splitRead w3
  obtain ⟨work,after⟩ := splitGuard w4
  refine ⟨⟨c,n,v,q⟩,tail,?_,⟨lc,ln,lv,canon,lq,pow,work⟩,?_,after⟩
  · simp only [Input.words,List.map_append,List.append_assoc]
  · simp only [Input.words,List.length_append,lc,ln,lv,lq]

theorem initial_read {r : Whir.Result} (walk : Walk t (initial p o) es r) :
    ∃ x rest acc, let s := beginRound Blake.hashes o x
      PreambleRead Blake.hashes o x ∧ x.words.length = 138 ∧
      es = x.words.map Event.explicit ++ rest ∧
      Walk t (scan p s s.queries (startScan s)) rest acc ∧ r = finish s acc ∧
      s.queries.length = 164 ∧ r.baseEntries.length = 164 ∧ r.initialPrefactor = Ext.one ∧
      (∀ enc, 31954 ≤ (stream enc es).length) ∧ implicitWords es ≤ 47232 := by
  obtain ⟨x,_,rfl,sh,len,w⟩ := first_reads walk
  obtain ⟨acc,rest,_,rfl,all,last⟩ := splitBind w
  cases last
  rw [List.append_nil]
  let s := beginRound Blake.hashes o x
  have count : s.queries.length = 164 := query_count _
  obtain ⟨lo,hi⟩ := scan_cost all
  have shape := result_shape Blake.hashes o x acc
  refine ⟨x,rest,acc,sh,len,rfl,all,rfl,count,shape.1,shape.2.1,?_,?_⟩
  · intro enc
    specialize lo enc
    rw [count] at lo
    rw [stream_cat,List.length_append,explicit_stream,len]
    omega
  · rw [count] at hi
    rw [charge_append,charge_reads,Nat.zero_add]
    exact hi

#print axioms draw_address
#print axioms query_data
#print axioms leaf_fact
#print axioms interleave
#print axioms scan_cost
#print axioms first_reads
#print axioms initial_read
end RetainedEpilogue.Unified.Delegation
