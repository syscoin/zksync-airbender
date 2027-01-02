import NativeWorkAppDenseDrawPrefix
import NativeWorkAppDenseDrawPosted
import NativeWorkAppDenseGenReturn
import NativeWorkAppDenseIssuedRun

/-!
A sender for the registered standalone GKR block. The suspension contains
the words emitted before a regular request and a continuation on its reply.
The mixed controller gets the job, view, external words, initial worker
seed and public notices. Its input does not include the submitted proof.
-/
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 4200000

namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkrPosted

open RetainedEpilogue RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Gkr
open NC4.Sidecar (Words)
open Blocks.Concrete
open DenseDispatch (Oracle concrete)
open DenseAbsorbs (Op coeff)
open DenseDrawTree (Tree compile offer beginDraws answers)
open DenseDrawPrefix (need bound)
open DenseDrawPolicy (signals replies trigger push ledger)
open DenseJournal (nextCall)
open DenseStages (stage lifted Ready)
open DenseChildren (pack)
open DenseMix (Notice Frame Policy Instruction)
open DenseGenSegment (pairs)
open Syscoin.BabyBear6.E39610A6
open Ext (Elem)
attribute [local instance] pPrime quadFact cubicFact
attribute [local irreducible] Blake.hashes Statement.hash DenseDispatch.concrete
attribute [local irreducible] DenseStages.produce DenseOrigin.frame
attribute [local irreducible] DenseWindow.column DenseChildren.pack DenseCascade.draw
attribute [local irreducible] DenseLaunch.gkr DenseMix.run
attribute [local irreducible] DenseDepot.build DenseJournal.search DenseContest.search
attribute [local irreducible] DenseSerialFFT.columns DenseGkr.plan DenseAbsorbs.plan

/-- A packet with no continuation is the actual guarded return, including failures. -/
inductive Script where
  | endAt (out : DenseStages.Output)
  | ask (packet key : Words) (more : Seed → Script)

def result (H : Oracle) : Script → DenseStages.Output
  | .endAt out => out
  | .ask w k f => (result H (f (DenseJournal.read k H).value)).prepend w

def keys (H : Oracle) : Script → List Words
  | .endAt _ => []
  | .ask _ k f => k :: keys H (f (DenseJournal.read k H).value)

/-- Include the pending packet. Its reply has not been received. -/
def postedWords : Script → List Seed → Words
  | .endAt out, _ => out.sent
  | .ask w _ _, [] => w
  | .ask w _ f, d :: ds => w ++ postedWords (f d) ds

def closed : Script → List Seed → Option DenseStages.Output
  | .endAt out, [] => some out
  | .endAt _, _ :: _ => none
  | .ask .., [] => none
  | .ask w _ f, d :: ds => (closed (f d) ds).map fun r => r.prepend w

theorem finish (H : Oracle) (p : Script) :
    closed p (answers H (keys H p)) = some (result H p) := by
  induction p with
  | endAt out => rfl
  | ask w k f ih =>
    rw [keys, answers, List.map_cons, closed, result]
    exact congrArg (Option.map fun r : DenseStages.Output => r.prepend w) (ih (DenseJournal.read k H).value)

theorem pending (H : Oracle) (p : Script) (i : Nat) (lt : i < (keys H p).length) :
    let ds := answers H ((keys H p).take i)
    closed p ds = none ∧ ∃ tail, (result H p).sent = postedWords p ds ++ tail := by
  induction i generalizing p with
  | zero =>
    cases p with
    | endAt => simp [keys] at lt
    | ask w k f => exact ⟨rfl,(result H (f (DenseJournal.read k H).value)).sent,rfl⟩
  | succ i ih =>
    cases p with
    | endAt => simp [keys] at lt
    | ask w k f =>
      rw [keys, List.length_cons] at lt
      obtain ⟨stop, tail, eq⟩ := ih (f (DenseJournal.read k H).value) (Nat.lt_of_succ_lt_succ lt)
      dsimp only
      rw [keys, List.take_succ_cons, answers, List.map_cons, closed, postedWords, result]
      unfold answers at stop eq
      rw [stop, Option.map_none]
      refine ⟨rfl,tail,?_⟩
      rw [DenseStages.Output.prepend, eq, List.append_assoc]

/-- The second block is an ordinary reply. The first is the seeded result. -/
def splitSeed (r : DenseSteps.Report) (v : DenseChildren.Quad) :=
  Blake.hashes.chain r.seed (pack v)

def liftedAt (r : DenseSteps.Report) (v : DenseChildren.Quad) (d : Seed) :=
  lifted r.draws (List.ofFn (splitSeed r v) ++ List.ofFn d,d) (pack v)

def layers (x y : Nat → Elem) : Nat → Layer → Script
  | 0, a => .endAt ⟨[],.ready a⟩
  | k+1, a =>
    let r := stage x y k a
    match r.result with
    | .stopped why => .endAt ⟨r.sent,.stopped (k+1) why⟩
    | .done v => .ask (r.sent ++ pack v) (List.ofFn (splitSeed r v))
        (fun d => layers x y k (liftedAt r v d))

def introSeed (d : Seed) (ws : Words) := Blake.hashes.chain d ws

def enter (ws : Words) (d u v z : Seed) :=
  DenseOrigin.first ws
    (List.ofFn (introSeed d ws) ++ (List.ofFn u ++ (List.ofFn v ++ List.ofFn z)),z)

def start (lead ws first : Words) (go : Layer → Script) : Script :=
  .ask [] first fun d =>
  .ask (lead ++ ws) (List.ofFn (introSeed d ws)) fun u =>
  .ask [] (List.ofFn u) fun v =>
  .ask [] (List.ofFn v) fun z =>
  go (enter ws d u v z)

def script (x y : Nat → Elem) (v : View) (first : Words) :=
  start (DenseCausal.lead v) (DenseOrigin.frame x y 20) first (layers x y 20)

def build (j : Masks.Job) (v : View) (e first : Words) :=
  script (DenseWindow.column j v.tops e false) (DenseWindow.column j v.tops e true) v first

def initial (v : View) (e : Words) (H : Oracle) :=
  (DenseJournal.read (DenseLookup.header v e) H).value

def publicKey (s : Seed) (H : Oracle) := List.ofFn (H (DenseLookup.root s))

def generated (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :=
  build j v e (publicKey (initial v e H) H)

def complete (j : Masks.Job) (v : View) (e : Words) :=
  DensePassage.complete ⟨j,v.tops,e⟩

/-! Exact correspondence to the prior journal, without assuming success. -/

theorem two (d : Seed) (H : Oracle) :
    let k := List.ofFn d
    let z := (DenseJournal.read k H).value
    DenseCascade.draw d 2 H = ⟨(k ++ List.ofFn z,z),[.full k (H k)]⟩ := by
  simp only [DenseCascade.draw, nextCall, DenseJournal.fixed, DenseJournal.read, Nat.reduceAdd, List.append_nil]

theorem four (d : Seed) (H : Oracle) :
    let k := List.ofFn d
    let u := (DenseJournal.read k H).value
    let v := (DenseJournal.read (List.ofFn u) H).value
    let z := (DenseJournal.read (List.ofFn v) H).value
    DenseCascade.draw d 4 H =
      ⟨(k ++ (List.ofFn u ++ (List.ofFn v ++ List.ofFn z)),z),
        ledger H [k,List.ofFn u,List.ofFn v]⟩ := by
  simp only [DenseCascade.draw, nextCall, DenseJournal.fixed, DenseJournal.read, Nat.reduceAdd, ledger, List.map_cons,
    List.map_nil, List.append_nil, List.singleton_append]

theorem stages (x y : Nat → Elem) (n : Nat) (a : Layer) (H : Oracle) :
    DenseStages.produce x y n a H =
      ⟨result H (layers x y n a),ledger H (keys H (layers x y n a))⟩ := by
  induction n generalizing a with
  | zero => rw [DenseStages.produce, layers]; rfl
  | succ k ih =>
    rw [DenseStages.produce, layers]
    dsimp only
    cases (stage x y k a).result with
    | stopped => rfl
    | done v =>
      simp only [nextCall, DenseJournal.fixed, two, ih, keys, result, splitSeed, liftedAt,
        ledger, List.map_cons, List.append_nil, List.singleton_append]

theorem lookup_key (s : Seed) (H : Oracle) :
    List.ofFn (DenseLookup.zero s H).value = publicKey s H := by
  change List.ofFn ((DenseCascade.hashes H).hash (DenseLookup.root s)).get = _
  rw [DenseCascade.lanes,publicKey]

theorem sender (x y : Nat → Elem) (v : View) (e : Words) (H : Oracle) :
    let s := initial v e H
    let t := script x y v (publicKey s H)
    DenseCausal.run x y 19 v e H =
      ⟨result H t, .full (DenseLookup.header v e) (H (DenseLookup.header v e)) ::
        (DenseDrawBoot.lookupLog s H ++ ledger H (keys H t))⟩ := by
  have hdr : (DenseJournal.read (DenseLookup.header v e) H).log =
      [.full (DenseLookup.header v e) (H (DenseLookup.header v e))] := rfl
  simp only [DenseCausal.run, DenseCausal.body, nextCall, DenseJournal.fixed, hdr, two, four,
    DenseLookup.exposures, lookup_key, stages, initial, script, start, result, keys,
    introSeed, enter, DenseDrawBoot.lookupLog, ledger, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append,
    DenseStages.Output.prepend]

theorem journal (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    let s := initial v e H
    let p := generated j v e H
    DenseLaunch.gkr j v e H =
      ⟨complete j v e (result H p),
        .full (DenseLookup.header v e) (H (DenseLookup.header v e)) ::
          (DenseDrawBoot.lookupLog s H ++ ledger H (keys H p))⟩ := by
  simp only [DenseLaunch.gkr, nextCall, DenseWindow.registered, sender, DenseJournal.fixed,
    List.append_nil, complete, generated, build]

theorem chain_append (r : DenseStages.Output) (k : Layer → DenseStages.Output) :
    ∃ tail, (DensePassage.chain r k).sent = r.sent ++ tail := by
  unfold DensePassage.chain
  cases r.status with
  | stopped => exact ⟨[], (List.append_nil _).symm⟩
  | ready a => exact ⟨(k a).sent, rfl⟩

theorem extends_result (j : Masks.Job) (v : View) (e : Words) (r : DenseStages.Output) :
    ∃ tail, (complete j v e r).sent = r.sent ++ tail := by
  let ctx : DenseHierarchy.Job := ⟨j,v.tops,e⟩
  obtain ⟨xs,hx⟩ := chain_append r (DensePassage.start ctx)
  obtain ⟨ys,hy⟩ := chain_append (DensePassage.chain r (DensePassage.start ctx))
    (DensePassage.middle ctx)
  obtain ⟨zs,hz⟩ := chain_append
    (DensePassage.chain (DensePassage.chain r (DensePassage.start ctx))
      (DensePassage.middle ctx)) (DensePassage.endAt ctx)
  rw [hy,hx,List.append_assoc,List.append_assoc] at hz
  exact ⟨_,hz⟩

/-! A causal relation with the actual reader at every issued request.
The comparison tree may see arbitrary trailing words. -/

def Sync (H : Oracle) (p : Script) (q : Tree) (b : Nat → Nat) : Prop :=
  ∀ i, i < (keys H p).length →
    let ds := answers H ((keys H p).take i)
    (postedWords p ds).length = b i ∧ offer q ds = (keys H p)[i]?

theorem sync_end (H : Oracle) (r : DenseStages.Output) (q : Tree) (b : Nat → Nat) :
    Sync H (.endAt r) q b := by
  intro i hi
  simp [keys] at hi

theorem sync_ask {H : Oracle} {w k : Words} {f : Seed → Script} {g : Seed → Tree}
    {len : k.length = 8} {b : Nat → Nat} (c : Nat → Nat)
    (here : b 0 = w.length) (later : ∀ i, b (i+1) = w.length + c i)
    (next : Sync H (f (DenseJournal.read k H).value) (g (DenseJournal.read k H).value) c) :
    Sync H (.ask w k f) (.ask k len g) b := by
  intro i hi
  cases i with
  | zero => exact ⟨here.symm,rfl⟩
  | succ i =>
    rw [keys,List.length_cons] at hi
    obtain ⟨size,eq⟩ := next i (Nat.lt_of_succ_lt_succ hi)
    dsimp only
    rw [keys,List.take_succ_cons,answers,List.map_cons,postedWords,
      List.length_append,later,DenseDrawPrefix.ask_cons,List.getElem?_cons_succ]
    exact ⟨congrArg (w.length + ·) size,eq⟩

theorem sync_take {H : Oracle} {p : Script} {q : Tree} {b : Nat → Nat}
    (h : Sync H p q b) (i : Nat) (hi : i ≤ (keys H p).length) :
    (DenseDrawTree.evalTree H q).take i = (keys H p).take i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lt : i < (keys H p).length := hi
    have eq := (h i lt).2
    have pre := ih (Nat.le_of_lt lt)
    have nth := DenseDrawTree.next q H i
    rw [pre,eq] at nth
    rw [List.take_add_one,List.take_add_one,pre,nth]

def ops (n d : Nat) (tail : List Op) :=
  (pairs n d).flatMap DenseAbsorbs.layer ++ tail

theorem ops_cons (n d : Nat) (tail : List Op) :
    ops (n+1) d tail = List.replicate d coeff ++
      (⟨24,2⟩ : Op) :: ops n (d+1) tail := by
  simp only [ops,pairs,List.flatMap_cons,DenseAbsorbs.layer,DenseGkr.Kind.size,
    DenseGkr.Kind.count,DenseAbsorbs.width,List.append_assoc,List.cons_append,List.nil_append]

theorem packet_cost (d : Nat) (ks : List Op) (i : Nat) :
    need (List.replicate d coeff ++ ks) i = 24*d + need ks i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ,List.cons_append,need]
    change 24 + (if i < 0 then 0 else need (List.replicate d coeff ++ ks) (i-0)) = _
    rw [ite_eq_right (Nat.not_lt_zero i),Nat.sub_zero,ih]
    omega

theorem ops_cost (n d : Nat) (tail : List Op) (i : Nat) :
    need (ops (n+1) d tail) i =
      24*d + (24 + if i < 1 then 0 else need (ops n (d+1) tail) (i-1)) := by
  rw [ops_cons,packet_cost,need]
  rfl

/-- Each guarded coefficient packet consumes exactly 24 words and changes
the chaining value without issuing an ordinary query. -/
theorem coefficients {b : Elem} {ps : List Elem} {s : Seed} {q : Gkr.Request}
    {r : DenseSteps.Report} {v : DenseChildren.Quad}
    (tr : DenseSteps.Trace Blake.hashes b ps s q r) (ok : r.result = .done v)
    (rest : Words) (prior : Nat) (tail : List Op) :
    compile ⟨s,r.sent ++ rest,prior⟩ (List.replicate ps.length coeff ++ tail) =
      compile ⟨r.seed,rest,prior⟩ tail := by
  induction tr with
  | done => rfl
  | stopped => cases ok
  | step s q p ps w r _ len _ _ ih =>
    have take : (w ++ (r.sent ++ rest)).take 24 = w := by rw [← len,List.take_left]
    have drop : (w ++ (r.sent ++ rest)).drop 24 = r.sent ++ rest := by
      rw [← len,List.drop_left]
    simp only [DenseSteps.Report.prepend,List.length_cons,List.replicate_succ,
      List.cons_append,List.append_assoc]
    rw [compile]
    change compile ⟨Blake.hashes.chain s ((w ++ (r.sent ++ rest)).take 24),
      (w ++ (r.sent ++ rest)).drop 24,prior⟩ _ = _
    rw [take,drop]
    exact ih ok

theorem product_reader {a : Layer} {r : DenseSteps.Report} {v : DenseChildren.Quad}
    (tr : DenseSteps.Trace Blake.hashes a.base a.point a.seed a.request r)
    (ok : r.result = .done v) (n prior : Nat) (tail : List Op) (rest : Words) :
    compile ⟨a.seed,(r.sent ++ pack v) ++ rest,prior⟩ (ops (n+1) a.point.length tail) =
      .ask (List.ofFn (splitSeed r v)) List.length_ofFn
        (fun d => compile ⟨d,rest,prior+2⟩ (ops n (a.point.length+1) tail)) := by
  have len := DenseChildren.width v
  have take : (pack v ++ rest).take 24 = pack v := by rw [← len,List.take_left]
  have drop : (pack v ++ rest).drop 24 = rest := by rw [← len,List.drop_left]
  rw [ops_cons,List.append_assoc,coefficients tr ok]
  simp only [compile,DenseDrawTree.block,take,drop,splitSeed]

theorem lifted_eq (H : Oracle) (r : DenseSteps.Report) (v : DenseChildren.Quad) :
    liftedAt r v (DenseJournal.read (List.ofFn (splitSeed r v)) H).value =
      DenseStages.advance H r v := by
  unfold DenseStages.advance DenseGkr.splitPair
  change _ = lifted r.draws
    (Gkr.draw (DenseCascade.hashes H) (splitSeed r v) 2) (pack v)
  rw [← (DenseCascade.drawn_value _ _ H).1,two]
  rfl

theorem layer_sync (x y : Nat → Elem) (H : Oracle) (n : Nat) (a : Layer)
    (ok : Ready x y n a) (prior : Nat) (tail : List Op) (suffix : Words) :
    let p := layers x y n a
    let ks := ops n a.point.length tail
    Sync H p (compile ⟨a.seed,(result H p).sent ++ suffix,prior⟩ ks) (need ks) := by
  induction n generalizing a prior with
  | zero =>
    dsimp only
    rw [layers]
    exact sync_end H _ _ _
  | succ n ih =>
    unfold Ready at ok
    rw [DenseProduct.RightAt] at ok
    obtain ⟨tr,truth⟩ := DenseSteps.generated Blake.hashes a.seed
      (DenseChildren.initial x y n) ok (Ext.horner_valid _ _)
    let r := stage x y n a
    change DenseSteps.Trace Blake.hashes a.base a.point a.seed a.request r at tr
    dsimp only
    rw [layers]
    cases he : (stage x y n a).result with
    | stopped => exact sync_end H _ _ _
    | done v =>
      change r.result = .done v at he
      have info := DenseSteps.extent tr
      have count : r.draws.length = a.point.length := by
        have c := info.2
        rw [he] at c
        exact c
      have width : (r.sent ++ pack v).length = 24*a.point.length + 24 := by
        rw [List.length_append, info.1, count, DenseChildren.width]
      let d := (DenseJournal.read (List.ofFn (splitSeed r v)) H).value
      have nextReady : Ready x y n (liftedAt r v d) := by
        dsimp only [d]
        rw [lifted_eq]
        exact DenseSteps.split truth he (DenseCascade.hashes H)
      have dim : (liftedAt r v d).point.length = a.point.length+1 := by
        change r.draws.length + 1 = _
        rw [count]
      have further := ih (liftedAt r v d) nextReady (prior+2)
      dsimp only at further
      rw [dim] at further
      let f := fun z => layers x y n (liftedAt r v z)
      change Sync H (.ask (r.sent ++ pack v) (List.ofFn (splitSeed r v)) f)
        (compile ⟨a.seed,((r.sent ++ pack v) ++ (result H (f d)).sent) ++ suffix,prior⟩
          (ops (n+1) a.point.length tail)) (need (ops (n+1) a.point.length tail))
      rw [List.append_assoc (r.sent ++ pack v), product_reader (a := a) tr he]
      apply sync_ask (need (ops n (a.point.length+1) tail))
      · rw [ops_cost,width]
        simp
      · intro i
        rw [ops_cost,width,ite_eq_right (show ¬ i+1 < 1 by omega),
          Nat.add_sub_cancel,Nat.add_assoc]
      · exact further

def remaining : List Op :=
  ops 20 4 ([DenseGkr.Kind.standard 2 4,.standard 4 8,.standard 8 34].flatMap DenseAbsorbs.layer)

theorem plan : DenseAbsorbs.plan = (⟨192,4⟩ : Op) :: remaining := by
  rw [DenseAbsorbs.plan,DenseGenSegment.plan,List.flatMap_append]
  rfl

def debit (n : Nat) (b : Nat → Nat) : Nat → Nat
  | 0 => n
  | i+1 => n + b i

def cuts := debit 0 (debit 330 (debit 0 (debit 0 (need remaining))))

theorem cuts_eq (i : Nat) (hi : i < 24) : cuts i = bound i := by
  cases i with
  | zero => rfl
  | succ i =>
    have ar : DenseDrawPrefix.asks DenseAbsorbs.plan = 23 := DenseAbsorbs.sizes.2.2.2.2
    rw [bound,ar,ite_eq_left (show i < 23 by omega),plan,need]
    change cuts (i+1) = 138 + (192 + if i < 3 then 0 else need remaining (i-3))
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i =>
          rw [ite_eq_right (show ¬ i+1+1+1 < 3 by omega),show i+1+1+1-3=i by omega]
          simp only [cuts,debit,Nat.zero_add,← Nat.add_assoc]

def frontTree (first : Words) (len : first.length = 8) (ws rest : Words) : Tree :=
  .ask first len fun d =>
  .ask (List.ofFn (introSeed d ws)) List.length_ofFn fun u =>
  .ask (List.ofFn u) List.length_ofFn fun v =>
  .ask (List.ofFn v) List.length_ofFn fun z =>
  compile ⟨z,rest,7⟩ remaining

theorem front_reader {first lead ws : Words} (len : first.length = 8)
    (wide : lead.length = 138) (size : ws.length = 192) (rest : Words) :
    beginDraws ((lead ++ ws) ++ rest) first = frontTree first len ws rest := by
  have skip : ((lead ++ ws) ++ rest).drop 138 = ws ++ rest := by
    rw [List.append_assoc,← wide,List.drop_left]
  have left : (ws ++ rest).take 192 = ws := by rw [← size,List.take_left]
  have right : (ws ++ rest).drop 192 = rest := by rw [← size,List.drop_left]
  simp only [beginDraws,dite_eq_left len,skip,plan,compile,left,right,
    DenseDrawTree.block,frontTree,introSeed]

theorem start_sync (x y : Nat → Elem) (H : Oracle) (v : View)
    (wide : (DenseCausal.lead v).length = 138) (first : Words)
    (len : first.length = 8) (suffix : Words) :
    let p := script x y v first
    Sync H p (beginDraws ((result H p).sent ++ suffix) first) cuts := by
  let ws := DenseOrigin.frame x y 20
  let d := (DenseJournal.read first H).value
  let u := (DenseJournal.read (List.ofFn (introSeed d ws)) H).value
  let t := (DenseJournal.read (List.ofFn u) H).value
  let z := (DenseJournal.read (List.ofFn t) H).value
  let a := enter ws d u t z
  have init : a.point.length = 4 ∧ Ready x y 20 a :=
    DenseOrigin.initial x y 19
      (List.ofFn (introSeed d ws) ++ (List.ofFn u ++ (List.ofFn t ++ List.ofFn z)),z)
  have later := layer_sync x y H 20 a init.2 7
    ([DenseGkr.Kind.standard 2 4,.standard 4 8,.standard 8 34].flatMap DenseAbsorbs.layer) suffix
  dsimp only at later
  rw [init.1] at later
  have bytes : (result H (script x y v first)).sent =
      (DenseCausal.lead v ++ ws) ++ (result H (layers x y 20 a)).sent := by
    simp only [script,start,result,DenseStages.Output.prepend,List.nil_append,a,z,t,u,d,ws]
  dsimp only
  rw [bytes,List.append_assoc (DenseCausal.lead v ++ ws),
    front_reader len wide (DenseOrigin.width x y 20)]
  unfold script start frontTree cuts
  refine sync_ask (debit 330 (debit 0 (debit 0 (need remaining)))) ?_ ?_ ?_
  · rfl
  · intro i; rfl
  have width : (DenseCausal.lead v ++ DenseOrigin.frame x y 20).length = 330 := by
    rw [List.length_append,wide,DenseOrigin.width]
  refine sync_ask (debit 0 (debit 0 (need remaining))) ?_ ?_ ?_
  · exact width.symm
  · intro i; rw [debit,width]
  refine sync_ask (debit 0 (need remaining)) ?_ ?_ ?_
  · rfl
  · intro i; rfl
  refine sync_ask (need remaining) ?_ ?_ ?_
  · rfl
  · intro i; rfl
  exact later

theorem layer_count (x y : Nat → Elem) (H : Oracle) (n : Nat) (a : Layer) :
    (keys H (layers x y n a)).length ≤ n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [layers]
    cases (stage x y n a).result with
    | stopped => exact Nat.zero_le _
    | done v =>
      rw [keys,List.length_cons]
      exact Nat.succ_le_succ (ih _)

theorem count (j : Masks.Job) (v : View) (e first : Words) (H : Oracle) :
    (keys H (build j v e first)).length ≤ 24 := by
  simp only [build,script,start,keys,List.length_cons]
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (layer_count _ _ _ _ _))))

/-- A cut at an issued occurrence. The index is in chronological order,
including repeated keys. No relation between the trailing words and H is needed. -/
theorem at_input (j : Masks.Job) (v : View) (e : Words) (H : Oracle)
    (wide : (DenseCausal.lead v).length = 138) {first : Words} (len : first.length = 8)
    (suffix : Words) (i : Nat) (lt : i < (keys H (build j v e first)).length) :
    let p := build j v e first
    let ds := answers H ((keys H p).take i)
    let xs := (result H p).sent ++ suffix
    let w := postedWords p ds
    closed p ds = none ∧ w.length = bound i ∧ w = xs.take (bound i) ∧
      offer (beginDraws w first) ds = (keys H p)[i]? ∧
      offer (beginDraws xs first) ds = (keys H p)[i]? := by
  intro p ds xs w
  have sync : Sync H p (beginDraws xs first) cuts :=
    start_sync _ _ H v wide first len suffix
  obtain ⟨sz,hit⟩ := sync i lt
  obtain ⟨stop,rest,hrest⟩ := pending H p i lt
  have lt24 := Nat.lt_of_lt_of_le lt (count j v e first H)
  have size : w.length = bound i := sz.trans (cuts_eq i lt24)
  have take : w = xs.take (bound i) := by
    have pre : xs = w ++ (rest ++ suffix) := by
      dsimp only [xs]
      rw [hrest,List.append_assoc]
    rw [pre,← size,List.take_left]
  have amount : ds.length = i := by
    rw [show ds = answers H ((keys H p).take i) from rfl,answers,List.length_map,
      List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]
  have eq : w.take (bound ds.length) = xs.take (bound ds.length) := by
    rw [amount,← take,List.take_of_length_le size.le]
  exact ⟨stop,size,take,(DenseDrawPrefix.offer_prefix first ds eq).trans hit,hit⟩

theorem reader_prefix (j : Masks.Job) (v : View) (e : Words) (H : Oracle)
    (wide : (DenseCausal.lead v).length = 138) {first : Words} (len : first.length = 8)
    (suffix : Words) :
    let p := build j v e first
    (DenseDrawTree.evalTree H (beginDraws ((result H p).sent ++ suffix) first)).take
      (keys H p).length = keys H p := by
  intro p
  have h : Sync H p (beginDraws ((result H p).sent ++ suffix) first) cuts :=
    start_sync _ _ H v wide first len suffix
  exact (sync_take h _ (le_refl _)).trans (List.take_of_length_le (le_refl _))

/-! Public caller. The final standard layers run only after the product
sender terminates. A guarded return never requests a speculative split. -/

def provide (j : Masks.Job) (v : View) (e : Words) (hs : List Notice) (_ : Nat) : Words :=
  match trigger (signals hs) with
  | none => []
  | some first => postedWords (build j v e first) (replies hs)

def report (j : Masks.Job) (v : View) (e : Words) (hs : List Notice) : Option DenseStages.Output :=
  match trigger (signals hs) with
  | none => none
  | some first => (closed (build j v e first) (replies hs)).map (complete j v e)

def requestBatch (m : Nat) (out : DenseStages.Output) : Instruction m :=
  match out.status with
  | .stopped .. => .stop
  | .ready a => .worker (.launch ⟨a.seed,11⟩)

def bootCtl (s : Seed) := DenseDrawBoot.controller s (fun _ => none)

def caller (m : Nat) (s : Seed) (j : Masks.Job) (v : View) (e : Words) : Policy m :=
  fun hs =>
    match report j v e hs with
    | none => DenseDrawPrefix.adaptive m (bootCtl s) (provide j v e) hs
    | some out => requestBatch m out

theorem choice (m : Nat) (s : Seed) (j : Masks.Job) (v : View) (e : Words) (H : Oracle)
    (wide : (DenseCausal.lead v).length = 138)
    {first : Words} (len : first.length = 8) {hs : List Notice}
    (active : trigger (signals hs) = some first)
    {past rest : List Words} {k : Words}
    (part : keys H (build j v e first) = past ++ k :: rest)
    (prior : replies hs = answers H past) :
    ∃ h, caller m s j v e hs = .regular k h := by
  have lt : past.length < (keys H (build j v e first)).length := by
    rw [part,List.length_append,List.length_cons]
    omega
  have info := at_input j v e H wide len [] past.length lt
  dsimp only at info
  rw [part,List.take_left,List.getElem?_append_right (le_refl _),
    Nat.sub_self,List.getElem?_cons_zero] at info
  obtain ⟨stop,size,_,hit,_⟩ := info
  have ds : (answers H past).length = past.length := by rw [answers,List.length_map]
  have no : report j v e hs = none := by
    simp only [report,active,prior,stop,Option.map_none]
  rw [caller,no]
  change ∃ h, DenseDrawPolicy.policy m
    ((provide j v e hs (bound (replies hs).length)).take (bound (replies hs).length))
    (bootCtl s) hs = .regular k h
  apply DenseDrawPolicy.answer m active
  simp only [provide,active,prior,ds,List.take_of_length_le size.le]
  exact hit

theorem run_draws (m : Nat) (s : Seed) (j : Masks.Job) (v : View) (e : Words)
    (H : Oracle) (wide : (DenseCausal.lead v).length = 138)
    {first : Words} (len : first.length = 8) {f : Frame}
    (active : trigger (signals f.history) = some first) (live : DenseMix.proceed f = true)
    (past ks rest : List Words) (part : keys H (build j v e first) = past ++ (ks ++ rest))
    (prior : replies f.history = answers H past) (n : Nat) :
    DenseMix.run (caller m s j v e) (ks.length + n) f H =
      let y := DenseMix.run (caller m s j v e) n (ks.foldl (push H) f) H
      ⟨y.value,ledger H ks ++ y.log⟩ := by
  induction ks generalizing f past with
  | nil =>
    rw [List.length_nil,Nat.zero_add]
    rfl
  | cons k ks ih =>
    rw [List.cons_append] at part
    obtain ⟨h,act⟩ := choice m s j v e H wide len active part prior
    obtain ⟨sig,ds,_⟩ := DenseDrawPolicy.regular H f k
    have step := ih (f := push H f k) (by rw [sig,active]) live (past ++ [k])
      (by rw [part,List.append_assoc,List.singleton_append])
      (by rw [ds,prior]; simp only [answers,List.map_append])
    rw [List.length_cons,Nat.succ_add,DenseMix.run,ite_eq_left live,act]
    change (let a := DenseMix.run (caller m s j v e) (ks.length+n) (push H f k) H
            (⟨a.value,[.full k (H k)] ++ a.log⟩ : DenseJournal.Entry Frame)) = _
    rw [step]
    rfl

open DenseDrawBoot (after lookupLog continueWith)
open DenseDriver (Node)
open DenseLookup (root)

theorem boot (m n : Nat) (s : Seed) (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    let p := caller m s j v e
    DenseMix.run p (n+6) DenseMix.boot H =
      let y := DenseMix.run p n (after s H) H
      ⟨y.value,lookupLog s H ++ y.log⟩ := by
  intro p
  have bits : (DenseLookup.initial s).bits ≤ 16 := by change 0 ≤ 16; decide
  have ok : 0 < NativeWorkSchedule.limit := by decide
  rw [DenseDrawBoot.step H (n+5) (a := .launch (DenseLookup.initial s))
    rfl rfl (DenseSerial.launch bits 0 0)]
  dsimp only
  rw [DenseDrawBoot.step H (n+4) (a := .worker (.issue 0))
    rfl rfl (DenseSerial.reserve bits ok 0 1)]
  dsimp only
  rw [DenseDrawBoot.step H (n+3) (a := .worker (.complete 1))
    rfl rfl (DenseDrawBoot.deliver s (H (root s) 0))]
  dsimp only
  rw [DenseDrawBoot.step H (n+2) (a := .join) rfl rfl
    (DenseSerial.join ok (DenseLookup.initial s) 0 3)]
  dsimp only
  have verify : DenseDriver.next ⟨4,0,.verify (DenseDrawBoot.report s)⟩ .digest =
      some (.verify (root s) (DenseDriver.digest ⟨4,0,.verify (DenseDrawBoot.report s)⟩
        (DenseDrawBoot.report s))) := rfl
  rw [DenseDrawBoot.step H (n+1) (a := .digest) rfl rfl verify]
  dsimp only
  have pub : DenseDriver.next
      ⟨5,0,.publish (DenseDrawBoot.report s) (List.ofFn (H (root s)))⟩ .report =
      some (.skip ⟨⟨6,1,.idle⟩,.report (DenseDrawBoot.report s),.event 1⟩) := rfl
  simp only [continueWith, Node.run, DenseDrawBoot.digest]
  rw [DenseDrawBoot.step H n (a := .report) rfl rfl pub]
  rfl

def reached (s : Seed) (p : Script) (H : Oracle) : Frame :=
  (keys H p).foldl (push H) (after s H)

theorem handoff (s : Seed) (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    let p := build j v e (publicKey s H)
    let f := reached s p H
    report j v e f.history = some (complete j v e (result H p)) ∧
      f.cursor = ⟨6,1,.idle⟩ ∧ f.live = true ∧
      replies f.history = answers H (keys H p) := by
  intro p f
  obtain ⟨sig,ds,cur,_,live⟩ := DenseDrawPolicy.pushAll H (after s H) (keys H p)
  rw [(DenseDrawPosted.public_boot s H).2.2,List.nil_append] at ds
  have active : trigger (signals f.history) = some (publicKey s H) := by
    unfold f reached
    rw [sig]
    exact (DenseDrawPosted.public_boot s H).2.1
  refine ⟨?_,cur,live,ds⟩
  change replies f.history = answers H (keys H p) at ds
  rw [report,active,ds]
  exact congrArg (Option.map (complete j v e)) (finish H p)

theorem execute (m : Nat) (s : Seed) (j : Masks.Job) (v : View) (e : Words)
    (H : Oracle) (wide : (DenseCausal.lead v).length = 138) (n : Nat) :
    let p := build j v e (publicKey s H)
    let c := caller m s j v e
    DenseMix.run c ((keys H p).length + n + 6) DenseMix.boot H =
      let y := DenseMix.run c n (reached s p H) H
      ⟨y.value,lookupLog s H ++ (ledger H (keys H p) ++ y.log)⟩ := by
  intro p c
  have r := run_draws m s j v e H wide (first := publicKey s H) List.length_ofFn
    (f := after s H) (DenseDrawPosted.public_boot s H).2.1 rfl [] (keys H p) []
    (by rw [List.nil_append,List.append_nil]) rfl n
  rw [boot m ((keys H p).length + n) s j v e H]
  dsimp only
  rw [r]
  rfl

/-- Evaluate the actual caller only as far as the next offer. The fuel
is the number of earlier regular calls plus the six lookup commands. -/
theorem pause (m : Nat) (s : Seed) (j : Masks.Job) (v : View) (e : Words)
    (H : Oracle) (wide : (DenseCausal.lead v).length = 138)
    (i : Nat) (le : i ≤ (keys H (build j v e (publicKey s H))).length) :
    let p := build j v e (publicKey s H)
    let past := (keys H p).take i
    let r := DenseMix.run (caller m s j v e) (i+6) DenseMix.boot H
    r.log = lookupLog s H ++ ledger H past ∧
      trigger (signals r.value.history) = some (publicKey s H) ∧
      replies r.value.history = answers H past := by
  intro p past r
  have run := run_draws m s j v e H wide (first := publicKey s H) List.length_ofFn
    (f := after s H) (DenseDrawPosted.public_boot s H).2.1 rfl [] past
    ((keys H p).drop i) (by rw [List.nil_append]; exact (List.take_append_drop i _).symm)
    rfl 0
  have len : past.length = i := by
    unfold past
    rw [List.length_take,Nat.min_eq_left le]
  rw [len,Nat.add_zero] at run
  have prefixRun : r = ⟨past.foldl (push H) (after s H),lookupLog s H ++ ledger H past⟩ := by
    unfold r
    rw [boot m i]
    dsimp only
    rw [run]
    simp only [DenseMix.run,DenseJournal.fixed,List.append_nil]
  rw [prefixRun]
  obtain ⟨sig,ds,_⟩ := DenseDrawPolicy.pushAll H (after s H) past
  rw [(DenseDrawPosted.public_boot s H).2.2,List.nil_append] at ds
  refine ⟨rfl,?_,ds⟩
  change trigger (signals (past.foldl (push H) (after s H)).history) = _
  rw [sig]
  exact (DenseDrawPosted.public_boot s H).2.1

/-- A product halt leaves a strict deficit of public replies. A standard
halt can also occur after all twenty-four replies have been received. -/
theorem short (j : Masks.Job) (v : View) (e : Words) (H : Oracle)
    (wide : (DenseCausal.lead v).length = 138)
    (lt : (keys H (generated j v e H)).length < 24) :
    ∃ n why, (DenseLaunch.gkr j v e H).value.status = .stopped n why := by
  let x := DenseWindow.column j v.tops e false
  let y := DenseWindow.column j v.tops e true
  let p := generated j v e H
  change (keys H p).length < 24 at lt
  have stopped : ∃ n why, (result H p).status = .stopped n why := by
    cases st : (result H p).status with
    | stopped n why => exact ⟨n,why,rfl⟩
    | ready a =>
      have size : (DenseCausal.run x y 19 v e H).log.length = 27 := by
        have status : (DenseCausal.run x y 19 v e H).value.status = .ready a := by
          rw [sender]
          exact st
        have rel := DenseCausal.release x y v e H wide
        dsimp only at rel
        rw [status] at rel
        exact rel.2.2.1
      rw [sender] at size
      simp only [lookupLog,ledger,List.length_cons,List.length_append,List.length_nil,
        List.length_map] at size
      change 2 + (keys H p).length + 1 = 27 at size
      omega
  obtain ⟨n,why,st⟩ := stopped
  rw [journal]
  change ∃ n why, (complete j v e (result H p)).status = .stopped n why
  exact ⟨n,why,by simp only [complete,DensePassage.complete,DensePassage.chain,st]⟩

theorem ready_count (j : Masks.Job) (v : View) (e : Words) (H : Oracle)
    (wide : (DenseCausal.lead v).length = 138) {a : Layer}
    (ready : (DenseLaunch.gkr j v e H).value.status = .ready a) :
    (keys H (generated j v e H)).length = 24 := by
  have le : (keys H (generated j v e H)).length ≤ 24 := count ..
  by_contra ne
  obtain ⟨n,why,halt⟩ := short j v e H wide (by omega)
  rw [ready] at halt
  cases halt

theorem stopped_rest {m : Nat} (p : Policy m) (H : Oracle) (f : Frame)
    (go : DenseMix.proceed f = true) (stop : p f.history = .stop) (n : Nat) :
    (DenseMix.run p (n+1) f H).log = [] ∧
    (DenseMix.run p (n+1) f H).value.history = f.history := by
  have idle : DenseMix.run p n {f with live := false} H = ⟨{f with live := false},[]⟩ := by
    cases n with
    | zero => rw [DenseMix.run]; rfl
    | succ n => simp only [DenseMix.run,DenseMix.proceed,Bool.false_and,
        Bool.false_eq_true,↓reduceIte,DenseJournal.fixed]
  rw [DenseMix.run,ite_eq_left go,stop]
  simp only [DenseMix.advance,nextCall,DenseJournal.fixed,idle,List.nil_append,and_self]

/-- Fixed fuel on every table. Neither a successful layer nor the actual
number of product splits is an input to the policy or to the fuel limit. -/
theorem thirty (m : Nat) (j : Masks.Job) (v : View) (e : Words) (H : Oracle)
    (wide : (DenseCausal.lead v).length = 138) :
    let s := initial v e H
    let c := caller m s j v e
    let y := DenseMix.run c 30 DenseMix.boot H
    let g := DenseLaunch.gkr j v e H
    g.log = .full (DenseLookup.header v e) (H (DenseLookup.header v e)) :: y.log ∧
      report j v e y.value.history = some g.value ∧
      c y.value.history = requestBatch m g.value := by
  intro s c y g
  let p := generated j v e H
  let f := reached s p H
  have seen : report j v e f.history = some g.value := by
    dsimp only [g]
    rw [journal]
    exact (handoff s j v e H).1
  have cmd : c f.history = requestBatch m g.value := by
    dsimp only [c,caller]
    rw [seen]
  have go : DenseMix.proceed f = true := by
    obtain ⟨_,cur,live,_⟩ := handoff s j v e H
    change f.cursor = _ at cur
    change f.live = _ at live
    rw [DenseMix.proceed,cur,live]
    rfl
  have le : (keys H p).length ≤ 24 := count ..
  let n := 24 - (keys H p).length
  have rest : (DenseMix.run c n f H).log = [] ∧
      (DenseMix.run c n f H).value.history = f.history := by
    by_cases h : (keys H p).length = 24
    · rw [show n = 0 by unfold n; omega,DenseMix.run]
      exact ⟨rfl,rfl⟩
    · have lt : (keys H p).length < 24 := by omega
      obtain ⟨k,why,halt⟩ := short j v e H wide lt
      have stop : c f.history = .stop := by
        rw [cmd,requestBatch,show g.value.status = .stopped k why from halt]
      rw [show n = (n-1)+1 by unfold n; omega]
      exact stopped_rest c H f go stop _
  have run : y = ⟨(DenseMix.run c n f H).value,
      lookupLog s H ++ (ledger H (keys H p) ++ (DenseMix.run c n f H).log)⟩ := by
    have eq := execute m s j v e H wide n
    change DenseMix.run c ((keys H p).length + n + 6) DenseMix.boot H = _ at eq
    rw [show (keys H p).length + n + 6 = 30 by unfold n; omega] at eq
    exact eq
  rw [run,rest.1,List.append_nil]
  have log : g.log = .full (DenseLookup.header v e) (H (DenseLookup.header v e)) ::
      (lookupLog s H ++ ledger H (keys H p)) := by
    dsimp only [g]
    rw [journal]
  have sent : report j v e (DenseMix.run c n f H).value.history = some g.value := by
    rw [rest.2]
    exact seen
  have act : c (DenseMix.run c n f H).value.history = requestBatch m g.value := by
    rw [rest.2]
    exact cmd
  exact ⟨log,sent,act⟩

/-- The launch key comes from the reconstructed layer, before either
nonce word or any batch answer is available. -/
theorem launch (m : Nat) (j : Masks.Job) (v : View) (e : Words) (H : Oracle)
    (wide : (DenseCausal.lead v).length = 138) {a : Layer}
    (ready : (DenseLaunch.gkr j v e H).value.status = .ready a) :
    let s := initial v e H
    let c := caller m s j v e
    let y := DenseMix.run c 30 DenseMix.boot H
    c y.value.history = .worker (.launch ⟨a.seed,11⟩) ∧
    DenseLaunch.launch j v e H =
      let w := DenseJournal.search ⟨a.seed,11⟩ H
      ⟨((DenseLaunch.gkr j v e H).value,some w.value),
        .full (DenseLookup.header v e) (H (DenseLookup.header v e)) :: (y.log ++ w.log)⟩ := by
  obtain ⟨log,_,cmd⟩ := thirty m j v e H wide
  rw [requestBatch,ready] at cmd
  refine ⟨cmd,?_⟩
  rw [DenseLaunch.issued j v e H a ready,log,List.cons_append]

/-! Concrete posting, including lookup issue, completion, join and publication. -/

open DenseDrawPosted (firstWorkerPart worker_iff worker_ok launch_iff)
open DenseMixTrace (posted)

/-- The seventh worker notice is the batch launch. Later actions are
selected by any continuation on the same public history. On a guarded
stop no extra notice is generated and the continuation is not entered. -/
def route {m : Nat} (p later : Policy m) : Policy m := fun hs =>
  if (signals hs).length ≤ 6 then p hs else later hs

theorem route_later {m : Nat} (p later : Policy m) (hs : List Notice)
    (h : 6 < (signals hs).length) : route p later hs = later hs := by
  rw [route,ite_eq_right (Nat.not_le_of_lt h)]

theorem posted_boot (m : Nat) (later : Policy m) (s : Seed) (j : Masks.Job) (v : View) (e : Words)
    (js : List DenseWorkers.Job) (tail : List DenseMixTrace.Row) :
    posted (route (caller m s j v e) later) js (firstWorkerPart s ++ tail) DenseMix.boot ↔
      js.head?.map DenseDispatch.input = some (DenseLookup.initial s) ∧
      posted (route (caller m s j v e) later) js tail (after s concrete) := by
  have bits : (DenseLookup.initial s).bits ≤ 16 := by change 0 ≤ 16; decide
  have room : 0 < NativeWorkSchedule.limit := by decide
  let w := concrete (root s) 0
  let d := List.ofFn (concrete (root s))
  change posted (route (caller m s j v e) later) js
    (.worker (.start 0) ::
     .worker (.work (.probe 0 (DenseSerial.packet (DenseLookup.initial s) 0 w))) ::
     .worker (.work (.complete 1)) :: .worker (.event 0) ::
     .worker (.digest 0 d) :: .worker (.event 1) :: tail) DenseMix.boot ↔ _
  refine Iff.trans (worker_iff (DenseSerial.launch bits 0 0) ?_ ?_) ?_
  · rfl
  · rfl
  refine and_congr (launch_iff js s) ?_
  refine Iff.trans (worker_ok (DenseSerial.reserve bits room 0 1) ?_ ?_ ?_) ?_
  · rfl
  · rfl
  · rfl
  refine Iff.trans (worker_ok (DenseDrawBoot.deliver s w) ?_ ?_ ?_) ?_
  · rfl
  · rfl
  · rfl
  refine Iff.trans (worker_ok (DenseSerial.join room (DenseLookup.initial s) 0 3) ?_ ?_ ?_) ?_
  · rfl
  · rfl
  · rfl
  have verify : DenseDriver.next ⟨4,0,.verify (DenseDrawBoot.report s)⟩ .digest =
      some (.verify (root s) (DenseDriver.digest ⟨4,0,.verify (DenseDrawBoot.report s)⟩
        (DenseDrawBoot.report s))) := rfl
  refine Iff.trans (worker_ok verify ?_ ?_ ?_) ?_
  · rfl
  · rfl
  · rfl
  have pub : DenseDriver.next ⟨5,0,.publish (DenseDrawBoot.report s) d⟩ .report =
      some (.skip ⟨⟨6,1,.idle⟩,.report (DenseDrawBoot.report s),.event 1⟩) := rfl
  simp only [continueWith,Node.run,DenseDrawBoot.digest]
  refine Iff.trans (worker_ok pub ?_ ?_ ?_) ?_ <;> rfl

theorem posted_draws (m : Nat) (later : Policy m) (s : Seed) (j : Masks.Job) (v : View) (e : Words)
    (wide : (DenseCausal.lead v).length = 138)
    {first : Words} (len : first.length = 8) {f : Frame}
    (active : trigger (signals f.history) = some first)
    (early : (signals f.history).length = 6)
    (js : List DenseWorkers.Job) (tail : List DenseMixTrace.Row)
    (past ks : List Words) (part : keys concrete (build j v e first) = past ++ ks)
    (prior : replies f.history = answers concrete past) :
    posted (route (caller m s j v e) later) js (ks.map DenseMixTrace.Row.regular ++ tail) f ↔
    posted (route (caller m s j v e) later) js tail (ks.foldl (push concrete) f) := by
  induction ks generalizing f past with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨h,act⟩ := choice m s j v e concrete wide len active part prior
    have cmd : route (caller m s j v e) later f.history = .regular k h := by
      rw [route,early,ite_eq_left (Nat.le_refl _)]
      exact act
    rw [List.map_cons,List.cons_append,posted,cmd,List.foldl_cons]
    change (k = k ∧ posted _ _ _ (push concrete f k)) ↔ _
    rw [eq_self,true_and]
    obtain ⟨sig,ds,_⟩ := DenseDrawPolicy.regular concrete f k
    exact ih (f := push concrete f k) (by rw [sig,active]) (by rw [sig,early]) (past ++ [k])
      (by rw [part,List.append_assoc,List.singleton_append])
      (by rw [ds,prior]; simp only [answers,List.map_append])

theorem posted_exact (m : Nat) (later : Policy m) (j : Masks.Job) (v : View) (e : Words)
    (wide : (DenseCausal.lead v).length = 138)
    (js : List DenseWorkers.Job) (tail : List DenseMixTrace.Row) :
    let s := initial v e concrete
    let p := generated j v e concrete
    let c := route (caller m s j v e) later
    posted c js (firstWorkerPart s ++ ((keys concrete p).map DenseMixTrace.Row.regular ++ tail)) DenseMix.boot ↔
      js.head?.map DenseDispatch.input = some (DenseLookup.initial s) ∧
      posted c js tail (reached s p concrete) := by
  intro s p c
  exact (posted_boot m later s j v e js _).trans (and_congr Iff.rfl
    (posted_draws m later s j v e wide (first := publicKey s concrete) List.length_ofFn
      (f := after s concrete) (DenseDrawPosted.public_boot s concrete).2.1 rfl js tail []
      (keys concrete p) rfl rfl))

/-! Attach the physical depot, header and ordinary-call journal. -/

open DenseAffineBase (leaves)
open DenseHarvest (answer)
open scoped Classical
attribute [local irreducible] DenseProposal.produce DenseOutside.run DenseQueryCall.run
attribute [local irreducible] DenseBaseCall.run DenseBranches.make DenseSqueeze.send

noncomputable section

def publicRun (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words) :=
  nextCall (DenseDepot.build (leaves jobs)) fun img =>
    let v := DenseBaseCall.input base img
    nextCall (DenseJournal.read (DenseLookup.header v e)) fun s =>
    nextCall (DenseMix.run (caller m s (jobs 6) v e) 30 DenseMix.boot) fun y =>
      DenseJournal.fixed (report (jobs 6) v e y.history)

theorem checked (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words)
    (room : base.tops.length + e.length + 128 ≤ m+10) :
    DenseJournal.Checked m (publicRun m jobs base e) := by
  unfold publicRun
  apply DenseJournal.compose (DenseDepot.checked (m := m) (f := leaves jobs)
    (DenseGather.width (DenseSerialFFT.columns jobs)) (by omega))
  intro img
  refine DenseJournal.compose (DenseJournal.ordinary ?_) ?_
  · simp only [DenseLookup.header,DenseBaseCall.input,List.length_append,List.length_take]
    omega
  · intro s
    exact DenseJournal.compose (DenseMix.checked ..) (fun _ => DenseJournal.constant ..)

theorem all_tables (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words)
    (room : base.tops.length + e.length + 128 ≤ m+10) :
    let p := publicRun m jobs base e
    (∑ path ∈ DenseJournal.paths m p, DenseJournal.weight m path) =
      Fintype.card (Blocks.Table m) :=
  DenseJournal.conservation (checked m jobs base e room)

theorem lead_size (jobs : Masks.Jobs) (base : View) (H : Oracle)
    (eight : base.tops.length = 8) :
    (DenseCausal.lead (DenseSavedCall.source jobs base H)).length = 138 := by
  have cap : (DenseSavedCall.source jobs base H).init = (DenseDepot.build (leaves jobs) H).value.cap :=
    List.take_of_length_le (DenseDepot.count (leaves jobs) H).1.le
  rw [DenseCausal.lead,List.length_append,List.length_append,cap,(DenseDepot.count _ _).1]
  change base.tops.length + 128 + 2 = 138
  rw [eight]

theorem public_run (m : Nat) (jobs : Masks.Jobs) (base : View) (e : Words)
    (H : Oracle) (eight : base.tops.length = 8) :
    let d := DenseDepot.build (leaves jobs) H
    let g := DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base H) e H
    publicRun m jobs base e H = ⟨some g.value,d.log ++ g.log⟩ := by
  let v := DenseSavedCall.source jobs base H
  let h := DenseLookup.header v e
  let y := DenseMix.run (caller m (initial v e H) (jobs 6) v e) 30 DenseMix.boot H
  obtain ⟨log,out,_⟩ := thirty m (jobs 6) v e H (lead_size jobs base H eight)
  change (⟨report (jobs 6) v e y.value.history,
    (DenseDepot.build (leaves jobs) H).log ++
      ([.full h (H h)] ++ (y.log ++ []))⟩ : DenseJournal.Entry (Option DenseStages.Output)) =
    ⟨some (DenseLaunch.gkr (jobs 6) v e H).value,
     (DenseDepot.build (leaves jobs) H).log ++ (DenseLaunch.gkr (jobs 6) v e H).log⟩
  change report (jobs 6) v e y.value.history = _ at out
  rw [log,out,List.append_nil]
  rfl

/-! Prove the sender's extension to the transmitted word stream, including
all early exits. No equality to a future proof window is an input. -/

theorem sent_append (xs ys : Words) (n : Nat) (r : DenseDriver.Result) :
    ∃ t, DenseProposal.sent xs ys n r = xs ++ t := by
  unfold DenseProposal.sent
  split <;> simp only [DenseProposal.appendNonce,List.append_assoc] <;> exact ⟨_,rfl⟩

theorem proposal_append (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    ∃ t, (DenseProposal.produce j v e H).value.words =
      (DenseLaunch.gkr j v e H).value.sent ++ t := by
  cases state : (DenseLaunch.gkr j v e H).value.status with
  | stopped k why =>
    rw [DenseProposal.stopped k why state]
    exact ⟨[],(List.append_nil _).symm⟩
  | ready a =>
    cases win : answer (DenseJournal.search ⟨a.seed,11⟩ H).value with
    | none =>
      rw [DenseProposal.exhausted state win]
      exact ⟨[],(List.append_nil _).symm⟩
    | some pair =>
      obtain ⟨n,d⟩ := pair
      rw [DenseProposal.issued state win]
      exact sent_append _ _ _ _

theorem outside_append (j : Masks.Job) (v : View) (e : Words) (H : Oracle) :
    ∃ t, (DenseOutside.run j v e H).value.words =
      (DenseProposal.produce j v e H).value.words ++ t := by
  have aux (p : DenseProposal.Output) :
      ∃ t, (DenseOutside.after j p H).value.words = p.words ++ t := by
    generalize hx : DenseOutside.after j p = a
    unfold DenseOutside.after at hx
    split at hx <;> subst a
    · simp only [DenseOutside.send,nextCall,DenseJournal.fixed]
      exact ⟨_,rfl⟩
    · exact ⟨[],(List.append_nil _).symm⟩
  unfold DenseOutside.run
  exact aux _

theorem query_append (a : DenseContest.Policy) (j : Masks.Job) (v : View)
    (e : Words) (H : Oracle) :
    ∃ t, (DenseQueryCall.run a j v e H).value.words = (DenseOutside.run j v e H).value.words ++ t := by
  cases hit : DenseQueryCall.launch j (DenseOutside.run j v e H).value with
  | none =>
    rw [DenseQueryCall.halted a hit]
    exact ⟨[],(List.append_nil _).symm⟩
  | some seed =>
    rw [DenseQueryCall.issued a hit]
    exact ⟨_,rfl⟩

def wire (jobs : Masks.Jobs) (a : DenseContest.Policy) (base : View) (e : Words)
    (H : Oracle) := DenseBaseCall.transmitted (DenseIssuedRun.run jobs a base e H).value

theorem actual_words (jobs : Masks.Jobs) (a : DenseContest.Policy)
    (base : View) (e : Words) (H : Oracle) :
    ∃ tail, wire jobs a base e H =
      (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base H) e H).value.sent ++ tail := by
  let v := DenseSavedCall.source jobs base H
  have origin : (DenseIssuedRun.run jobs a base e H).value.prior =
      (DenseQueryCall.run a (jobs 6) v e H).value :=
    (DenseBaseCall.chronology (leaves jobs) a (jobs 6)
      (DenseBaseComplete.view (DenseSerialFFT.columns jobs) base) e H).1
  obtain ⟨xs,one⟩ := proposal_append (jobs 6) v e H
  obtain ⟨ys,two'⟩ := outside_append (jobs 6) v e H
  obtain ⟨zs,three⟩ := query_append a (jobs 6) v e H
  rw [wire,DenseBaseCall.transmitted,origin,three,two',one]
  simp only [List.append_assoc]
  exact ⟨_,rfl⟩

theorem through_wire (jobs : Masks.Jobs) (a : DenseContest.Policy)
    (base : View) (e : Words) (H : Oracle) :
    let v := DenseSavedCall.source jobs base H
    let p := generated (jobs 6) v e H
    ∃ tail, wire jobs a base e H = (result H p).sent ++ tail := by
  intro v p
  obtain ⟨xs,eq⟩ := actual_words jobs a base e H
  rw [journal] at eq
  change wire jobs a base e H = (complete (jobs 6) v e (result H p)).sent ++ xs at eq
  obtain ⟨ys,ext⟩ := extends_result (jobs 6) v e (result H p)
  rw [ext,List.append_assoc] at eq
  exact ⟨_,eq⟩

/-- The prefix used in the action is computed from the first public digest
and precisely the earlier regular replies. The actual wire is a conclusion. -/
theorem actual_input (jobs : Masks.Jobs) (a : DenseContest.Policy) (base : View)
    (e : Words) (H : Oracle) (eight : base.tops.length = 8) (i : Nat)
    (lt : i < (keys H (generated (jobs 6) (DenseSavedCall.source jobs base H) e H)).length) :
    let v := DenseSavedCall.source jobs base H
    let s := initial v e H
    let p := generated (jobs 6) v e H
    let ds := answers H ((keys H p).take i)
    let w := postedWords p ds
    let xs := wire jobs a base e H
    closed p ds = none ∧ w.length = bound i ∧ w = xs.take (bound i) ∧
      offer (beginDraws w (publicKey s H)) ds = (keys H p)[i]? ∧
      offer (beginDraws xs (publicKey s H)) ds = (keys H p)[i]? := by
  obtain ⟨tail,eq⟩ := through_wire jobs a base e H
  dsimp only
  rw [eq]
  exact at_input (jobs 6) (DenseSavedCall.source jobs base H) e H (lead_size jobs base H eight)
    (first := publicKey (initial (DenseSavedCall.source jobs base H) e H) H) List.length_ofFn tail i lt

/-- At the actual public pause the provider has produced exactly the
words consumed so far by the reader. The mixed command asks for that
occurrence, using neither its answer nor the remaining proof. -/
theorem actual_cut (m : Nat) (jobs : Masks.Jobs) (a : DenseContest.Policy)
    (base : View) (e : Words) (H : Oracle) (eight : base.tops.length = 8) (i : Nat)
    (lt : i < (keys H (generated (jobs 6) (DenseSavedCall.source jobs base H) e H)).length) :
    let v := DenseSavedCall.source jobs base H
    let s := initial v e H
    let p := generated (jobs 6) v e H
    let c := caller m s (jobs 6) v e
    let r := DenseMix.run c (i+6) DenseMix.boot H
    let hs := r.value.history
    let ws := provide (jobs 6) v e hs (bound i)
    r.log = lookupLog s H ++ ledger H ((keys H p).take i) ∧
      (replies hs).length = i ∧ report (jobs 6) v e hs = none ∧
      ws.length = bound i ∧ ws = (wire jobs a base e H).take (bound i) ∧
      ∃ k h, (keys H p)[i]? = some k ∧ c hs = .regular k h := by
  intro v s p c r hs ws
  change i < (keys H p).length at lt
  obtain ⟨log,active,earlier⟩ :=
    pause m s (jobs 6) v e H (lead_size jobs base H eight) i (Nat.le_of_lt lt)
  change trigger (signals hs) = some (publicKey s H) at active
  change replies hs = answers H ((keys H p).take i) at earlier
  have n : (replies hs).length = i := by
    rw [earlier,answers,List.length_map,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]
  let ds := answers H ((keys H p).take i)
  have words : ws = postedWords p ds := by
    simp only [ws,provide,active,earlier,ds,p,generated,s]
  obtain ⟨halt,size,take,off,_⟩ := actual_input jobs a base e H eight i lt
  change closed p ds = none at halt
  have stop : report (jobs 6) v e hs = none := by
    rw [report,active,earlier]
    change (closed p ds).map _ = none
    rw [halt,Option.map_none]
  have len : ws.length = bound i := (congrArg List.length words).trans size
  let k := (keys H p)[i]'lt
  have ix : (keys H p)[i]? = some k := List.getElem?_eq_getElem lt
  have ask : offer (beginDraws ws (publicKey s H)) (replies hs) = some k := by
    rw [words,earlier]
    exact off.trans ix
  have act : ∃ h, c hs = .regular k h := by
    unfold c caller
    rw [stop]
    change ∃ h, DenseDrawPolicy.policy m
      ((provide (jobs 6) v e hs (bound (replies hs).length)).take (bound (replies hs).length))
      (bootCtl s) hs = .regular k h
    apply DenseDrawPolicy.answer m active
    rw [n]
    change offer (beginDraws (ws.take (bound i)) (publicKey s H)) (replies hs) = some k
    rw [List.take_of_length_le len.le,ask]
  obtain ⟨h,cmd⟩ := act
  exact ⟨log,n,stop,len,words.trans take,k,h,ix,cmd⟩

theorem reader_keys (jobs : Masks.Jobs) (a : DenseContest.Policy)
    (base : View) (e : Words) (H : Oracle) (eight : base.tops.length = 8)
    {z : Layer} (ready :
      (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base H) e H).value.status = .ready z) :
    let v := DenseSavedCall.source jobs base H
    let p := generated (jobs 6) v e H
    (keys H p).length = 24 ∧
      DenseDrawBoot.keys (initial v e H) (wire jobs a base e H) H = keys H p := by
  intro v p
  have len := lead_size jobs base H eight
  have n : (keys H p).length = 24 := ready_count _ _ _ _ len ready
  obtain ⟨tail,eq⟩ := through_wire jobs a base e H
  have pre := reader_prefix (jobs 6) v e H len (first := publicKey (initial v e H) H)
    List.length_ofFn tail
  change (DenseDrawBoot.keys (initial v e H) ((result H p).sent ++ tail) H).take
    (keys H p).length = keys H p at pre
  rw [← show wire jobs a base e H = (result H p).sent ++ tail from eq,n] at pre
  have full : (DenseDrawBoot.keys (initial v e H) (wire jobs a base e H) H).length = 24 :=
    DenseDrawTree.fixed_reply H (wire jobs a base e H) (publicKey (initial v e H) H)
      List.length_ofFn
  rw [List.take_of_length_le full.le] at pre
  exact ⟨n,pre⟩

/-- Substitute the actual transmitted tape into the existing row format
only after the chronological keys have been derived. -/
theorem posted_wire (m : Nat) (later : Policy m) (jobs : Masks.Jobs) (a : DenseContest.Policy)
    (base : View) (e : Words) (eight : base.tops.length = 8)
    {z : Layer} (ready : (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base concrete)
      e concrete).value.status = .ready z)
    (js : List DenseWorkers.Job) (tail : List DenseMixTrace.Row) :
    let v := DenseSavedCall.source jobs base concrete
    let s := initial v e concrete
    let xs := wire jobs a base e concrete
    let c := route (caller m s (jobs 6) v e) later
    posted c js (firstWorkerPart s ++ (DenseDrawPosted.regularRows s xs ++ tail)) DenseMix.boot ↔
      js.head?.map DenseDispatch.input = some (DenseLookup.initial s) ∧
      posted c js tail (DenseDrawPosted.handoff s xs concrete) := by
  have eq := (reader_keys jobs a base e concrete eight ready).2
  dsimp only [DenseDrawPosted.regularRows,DenseDrawPosted.handoff]
  rw [eq]
  exact posted_exact m later (jobs 6) (DenseSavedCall.source jobs base concrete) e
    (lead_size jobs base concrete eight) js tail

/-- The routed policy at the old reader boundary uses the full generated
layer. There is no anticipated batch nonce in the job specification. -/
theorem at_handoff (m : Nat) (later : Policy m) (jobs : Masks.Jobs) (a : DenseContest.Policy)
    (base : View) (e : Words) (H : Oracle) (eight : base.tops.length = 8)
    {z : Layer} (ready :
      (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base H) e H).value.status = .ready z) :
    let v := DenseSavedCall.source jobs base H
    let s := initial v e H
    let xs := wire jobs a base e H
    let c := route (caller m s (jobs 6) v e) later
    let f := DenseDrawPosted.handoff s xs H
    f.cursor = ⟨6,1,.idle⟩ ∧ f.live = true ∧
      report (jobs 6) v e f.history = some (DenseLaunch.gkr (jobs 6) v e H).value ∧
      c f.history = .worker (.launch ⟨z.seed,11⟩) := by
  intro v s xs c f
  obtain ⟨_,sig,_,cur,_,live⟩ := DenseDrawPosted.projection s xs H
  have early : (signals f.history).length = 6 := by
    unfold f
    rw [sig]
    rfl
  have eq : DenseDrawBoot.keys s xs H = keys H (generated (jobs 6) v e H) :=
    (reader_keys jobs a base e H eight ready).2
  have sent : report (jobs 6) v e f.history = some (DenseLaunch.gkr (jobs 6) v e H).value := by
    unfold f DenseDrawPosted.handoff
    rw [eq,journal]
    exact (handoff s (jobs 6) v e H).1
  refine ⟨cur,live,sent,?_⟩
  have status : (DenseLaunch.gkr (jobs 6) v e H).value.status = .ready z := ready
  unfold c route
  rw [early,ite_eq_left (Nat.le_refl _),caller,sent]
  change requestBatch m (DenseLaunch.gkr (jobs 6) v e H).value = _
  rw [requestBatch,status]

/-- Issuance supplies readiness. Recover the full pre-batch transmission
from the 30-step public state without an assumption about the proof tape.
This implication does not restrict the domain of the mixed experiment. -/
theorem on_issue (m : Nat) (jobs : Masks.Jobs) (a : DenseContest.Policy)
    (base : View) (e : Words) (H : Oracle) (eight : base.tops.length = 8)
    (top : Masks.TopOK base.tops = true) {pkt : DenseSqueeze.Packet}
    (issued : DenseAnswerCut.issued (DenseIssuedRun.run jobs a base e H).value = some pkt) :
    let v := DenseSavedCall.source jobs base H
    let s := initial v e H
    let p := generated (jobs 6) v e H
    let c := caller m s (jobs 6) v e
    let hs := (DenseMix.run c 30 DenseMix.boot H).value.history
    let xs := wire jobs a base e H
    (keys H p).length = 24 ∧ DenseDrawBoot.keys s xs H = keys H p ∧
      ∃ z : Layer, report (jobs 6) v e hs = some ⟨xs.take 9294,.ready z⟩ ∧
        c hs = .worker (.launch ⟨z.seed,11⟩) ∧
        (DenseLaunch.gkr (jobs 6) v e H).value.status = .ready z ∧
        (xs.take 9294).length = 9294 := by
  obtain ⟨r,_,_,success⟩ := DenseIssuedRun.necessary issued
  have ready := success.ready
  have wide := lead_size jobs base H eight
  have full := DenseLaunch.through (DenseSavedCall.source jobs base H) e jobs H top wide
  rw [DensePassage.Reaches,ready] at full
  obtain ⟨tail,eq⟩ := actual_words jobs a base e H
  have cut : (wire jobs a base e H).take 9294 =
      (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base H) e H).value.sent := by
    rw [eq,List.take_left' full.1]
  obtain ⟨num,same⟩ := reader_keys jobs a base e H eight ready
  have seen := (thirty m (jobs 6) (DenseSavedCall.source jobs base H) e H wide).2.1
  have cmd := (launch m (jobs 6) (DenseSavedCall.source jobs base H) e H wide ready).1
  dsimp only
  refine ⟨num,same,r.l,?_,cmd,ready,?_⟩
  · rw [cut,← ready]
    exact seen
  · rw [cut]
    exact full.1

/-- On concrete execution the generated batch layer agrees with the
actual front reader on the generated wire and any trailing proof. -/
theorem verifier_port (jobs : Masks.Jobs) (a : DenseContest.Policy) (base : View)
    (e tail ref calls reads actions : Words)
    (eight : base.tops.length = 8) (top : Masks.TopOK base.tops = true)
    {z : Layer} (ready : (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base concrete) e
      concrete).value.status = .ready z)
    {g : DenseGkr.State}
    (ok : DenseWhir.front (DenseSavedCall.source jobs base concrete) e ref
      (wire jobs a base e concrete ++ tail) calls reads actions = some g) :
    g.layer = z := by
  let v := DenseSavedCall.source jobs base concrete
  have wide := lead_size jobs base concrete eight
  have through := DenseLaunch.through (DenseSavedCall.source jobs base concrete) e jobs concrete top wide
  rw [DensePassage.Reaches,ready] at through
  obtain ⟨xs,eq⟩ := actual_words jobs a base e concrete
  have cut : (wire jobs a base e concrete ++ tail).take 9294 =
      (DenseLaunch.gkr (jobs 6) v e concrete).value.sent.take 9294 := by
    rw [eq,List.append_assoc,List.take_left' through.1,List.take_of_length_le through.1.le]
  exact (DensePrefixProject.reconstruct ok).symm.trans
    ((DensePrefixProject.local_to_prefix v e cut).trans
      (DenseGenReturn.complete (jobs := jobs) (v := v) top wide ready).2.2)


/-! Eliminate the readiness premise when the front actually consumed
the generated transmission. Unlike a drop equation, the following bounds
also rule out truncation. -/

attribute [local irreducible] DenseWhir.front DenseGkr.runLayer DenseGkr.validRound

theorem round_room {h : Hashes} {ps : List Elem} {s : Seed} {q : Gkr.Request}
    {c : DenseGkr.Cursor} {u : DenseGkr.End}
    (ok : DenseGkr.consume h ps s q c = some u) : 24 * ps.length ≤ c.tape.length := by
  induction ps generalizing c s q u with
  | nil => simp
  | cons p ps ih =>
    rw [DenseGkr.consume] at ok
    split at ok
    · rename_i good
      have size := (DenseGkr.checked_round good).2.2.1
      rw [List.length_take] at size
      obtain ⟨z,walk,_⟩ := Option.map_eq_some_iff.mp ok
      have more := ih walk
      rw [show c.next.tape = c.tape.drop 24 by rfl,List.length_drop] at more
      rw [List.length_cons]
      omega
    · contradiction

theorem layer_room {h : Hashes} {a b : DenseGkr.State} {k : DenseGkr.Kind}
    (ok : DenseGkr.runLayer h a k = some b) :
    DensePrefixOnly.width k ≤ a.rest.tape.length := by
  unfold DenseGkr.runLayer at ok
  simp only [Bind.bind,Option.bind_eq_some_iff,guard,pure] at ok
  obtain ⟨_,shape,u,walk,_,fields,_⟩ := ok
  split at shape
  · rename_i dim
    simp only [Bool.and_eq_true,beq_iff_eq] at dim
    have used := round_room walk
    have tail := (DenseGkr.consume_width walk).2.2.1
    rw [dim.1] at used tail
    split at fields
    · rename_i good
      simp only [DenseGkr.fields,Bool.and_eq_true,beq_iff_eq,tail,
        List.length_take,List.length_drop] at good
      unfold DensePrefixOnly.width
      omega
    · contradiction
  · contradiction

theorem plan_room {h : Hashes} {ks : List DenseGkr.Kind} {a b : DenseGkr.State}
    (ok : ks.foldlM (DenseGkr.runLayer h) a = some b) :
    DensePrefixProject.size ks ≤ a.rest.tape.length := by
  induction ks generalizing a with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    simp only [List.foldlM_cons,Bind.bind,Option.bind_eq_some_iff] at ok
    obtain ⟨u,left,right⟩ := ok
    have room := layer_room left
    have tail : u.rest.tape = a.rest.tape.drop (DensePrefixOnly.width k) :=
      (DenseGkr.layer_width left).2.1
    have more := ih right
    rw [tail,List.length_drop] at more
    rw [DensePrefixProject.size]
    omega

theorem front_room {v : View} {e ref tape calls reads actions : Words}
    {g : DenseGkr.State} (ok : DenseWhir.front v e ref tape calls reads actions = some g) :
    v.tops.length = 8 ∧ e.length = 42 ∧ 9294 ≤ tape.length := by
  have path := DenseWhir.from_prefix ok
  simp only [DenseGkr.replay,Bind.bind,Option.bind_eq_some_iff] at path
  obtain ⟨u,init,walk⟩ := path
  have room := plan_room walk
  obtain ⟨_,_,_,_,_,_,_,_,_,tail,_⟩ := DenseGkr.checked_front init
  rw [DensePrefixProject.total,tail,List.length_drop] at room
  simp only [DenseGkr.begin?,Bind.bind,guard,pure,Option.bind_eq_some_iff] at init
  obtain ⟨_,test,_⟩ := init
  split at test
  · rename_i good
    simp only [Bool.and_eq_true,beq_iff_eq] at good
    exact ⟨good.1.1.2,good.1.1.1,by omega⟩
  · contradiction

theorem stopped_wire (jobs : Masks.Jobs) (a : DenseContest.Policy)
    (base : View) (e : Words) (H : Oracle) {n : Nat} {why : DenseCubic.Halt}
    (halt : (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base H) e H).value.status = .stopped n why) :
    wire jobs a base e H = (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base H) e H).value.sent := by
  let v := DenseSavedCall.source jobs base H
  let p := (DenseProposal.produce (jobs 6) v e H).value
  have miss : p.fold.bind answer = none := by
    unfold p v
    rw [DenseProposal.stopped n why halt,Option.bind_none]
  have outside : DenseOutside.run (jobs 6) v e H =
      ⟨⟨p.words,p,none⟩,(DenseProposal.produce (jobs 6) v e H).log⟩ := by
    have eq := DenseOutside.retained (p := p) (jobs 6) H miss
    unfold p at eq
    simp only [DenseOutside.run,nextCall,eq,List.append_nil,p]
  have off : DenseQueryCall.launch (jobs 6) (DenseOutside.run (jobs 6) v e H).value = none := by
    rw [outside]
    unfold p v
    simp only [DenseProposal.stopped n why halt,DenseQueryCall.launch,Bind.bind,Option.bind_none]
  have noPayload : (DenseQueryCall.run a (jobs 6) v e H).value.response.bind
      DenseSqueeze.Response.output = none := by
    rw [DenseQueryCall.halted a off,Option.bind_none]
  unfold wire DenseIssuedRun.run DenseBaseCall.run
  change DenseBaseCall.transmitted (DenseBaseCall.append (leaves jobs)
    (DenseDepot.build (leaves jobs) H).value
    (DenseQueryCall.run a (jobs 6) v e H).value) = _
  rw [DenseBaseCall.missing _ _ _ noPayload,DenseQueryCall.halted a off,outside]
  change p.words = _
  unfold p v
  rw [DenseProposal.stopped n why halt]

/-- For the actual wire there is no separate success premise for the
sender, no supplied prefix equality, and no prescribed verifier layer. -/
theorem consumed (m : Nat) (later : Policy m) (jobs : Masks.Jobs) (a : DenseContest.Policy)
    (base : View) (e ref calls reads actions : Words)
    (top : Masks.TopOK base.tops = true) {g : DenseGkr.State}
    (ok : DenseWhir.front (DenseSavedCall.source jobs base concrete) e ref
      (wire jobs a base e concrete) calls reads actions = some g) :
    let v := DenseSavedCall.source jobs base concrete
    let s := initial v e concrete
    let xs := wire jobs a base e concrete
    let f := DenseDrawPosted.handoff s xs concrete
    let c := route (caller m s (jobs 6) v e) later
    base.tops.length = 8 ∧ e.length = 42 ∧ 9294 ≤ xs.length ∧
      (DenseLaunch.gkr (jobs 6) v e concrete).value.status = .ready g.layer ∧
      (keys concrete (generated (jobs 6) v e concrete)).length = 24 ∧
      DensePassage.Physical ⟨jobs,base.tops,e⟩ g.layer ∧
      report (jobs 6) v e f.history = some ⟨xs.take 9294,.ready g.layer⟩ ∧
      c f.history = .worker (.launch ⟨g.layer.seed,11⟩) := by
  obtain ⟨eight,extLen,room⟩ := front_room ok
  change base.tops.length = 8 at eight
  have wide := lead_size jobs base concrete eight
  have full := DenseLaunch.through (DenseSavedCall.source jobs base concrete) e jobs concrete top wide
  unfold DensePassage.Reaches at full
  have hit : ∃ z, (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base concrete) e
      concrete).value.status = .ready z := by
    cases state : (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base concrete) e concrete).value.status with
    | ready z => exact ⟨z,rfl⟩
    | stopped n why =>
      rw [state] at full
      rw [stopped_wire jobs a base e concrete state] at room
      exact (Nat.not_lt_of_le room full).elim
  obtain ⟨z,state⟩ := hit
  have port := verifier_port jobs a base e [] ref calls reads actions eight top state
    (g := g) (by rw [List.append_nil]; exact ok)
  subst z
  rw [state] at full
  have n := (reader_keys jobs a base e concrete eight state).1
  obtain ⟨_,_,seen,cmd⟩ := at_handoff m later jobs a base e concrete eight state
  obtain ⟨tail,eq⟩ := actual_words jobs a base e concrete
  have cut : (wire jobs a base e concrete).take 9294 =
      (DenseLaunch.gkr (jobs 6) (DenseSavedCall.source jobs base concrete) e concrete).value.sent := by
    rw [eq,List.take_left' full.1]
  dsimp only
  refine ⟨eight,extLen,room,state,n,full.2.2,?_,cmd⟩
  rw [cut,← state]
  exact seen

theorem initial_eq (v : View) (e : Words) :
    initial v e concrete = DenseGkr.incoming v e := by
  change (DenseCascade.hashes concrete).hash (DenseLookup.header v e) = _
  rw [DenseCascade.honest,DenseGkr.incoming,DenseLookup.header]

/-- Entry point for the concrete reader. Both the oracle calls and the
tape comparison use its own zero-nonce stage. Only the earlier calls are
in the journal at this cut. Each occurrence keeps its original position. -/
theorem consumed_cut (m : Nat) (jobs : Masks.Jobs) (a : DenseContest.Policy)
    (base : View) (e ref calls reads actions : Words)
    (top : Masks.TopOK base.tops = true) {g : DenseGkr.State}
    (ok : DenseWhir.front (DenseSavedCall.source jobs base concrete) e ref
      (wire jobs a base e concrete) calls reads actions = some g)
    (i : Nat) (hi : i < 24) :
    let v := DenseSavedCall.source jobs base concrete
    let s := DenseGkr.incoming v e
    let xs := wire jobs a base e concrete
    let ks := DenseDrawPlan.stage (DenseGates.header v e 0 0) xs concrete
    let c := caller m s (jobs 6) v e
    let r := DenseMix.run c (i+6) DenseMix.boot concrete
    let hs := r.value.history
    let ws := provide (jobs 6) v e hs (bound i)
    r.log = lookupLog s concrete ++ ledger concrete (ks.take i) ∧
      (replies hs).length = i ∧ report (jobs 6) v e hs = none ∧
      ws.length = bound i ∧ ws = xs.take (bound i) ∧
      ∃ k h, ks[i]? = some k ∧ c hs = .regular k h := by
  obtain ⟨eight,_,_,ready,num,_⟩ :=
    consumed m (fun _ => .stop) jobs a base e ref calls reads actions top ok
  let v := DenseSavedCall.source jobs base concrete
  let xs := wire jobs a base e concrete
  let p := generated (jobs 6) v e concrete
  have pos : i < (keys concrete p).length := by
    change (keys concrete p).length = 24 at num
    rw [num]
    exact hi
  have eq : DenseDrawBoot.keys (initial v e concrete) xs concrete = keys concrete p :=
    (reader_keys jobs a base e concrete eight ready).2
  rw [initial_eq] at eq
  have stageEq : DenseDrawBoot.keys (DenseGkr.incoming v e) xs concrete =
      DenseDrawPlan.stage (DenseGates.header v e 0 0) xs concrete :=
    DenseDrawTree.stage xs (DenseGates.header v e 0 0) concrete
  have step := actual_cut m jobs a base e concrete eight i pos
  dsimp only at step
  dsimp only [p,v,xs] at eq stageEq
  rw [← eq,stageEq,initial_eq] at step
  exact step

end

#print axioms finish
#print axioms pending
#print axioms two
#print axioms four
#print axioms stages
#print axioms lookup_key
#print axioms sender
#print axioms journal
#print axioms chain_append
#print axioms extends_result
#print axioms sync_end
#print axioms sync_ask
#print axioms sync_take
#print axioms ops_cons
#print axioms packet_cost
#print axioms ops_cost
#print axioms coefficients
#print axioms product_reader
#print axioms lifted_eq
#print axioms layer_sync
#print axioms plan
#print axioms cuts_eq
#print axioms front_reader
#print axioms start_sync
#print axioms layer_count
#print axioms count
#print axioms at_input
#print axioms reader_prefix
#print axioms choice
#print axioms run_draws
#print axioms boot
#print axioms handoff
#print axioms execute
#print axioms pause
#print axioms short
#print axioms ready_count
#print axioms stopped_rest
#print axioms thirty
#print axioms launch
#print axioms route_later
#print axioms posted_boot
#print axioms posted_draws
#print axioms posted_exact
#print axioms checked
#print axioms all_tables
#print axioms lead_size
#print axioms public_run
#print axioms sent_append
#print axioms proposal_append
#print axioms outside_append
#print axioms query_append
#print axioms actual_words
#print axioms through_wire
#print axioms actual_input
#print axioms actual_cut
#print axioms reader_keys
#print axioms posted_wire
#print axioms at_handoff
#print axioms on_issue
#print axioms verifier_port
#print axioms round_room
#print axioms layer_room
#print axioms plan_room
#print axioms front_room
#print axioms stopped_wire
#print axioms consumed
#print axioms initial_eq
#print axioms consumed_cut

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseGkrPosted
