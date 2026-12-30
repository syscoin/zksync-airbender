import NativeWorkAppDenseNextCommit
import NativeWorkAppDenseFifthDelivery

/-!
The thirty-one keys immediately after the fifth report are exactly the
draw, including the winning block. The final answer is the fresh seed.
Read both from the same physical frame before issuing the next launch.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
noncomputable section
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSixthBinding

open RetainedEpilogue RetainedEpilogue.Unified
open NC4.Sidecar (Word Words)
open Blocks.Concrete CPU.Bridge.Sequence
open Observed (Observation Op)
open DenseDispatch (Oracle concrete input)
open DenseMix (Notice Frame)
open DenseWorkers (Job)
open DenseReceived (Session Verified)
open DenseLinks (links path)
open DenseDrawPolicy (push)
open DenseFifthDelivery (latest baseView)
open DenseKeptWire (wire)
open DenseNextCommit (mask visible)
attribute [local irreducible] Blake.hashes Statement.hash Statement.workSeed Gkr.draw
attribute [local irreducible] DenseMix.run DenseFifthDelivery.run DenseWhir.replay
attribute [local irreducible] DenseDispatch.concrete DenseIssuedRun.run DenseNextCommit.run
attribute [local irreducible] DenseMixing.mix DenseSqueeze.packet DenseWhir.ordered
attribute [local irreducible] DenseWorkers.inputs DenseSerialFFT.columns

def keys : Nat → List Notice → Option (List Words)
  | 0, _ => some []
  | n+1, .regular k _ :: hs => (keys n hs).map (· ++ [k])
  | _, _ => none

theorem pushed (H : Oracle) (f : Frame) (ks : List Words) :
    keys ks.length (ks.foldl (push H) f).history = some ks := by
  induction ks using List.reverseRecOn with
  | nil => rfl
  | append_singleton ks k ih =>
    rw [List.length_append,List.length_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change keys (ks.length+1)
      (.regular k (DenseJournal.read k H).value :: (ks.foldl (push H) f).history) = _
    rw [keys,ih,Option.map_some]

theorem draw (d : Seed) (n : Nat) :
    ((List.range n).map fun i => List.ofFn (Statement.advance d i).get).flatten =
      (Gkr.draw Blake.hashes d n).1 := by
  induction n generalizing d with
  | zero => rw [Gkr.draw]; rfl
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.flatten_cons,Gkr.draw]
    simp only [Function.comp_def,Statement.advance]
    rw [ih]
    split
    · subst n
      rw [Gkr.draw]
    · rfl

theorem flat (s : Seed) (lo hi : Word) (n : Nat) :
    (links concrete (DenseLinks.rootInput s lo hi) n).flatten =
      (Gkr.draw Blake.hashes (Statement.workSeed s lo hi) n).1 := by
  rw [← draw,links]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  change List.ofFn (DenseLinks.block concrete (DenseLinks.rootInput s lo hi) i) = _
  rw [DenseLinks.physical]

variable {m bound : Nat} {r : DenseParallelFifth.Route m} {xs : List DenseMixTrace.Row}
variable {js : List Job} {j : Job} {os : List Observation} {ops : List Op}
variable {st ev : List NC4.Sparse.Byte} {u : DenseWhir.Fold} {s : Session} {v : View}
variable {e ref tape calls reads actions : Words}
variable {jobs : Masks.Jobs} {pol : DenseContest.Policy} {pkt : DenseSqueeze.Packet}

def history (r : DenseParallelFifth.Route m) (bound : Nat) :=
  (DenseFifthDelivery.run r.policy bound 31 concrete).value.history

theorem read_keys (d : DenseFifthDelivery.Delivery r xs js j ops bound os) :
    (keys 31 (history r bound)).map List.flatten =
      some (links concrete (DenseFifthDelivery.root (DenseControl.report j)) 31).flatten := by
  have readout (k : Words) (f : Frame) :
      keys 31 ((links concrete k 31).foldl (push concrete) f).history =
        some (links concrete k 31) := by
    have result := pushed concrete f (links concrete k 31)
    rw [(DenseLinks.widths concrete k 31).1] at result
    exact result
  unfold history
  rw [d.execute]
  dsimp only [DenseFifthDelivery.out]
  rw [readout,Option.map_some]

theorem collected (d : DenseFifthDelivery.Delivery r xs js j ops bound os)
    (h : Verified v e ref tape calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) :
    (keys 31 (history r bound)).map List.flatten = some s.opening.raw ∧
    latest (history r bound) = List.ofFn s.opening.y.seed.get := by
  refine ⟨?_,(DenseFifthDelivery.occurrences d h plan).2.2⟩
  have eq : DenseFifthDelivery.root (DenseControl.report j) =
      DenseFramePath.request v e tape := (DenseWorkerOffer.lookup h plan d.cut.front).2
  have val := congrArg Prod.fst (DenseFramePath.full h)
  dsimp only at val
  rw [read_keys d,eq,DenseFramePath.request,flat,val]

theorem normalized (H : Oracle) (n : Nat) (d : Seed) :
    let a := (DenseSqueeze.packet H n d).fresh
    (⟨(List.ofFn a.get).toArray⟩ : Seed) = a := by
  dsimp only
  rw [List.toArray_ofFn,DenseSqueeze.packet]
  dsimp only
  rw [DenseCascade.lanes]
  rfl

/-- The sender can retain these earlier public outputs. The new draw and
the seed must come from the frame. Nothing here reads a future nonce. -/
structure Earlier where
  job : Masks.Job
  prev : Option DenseStages.Output
  batch : DenseNextCommit.Notices
  fold : DenseNextCommit.Notices
  outside : DenseNextCommit.Notices
  words : Words
  payload : Option Words

def earlier (job : Masks.Job) (prev : Option DenseStages.Output)
    (ret : DenseBaseCall.Output) : Earlier :=
  let o := ret.prior.prior
  ⟨job,prev,mask o.prior.batch,mask o.prior.fold,mask o.outside,o.words,ret.payload⟩

def generate (a : Earlier) (hs : List Notice) : Option Words := do
  let raw ← (keys 31 hs).map List.flatten
  let q : DenseSqueeze.Packet := ⟨0,raw,⟨#[]⟩,⟨(latest hs).toArray⟩⟩
  (visible a.job a.prev a.batch a.fold a.outside a.words (some q) a.payload).map
    DenseNextCommit.Message.coeffs

theorem packet_fields (job : Masks.Job) (prev : Option DenseStages.Output)
    (batch fold outside : DenseNextCommit.Notices) (xs : Words)
    (q : DenseSqueeze.Packet) (payload : Option Words) :
    visible job prev batch fold outside xs (some ⟨0,q.raw,⟨#[]⟩,q.fresh⟩) payload =
      visible job prev batch fold outside xs (some q) payload := by
  rfl

theorem generate_eq (job : Masks.Job) (prev : Option DenseStages.Output)
    (ret : DenseBaseCall.Output) (hs : List Notice)
    (ok : DenseAnswerCut.issued ret = some pkt)
    (raw : (keys 31 hs).map List.flatten = some pkt.raw)
    (fresh : (⟨(latest hs).toArray⟩ : Seed) = pkt.fresh) :
    generate (earlier job prev ret) hs =
      (DenseNextCommit.send job prev ret).map DenseNextCommit.Message.coeffs := by
  rw [DenseNextCommit.public_only,ok]
  simp only [generate,earlier,raw,fresh,packet_fields,Bind.bind,Option.bind_some]

def retained (m : Nat) (jobs : Masks.Jobs) (pol : DenseContest.Policy) (v : View) (e : Words) :=
  earlier (jobs 6) (DenseGkrPosted.publicRun m jobs v e concrete).value
    (DenseIssuedRun.run jobs pol v e concrete).value

theorem computed (d : DenseFifthDelivery.Delivery r xs js j ops bound os)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some pkt)
    (ys : Words)
    (h : Verified (baseView jobs v) e ref (wire jobs pol v e ++ ys) calls reads actions u s)
    (plan : DenseWorkers.inputs u.s st ev = some js) :
    generate (retained m jobs pol v e) (history r bound) =
      (DenseNextCommit.run m jobs pol v e concrete).value.map DenseNextCommit.Message.coeffs := by
  obtain ⟨blocks,last⟩ := collected d h plan
  obtain ⟨_,_,raw,_,_,fresh,_⟩ := DenseFifthDelivery.readback top eight ok ys h
  rw [raw] at blocks
  rw [fresh] at last
  have seed : (⟨(latest (history r bound)).toArray⟩ : Seed) = pkt.fresh := by
    rw [last]
    obtain ⟨_,w,dig,_,_,eq,_⟩ := DenseNextCommit.delivery top eight ok
    rw [eq]
    exact normalized concrete w dig
  unfold retained
  rw [generate_eq _ _ _ _ ok blocks seed]
  rw [DenseNextCommit.run]
  rfl

/-- The same prefix both generates the message and launches the physical job.
Replay is only used to identify the launch with this reader's sixth slot. -/
theorem sixth (d : DenseFifthDelivery.Delivery r xs js j ops bound os)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    (ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some pkt) :
    let make := generate (retained m jobs pol v e)
    let y := DenseFifthDelivery.run r.policy bound 31 concrete
    let z := DenseFifthDelivery.toSix r.policy bound make concrete
    ∃ msg, (DenseNextCommit.run m jobs pol v e concrete).value = some msg ∧
      msg.work = ⟨Blake.hashes.chain pkt.fresh msg.coeffs,19⟩ ∧
      msg.current.entries.length = 329 ∧ msg.coeffs.length = 18 ∧
      ∀ ref rest calls reads actions u,
        let tape := wire jobs pol v e ++ (msg.coeffs ++ rest)
        DenseWhir.replay (baseView jobs v) e ref tape calls reads actions = some u →
        ∀ st ev : List NC4.Sparse.Byte, DenseWorkers.inputs u.s st ev = some js →
        make y.value.history = some msg.coeffs ∧
        ∃ job s g b bs, ∃ dig : Seed, js[5]? = some job ∧ job.seed.get = msg.work.seed.get ∧
          job.key.bits = 19 ∧ job.digest = List.ofFn dig ∧ some (DenseWinners.winner job) ∈ job.passing ∧
          Verified (baseView jobs v) e ref tape calls reads actions u s ∧
          DenseNextCommit.Observed s u g b bs msg.coeffs dig ∧
          s.post.s.c.calls.take 14 = msg.call ∧ s.post.s.c.actions.take 29 = msg.action ∧
          DenseFifthDelivery.sixth m make y.value.history = .worker (.launch (input job)) ∧
          z = ⟨DenseFifthDelivery.launched y.value (DenseFifthDelivery.clock xs ops+2) (input job),
            y.log⟩ ∧ ∃ suffix, os = z.value.records ++ suffix := by
  intro make y z
  obtain ⟨msg,ran,key,dim,len,next⟩ := DenseNextCommit.continuation m top eight ok
  refine ⟨msg,ran,key,dim,len,?_⟩
  intro ref rest calls reads actions u tape replay st ev plan
  obtain ⟨s,g,b,bs,dig,h,obs,tapeEq,_,callEq,actionEq,_,_,_,_,_,slot⟩ :=
    next ref rest calls reads actions u replay
  have words : make y.value.history = some msg.coeffs := by
    have eq := computed d top eight ok (msg.coeffs ++ rest) h plan
    rw [ran,Option.map_some] at eq
    exact eq
  have sent : make y.value.history = some (s.post.s.c.tape.take 18) := by
    rw [tapeEq,List.take_left' len]
    exact words
  obtain ⟨job,pos,_,launch,logged,records⟩ :=
    DenseFifthDelivery.launch_six d h plan make sent
  obtain ⟨job',pos',seed,bits,digest,win⟩ := slot st ev js plan
  have eq := Option.some.inj (pos'.symm.trans pos)
  subst job'
  exact ⟨words,job,s,g,b,bs,dig,pos,seed,bits,digest,win,h,obs,callEq,actionEq,
    launch,logged,records⟩

theorem fresh_path (a : Seed) (lo hi : Word) (n : Nat) :
    path concrete (DenseLinks.rootInput a lo hi) (n+2) =
      List.ofFn (Blake.hashes.hash (List.ofFn
        (Gkr.draw Blake.hashes (Statement.workSeed a lo hi) (n+1)).2.get)).get := by
  rw [DenseFramePath.last]
  change List.ofFn (concrete (List.ofFn (DenseLinks.block concrete
    (DenseLinks.rootInput a lo hi) n))) = _
  rw [DenseLinks.physical,DenseDispatch.concrete]

/-- On a completed base call it suffices to align the single submitted
work key. This direction needs no later replay, job plan or suffix. -/
theorem before_reader (d : DenseFifthDelivery.Delivery r xs js j ops bound os)
    {res : DenseSignal.Result} {w : Nat} {dig : Seed}
    (won : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete res w dig)
    (same : DenseFifthDelivery.root (DenseControl.report j) =
      DenseDispatch.key (DenseSavedCall.spec jobs res) w) :
    generate (retained m jobs pol v e) (history r bound) =
      (DenseNextCommit.run m jobs pol v e concrete).value.map DenseNextCommit.Message.coeffs := by
  let q := DenseSqueeze.packet concrete w dig
  have ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value = some q :=
    DenseIssuedRun.iff_issued.mpr ⟨res,w,dig,won,rfl⟩
  let a := (DenseSavedCall.spec jobs res).seed
  let lo := DenseDispatch.low w
  let hi := DenseDispatch.high w
  have seed : dig = Statement.workSeed a lo hi :=
    (DenseContest.actual (show (DenseSavedCall.spec jobs res).bits ≤ 32 by
      change 21 ≤ 32; decide) won.query).1
  change DenseFifthDelivery.root (DenseControl.report j) = DenseLinks.rootInput a lo hi at same
  have raw : (keys 31 (history r bound)).map List.flatten = some q.raw := by
    rw [read_keys d,same,flat,← seed]
    unfold q
    rw [DenseSqueeze.packet,DenseCascade.honest]
  have last : latest (history r bound) = List.ofFn q.fresh.get := by
    unfold history
    rw [d.request,same,fresh_path a lo hi 30,← seed]
    unfold q
    rw [DenseSqueeze.packet,DenseCascade.honest]
  have fresh : (⟨(latest (history r bound)).toArray⟩ : Seed) = q.fresh := by
    rw [last]
    exact normalized concrete w dig
  unfold retained
  rw [generate_eq _ _ _ _ ok raw fresh,DenseNextCommit.run]
  rfl

theorem precommit (d : DenseFifthDelivery.Delivery r xs js j ops bound os)
    (top : Masks.TopOK v.tops = true) (eight : v.tops.length = 8)
    {res : DenseSignal.Result} {w : Nat} {dig : Seed}
    (won : DenseSavedCall.Success jobs pol (DenseSavedCall.source jobs v concrete)
      e concrete res w dig)
    (same : DenseFifthDelivery.root (DenseControl.report j) =
      DenseDispatch.key (DenseSavedCall.spec jobs res) w) :
    ∃ msg, (DenseNextCommit.run m jobs pol v e concrete).value = some msg ∧
      generate (retained m jobs pol v e) (history r bound) = some msg.coeffs ∧
      msg.work = ⟨Blake.hashes.chain (DenseSqueeze.packet concrete w dig).fresh msg.coeffs,19⟩ ∧
      msg.current.entries.length = 329 ∧ msg.coeffs.length = 18 := by
  have ok : DenseAnswerCut.issued (DenseIssuedRun.run jobs pol v e concrete).value =
      some (DenseSqueeze.packet concrete w dig) :=
    DenseIssuedRun.iff_issued.mpr ⟨res,w,dig,won,rfl⟩
  obtain ⟨msg,ran,key,dim,len,_⟩ := DenseNextCommit.continuation m top eight ok
  refine ⟨msg,ran,?_,key,dim,len⟩
  rw [before_reader d won same,ran,Option.map_some]

#print axioms pushed
#print axioms draw
#print axioms flat
#print axioms read_keys
#print axioms collected
#print axioms normalized
#print axioms packet_fields
#print axioms generate_eq
#print axioms computed
#print axioms sixth
#print axioms fresh_path
#print axioms before_reader
#print axioms precommit

end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseSixthBinding
end
