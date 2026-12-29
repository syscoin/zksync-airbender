import NativeWorkRecordedChecks
import NativeWorkReaderReplay
import NativeBlakeGkr

/-!
Terminal lookup evidence at fce21ff8720c27003990e8683059b0e7b0cbcb52.
Uses the additional RepeatReads and ReaderReplay interfaces. The two
launches are local projections. Neither projection is a global schedule.
The historical program differs from the registered release. The six
worker files per lookup and the reader export are public test inputs.

After compiling this module, the following read-only invocation checks the
two sets of worker files, the indicated archive slices and the whole stream.

#eval Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReaderChecks.replayFiles
  "/path/to/erc20_320.le32" "/path/to/round5/records" "/path/to/round6/reader.bin"

The kernel checks the two embedded windows and both registered callers.
The full 17,676-byte comparison and the 576 canonical delegation words are
executable checks on supplied files, with implications proved below. The
intervening work seeds and independent draw starts have no origin proof here.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 32768
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReaderChecks
open NativeChain WorkStops.CPU WorkView Bridge.Worker
open Bridge.Worker.RecordedRun
open RetainedEpilogue.Unified (Statement.digest)
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf wordsOf)
open HashRead (Block)
open ProbePacket (Launch Packet)
open FinalizeRead (Sample)
open VerifierReads (Entry)
open scoped Classical
/-- Archive words [186146,186532). The three 128-word caps and two nonce
limbs are contiguous. The header is shared with the R5 Unified instance. -/
def sectionWords : Words := [
    1685196633,4237421993,170107632,1105352290,3713406441,4092464373,2987882660,2042452461,
    3126167481,4171889596,4079133692,2479182344,295287448,1392161974,2359359177,3462668269,
    1335578790,2856490733,189490813,1670391571,2049455046,2855570656,4287711642,2720971518,
    1434183904,3974493709,3033393578,3970044958,1168895060,408126414,452695399,2504766781,
    1958782527,2430507098,1519935735,2426571299,1357933823,2773045891,1138766576,3958596052,
    1425169695,1807293225,3622282592,3778415056,2228080211,3462587247,954855697,1252050643,
    2630569522,4277495592,2629794804,3801027442,2090907878,1667368547,755426027,3207284140,
    3825906313,3467635504,449434194,2799850147,2572444442,2811904652,490338975,3915157508,
    4175898994,1842950666,1444809647,1531554848,3515303310,2501269825,655577726,2551224825,
    3539453645,2464176815,2463715927,2705640275,907799780,3087213905,2169524618,519505382,
    3496971378,3106058286,2413790068,2774042913,634025347,2728882702,3391270137,831325415,
    1939363584,3051640910,2589987154,1300639268,1008058819,1194405114,4054696635,4136886378,
    531749949,3528657637,368238619,1943427940,3390647866,3647193687,2073137701,2567656401,
    2461184177,1364007837,676340210,783590251,4211377871,1146279777,2542886556,1557493995,
    1463945977,3124274517,2397528756,2626360199,2939019768,3269387586,2970502586,3394851961,
    2067540160,1867943930,4092635372,3558082457,1861204619,2630620860,861459251,4281904060,
    2865859756,4083229807,2886137995,3585929308,4284592349,2004165066,4080757047,1649033324,
    90319958,1781459531,2921475247,4130967284,3096000409,3161465788,103441483,1994606733,
    2679066826,1869938173,3666232015,1368290258,213081588,2967400069,3812509689,2639843195,
    1651900410,595868542,2837833436,1180618818,3520818967,2262316782,3397904530,1975458682,
    3848637028,11782873,2246274886,1997519737,3459171108,4200251384,2557933659,681493668,
    450084354,1720358255,3810002313,196167135,4000725849,3553419576,2391524092,1496922102,
    3916714773,2001888200,1030358890,1975154440,835029659,3775157121,4188177217,1242832467,
    3939474955,2443256259,2022721427,3090923050,1846917932,1478035711,2709738469,3828073238,
    556550703,1627691950,2549515377,1210475999,1738968902,4261390730,1662814594,3019613308,
    3093217802,153567312,3856036949,3908950284,503736788,3661060741,2794980089,835968504,
    758131853,2040817137,3627160809,550126861,2981121913,1747752403,1617330366,613125132,
    2274230983,4127561989,2698583381,3771154379,3785796067,822668233,1999748298,10897779,
    3470875471,2987942583,2502129427,2629055385,2519738111,2828640068,3059128339,531131267,
    2878847654,2962681303,3897921952,533638972,4012451252,3139360787,1959275952,614704444,
    562459149,2816845656,159018099,1640333023,3494230504,154579085,826261632,3056339842,
    4143132954,3821630612,4216751120,958299008,3967708494,2173680433,2210725633,708448966,
    2538265321,1299634601,3507299868,47342306,3450781759,1785396732,1128076370,3407069190,
    1277743159,2706334235,1075114327,2006751579,1110395624,3943917859,1802184803,2693224532,
    4231859881,1574923578,4266997265,1814263435,1475030690,4030095658,3284189945,4119416990,
    3772623792,3597427478,1774544206,732503150,4096112525,3991264442,3002935519,1763483279,
    2183750501,1664458978,1413686877,1168048298,1022882250,3203649433,2309507655,1817081080,
    3418555394,1032746418,4101459559,671395241,98287474,3069389214,2971632026,3248792390,
    3929455697,1875923119,97809297,974294546,212884563,2063838744,1636804999,907640661,
    1714139152,1384043186,1018680261,4162135366,2093468251,1423382805,982264000,3475621317,
    1112141421,1366486699,330365799,57822165,3853164709,572123048,1348004684,4099894806,
    1571920722,999779704,981998905,1222765838,2643938995,2959685485,2714358313,2962572310,
    343637895,4271680502,2188921097,3952291313,3543276469,543612815,1229777890,3331847393,
    1692030440,1003621848,617376388,3283577022,3492066382,1953420608,1113764556,2049465070,
    3367966380,2529654739,1775523921,991228258,3511402992,4288443403,3180222062,1433137292,
    4030851888,38969670,3019845112,2168158287,3499496828,3258577841,1879451181,1790311602,
    1792973069,2574070698,588306062,2539418427,2998498688,471186524,1880970425,1128908253,
    3454176896,833604128,2430949030,2117774088,323323839,2287536694,722116004,217668497,
    0,0]

def initial : RetainedEpilogue.Unified.Initial :=
  ⟨[],sectionWords.take 128,(sectionWords.drop 128).take 128,(sectionWords.drop 256).take 128⟩
def src : HashRead.Source := .lookup .blake2_with_extended_control initial RecordedChecks.header
def nonce := sectionWords.drop 384
def seed : Block := ![133657121,3476106188,2628808686,3830323911,698503956,1429218590,1324945272,2641529084]
def output : Block := ![382661363,359883470,779102628,4281266752,1799910185,3593984607,3256765839,3892992878]
def last : Block := ![795990420,1592250488,1200344974,2048516500,3546000780,3749029505,11773248,1259778630]
def padded : Words := [
    382661363,359883470,779102628,4281266752,1799910185,3593984607,3256765839,3892992878,
    795990420,1592250488,1200344974,2048516500,3546000780,3749029505,11773248,1259778630]
def reduced : Words := [
    359883470,779102628,254734910,1799910185,1580718686,1243499918,1879726957,795990420,
    1592250488,1200344974,35250579,1532734859]

/-- The independently captured verifier windows, including the tags and
block numbers. Each window ends before the next independent draw. -/
def primaryWindow : Words := [
    0,3502485410,81082572,1948388479,3845454698,2771595157,3285111399,3068949458,
    4087870611,15,0,5,23029400,3709854764,3879350916,3752656002,
    2537564665,3051602193,1234908059,1807267863,1,0,2,23029400,
    3709854764,3879350916,3752656002,2537564665,3051602193,1234908059,1807267863,1,
    1,2,2957984245,2952633603,2107608425,3223044113,1975090560,101932529,
    3844588171,3898141706]
def secondaryWindow : Words := [
    0,133657121,3476106188,2628808686,3830323911,698503956,1429218590,1324945272,
    2641529084,0,0,3,382661363,359883470,779102628,4281266752,
    1799910185,3593984607,3256765839,3892992878,1,0,2,382661363,
    359883470,779102628,4281266752,1799910185,3593984607,3256765839,3892992878,1,
    1,2,795990420,1592250488,1200344974,2048516500,3546000780,3749029505,
    11773248,1259778630]

def launch : Launch := ⟨src,seed,3,1⟩
def packet : Packet := ⟨0,0,0,382661363,true⟩
def packetBytes := ProbePacket.wire [packet]
def row : FinalizeRead.Row := ⟨seed,0,0,3,output⟩
def pool : Pool := ⟨fun i => (seed i).toFin,1,false,fun _ => 0⟩
def cfg := pool.search (.lookup .blake2_with_extended_control) 0
def inputs : List RecordedRun.Input :=
  [.issue 0 0 382661363,.quiet 0 (.complete 1 382661363 true)]
def sched := scheduler inputs
def observed : List Events.Event := [.start,.issue 0 0,.complete 1 382661363 true,
  .verify 0,.digest 382661363,.full 0]

theorem accepted :
    accepts cfg launch [1] [packet] packetBytes inputs 0 = true := by decide +kernel

attribute [local irreducible] RetainedEpilogue.Unified.Blake.hashes
  RetainedEpilogue.Unified.Statement.hash NativeMemoryTrials.space

theorem checked : ProbePacket.Checked launch [1] [packet] := by
  have h := accepted
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (ProbePacket.audit_iff _ _ _).mp h.1.1.2

theorem seed_binding : cfg.seed = Statement.digest launch.src.seed :=
  congrArg (fun b : Block => fun j => (b j).toFin) checked.launch.seed

theorem winner : FinalizeRead.Winner launch 0 row packet 0 :=
  ⟨(FinalizeRead.check_iff checked.launch 0 row).mp (by decide +kernel),
    (checked.packets [] packet [] rfl).1,rfl,rfl⟩

theorem done :
    finish cfg launch [1] [packet] packetBytes inputs 0 row.bytes padded reduced last = some row := by
  have ok := (FinalizeRead.finalize_iff checked 0 row.bytes row).mpr
    ⟨rfl,[],packet,[],rfl,winner⟩
  unfold finish
  rw [show (0 : UInt64).toNat = 0 by rfl,ite_eq_left accepted,ok]
  change (if FinalizeRead.checkDraw launch row padded reduced last then some row else none) = _
  exact ite_eq_left (by decide +kernel)

theorem source_shape :
    initial.tops = [] ∧ initial.reads ++ nonce = sectionWords ∧ nonce = [0,0] ∧
    src.message.length = 426 ∧ src.width = 3 ∧
    RetainedEpilogue.Unified.Delegation.dimensions.lookupBits = 3 ∧
    RetainedEpilogue.Unified.capWords = 128 := by decide +kernel

/-- Local BLAKE2s slot zero, distinct from local Unified slot zero. The
nonce label records the winner. The start precedes the only probe. -/
def startLabel : Matches.Event := .lookup (.blake2_with_extended_control,0) 0
def jobBase := pool.lookup RecordedChecks.isolated.outer .blake2_with_extended_control
  (fun _ => []) (fun _ => Nat.zero_le _)
def job := Events.job cfg sched jobBase
def workerRecords : List (Chronology.Record Key) :=
  [⟨⟨encode 0,packet.args launch,.probe packet.raw true,false⟩,[startLabel]⟩,
   ⟨⟨encode 0,row.args launch,row.verify,false⟩,[]⟩,
   ⟨⟨encode 0,row.args launch,row.project launch,false⟩,[]⟩]

theorem binding : Binding cfg jobBase workers :=
  lookup_binding pool RecordedChecks.isolated.outer .blake2_with_extended_control
    (fun _ => []) (fun _ => Nat.zero_le _)

theorem entries : ReadCheck.records job workerRecords = true := by
  apply (ReadCheck.records_iff _ _).mpr
  intro z hz
  rcases List.mem_cons.mp hz with rfl | rest
  · exact winner.issued.toMatches job (encode 0) false (Prod.ext seed_binding rfl) rfl
  rcases List.mem_cons.mp rest with rfl | rest
  · exact winner.checked.toMatches job (encode 0) false (Prod.ext seed_binding rfl) rfl
  obtain rfl := List.mem_singleton.mp rest
  exact (winner.toMatches job (encode 0) false (Prod.ext seed_binding rfl) rfl).1

theorem worker_audit : Events.audit cfg sched jobBase observed workerRecords = true := by
  have ok : ReadCheck.records (Events.job cfg sched jobBase) workerRecords = true := entries
  simp only [Events.audit,ok,Bool.and_true]
  decide +kernel

def workerInvariant : Bridge.Adaptive.Invariant job workers (Events.plan cfg sched)
    (fun _ => []) := by
  have h := worker_audit
  unfold workerRecords at h
  exact Events.checkedInvariant cfg sched binding h

theorem worker_tables (f : Key → QueryOracle.Answer NativeMemoryTrials.space) :
    Bridge.Simulates job workers f (Events.plan cfg sched) :=
  workerInvariant.simulates f

theorem worker_publication :
    RecordedRun.run cfg 1 (Events.initial cfg) inputs =
      some ⟨[⟨1,.done⟩],some 0,[.complete 1 382661363 true,.issue 0 0,.start]⟩ ∧
    cfg.header.slot = .lookup .blake2_with_extended_control ∧
    cfg.cores = 1 ∧ cfg.deterministic = false ∧
    packet.raw = row.output 0 ∧ row.passed = true ∧
    Matches.consume [] [((.blake2_with_extended_control,0),row.nonce)] [startLabel] = true := by
  refine ⟨by decide +kernel,rfl,rfl,rfl,winner.agreement.2.2.1,winner.agreement.2.2.2,?_⟩
  decide +kernel

section Delegated
open RetainedEpilogue RetainedEpilogue.Unified
def batch (xs : Words) : Batch := ⟨initial,nonce,xs⟩

theorem work :
    output = ((batch []).powSeed Blake.hashes RecordedChecks.header).get ∧
    Whir.work Delegation.dimensions.lookupBits
      ((batch []).powSeed Blake.hashes RecordedChecks.header) = true := by
  have eq : output = ((batch []).powSeed Blake.hashes RecordedChecks.header).get :=
    winner.checked.fields.2.2.2.2
  refine ⟨eq,?_⟩
  unfold Whir.work
  rw [← eq]
  decide +kernel

/-- The actual delegated prefix discharges the work guard. The field
reader thereafter needs exactly the generated number of canonical words. -/
theorem starts (t : NC4.Sidecar.Setup.Cache) (xs : Words)
    (len : xs.length = Delegation.evalWords) (fields : xs.all canonical = true) :
    NC4.Sidecar.Walk t (Delegation.starts Blake.hashes RecordedChecks.header NC4.Sidecar.Plan.done)
      ((sectionWords ++ xs).map NC4.Sidecar.Event.explicit) (batch xs) := by
  have shape : initial.setup.length = capWords ∧ initial.memory.length = capWords ∧
      initial.witness.length = capWords ∧ nonce.length = 2 := by decide +kernel
  rw [← source_shape.2.1,Initial.reads,source_shape.1,List.nil_append]
  simp only [List.map_append,List.append_assoc]
  unfold Delegation.starts
  refine read_iff.mpr ⟨initial.setup,_,shape.1,rfl,read_iff.mpr
    ⟨initial.memory,_,shape.2.1,rfl,read_iff.mpr ⟨initial.witness,_,shape.2.2.1,rfl,
      read_iff.mpr ⟨nonce,_,shape.2.2.2,rfl,?_⟩⟩⟩⟩
  change NC4.Sidecar.Walk t (requireOK (Whir.work Delegation.dimensions.lookupBits
    ((batch []).powSeed Blake.hashes RecordedChecks.header))
    (readFields Delegation.evalWords (fun vs => NC4.Sidecar.Plan.done (batch vs)))) _ _
  rw [requireOK,ite_eq_left work.2]
  exact fields_iff.mpr ⟨xs,[],len,fields,(List.append_nil _).symm,.done _⟩
end Delegated

/-- Register the launch and its own ordered CPU evidence before looking at
the verifier stream. Each local issuer supplies an explicit prior start.
The verifier site will have a separate row with no new launch. -/
structure Registration where
  config : Config Key
  base : Scenario Key Unit
  job : Launch
  counts : List Nat
  packets : List Packet
  inputs : List RecordedRun.Input
  n : UInt64
  row : FinalizeRead.Row
  padded : Words
  reduced : Words
  last : Block
  observed : List Events.Event
  prior : List (Chronology.Record Key)
  label : Matches.Event
  window : Words
  binding : Binding config base workers
  role : config.header.slot = job.src.slot
  root : config.seed = Statement.digest job.src.seed
  cores : config.cores = job.cores
  lookup : job.src.isMemory = false
  success : finish config job counts packets (ProbePacket.wire packets) inputs n
    row.bytes padded reduced last = some row
  worker : Events.audit config (scheduler inputs) base observed prior = true
  start : Chronology.events prior = [label]
  bytes : window = 0 :: (row.words ++ VerifierReads.raw 2 padded)

namespace Registration
variable (x : Registration)

/-- Only the immediate draw belongs to this window. Independent subsequent
draws remain in the audited entry and are never appended as rechecks. -/
def focus : Entry := ⟨x.row,2,[]⟩
def draw : Sample := ⟨x.padded,(x.padded.drop 1).take 12,x.last⟩
def call := ReaderReplay.call x.job x.focus x.draw x.n
def visit := ReaderReplay.visit x.job x.focus x.draw x.n
def cpu := Events.job x.config (scheduler x.inputs) x.base
def before := RepeatReads.initialReads x.config x.job x.inputs x.n x.row
def after := RepeatReads.records x.config x.job [x.visit]
def combined := RepeatReads.joined x.config x.cpu x.before.length [x.call]
def history := Chronology.seen x.after ++ x.before
def plan := RepeatReads.priorPlan (Events.plan x.config (scheduler x.inputs)) x.before.length

theorem sample :
    VerifierReads.sample x.job.src x.n x.row = some x.draw := by
  obtain ⟨_,_,v,_,a,ha,hp,_,hs⟩ := RepeatReads.finished x.success
  have eq : x.draw = a := by
    rw [FinalizeRead.Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq,x.lookup] at ha
    change x.padded = a.padded at hp
    change x.last = a.last at hs
    rw [draw,hp,hs,← ha.2]
    rfl
  rw [eq]
  refine VerifierReads.sample_iff.mpr ⟨⟨?_,v.nonce,v.args,v.verify⟩,ha⟩
  exact ⟨show 0 < 1 ∧ 1 ≤ workers by decide +kernel,v.args.width,
    v.fields.2.2.2.1.le.trans v.launch.bits,v.args.seed⟩

theorem capture :
    VerifierReads.capture x.job.src x.n x.row (bytesOf x.window) = some x.draw := by
  apply VerifierReads.capture_iff.mpr
  obtain ⟨v,d⟩ := VerifierReads.sample_iff.mp x.sample
  refine ⟨v,d,?_⟩
  rw [x.bytes,x.lookup]
  rfl

theorem correspondence :
    x.row.passed = true ∧ x.draw.reduced = x.reduced ∧
    x.padded.length = 16 ∧ x.draw.raw.length = 12 ∧
    x.padded.take 13 = x.row.output 0 :: x.draw.raw ∧
    FinalizeRead.exposed (x.row.project x.job).view =
      (x.padded.take 13).map BitVec.toNat ∧
    NativeSampler.DrawLayout.consume
      (RetainedEpilogue.Unified.Statement.result x.job.src.seed x.row.lo x.row.hi)
      13 0 0 = ((x.padded.take 13).map BitVec.toNat,fun j =>
        RetainedEpilogue.Unified.Statement.encode (x.last j)) := by
  obtain ⟨_,_,pass,_,red,_⟩ := ReaderReplay.match_launch (e := x.focus) x.success x.sample
  have v := (RepeatReads.finished x.success).2.2.1
  have h : x.row.sample? x.job = some x.draw := (VerifierReads.sample_iff.mp x.sample).2
  obtain ⟨_,nr,np,take,_,advance⟩ := v.sampler h
  rw [x.lookup] at nr np take advance
  have front : x.padded.take 13 = x.row.output 0 :: x.draw.raw := take
  refine ⟨pass,red,np,nr,front,?_,?_⟩
  · rw [front,List.map_cons]
    exact (v.exposed_words h).2.2.1
  · rw [front,List.map_cons]
    exact advance

theorem lanes (j : Nat) (hj : j < 2) (k : Fin 6) :
    let d := RetainedEpilogue.Unified.Statement.result x.job.src.seed x.row.lo x.row.hi
    let w := NativeSampler.DrawLayout.sample d j k
    x.draw.raw[j*6+k.val]? = some (RetainedEpilogue.Unified.Statement.asWord w) ∧
    (x.reduced.map BitVec.toNat)[j*6+k.val]? = some (NativeSampler.reduce w.val) := by
  rw [← x.correspondence.2.1]
  exact VerifierReads.coefficients x.capture j (by rw [x.lookup]; exact hj) k

theorem replay :
    RepeatReads.replay x.job x.counts [x.call] x.row.bytes = some [x.visit] :=
  ReaderReplay.recheck (e := x.focus) x.success x.sample

theorem joined :
    complete x.combined x.history ∧ x.history = fixed x.combined ∧
    x.history.length = 2 + x.before.length ∧
    ∃ p ∈ x.packets, p.value = x.n.toNat ∧ p.lo = x.row.lo ∧ p.hi = x.row.hi ∧
      p.raw = x.row.output 0 ∧ p.passed = x.row.passed :=
  (ReaderReplay.combined (e := x.focus) x.binding x.role x.root x.cores x.success x.sample).2

theorem audit :
    Chronology.seen x.prior = x.before ∧
    ReadCheck.audit x.combined x.plan (x.prior ++ x.after) = true ∧
    Chronology.seen (x.prior ++ x.after) = fixed x.combined ∧
    Chronology.events (x.prior ++ x.after) = [x.label] := by
  obtain ⟨h,ok,eq,st⟩ := RepeatReads.recorded_audit x.binding x.role x.root x.cores
    x.success x.worker x.replay
  exact ⟨h,ok,eq,st.trans x.start⟩

theorem repeat_key :
    (x.history.map Prod.fst).toFinset = (x.before.map Prod.fst).toFinset ∧
    x.after.map Events.expected = [.verify x.n.toNat,.full x.n.toNat] ∧
    Chronology.events x.after = [] := by
  have h := RepeatReads.physical x.config x.replay
  exact ⟨(RepeatReads.no_new_requests x.success x.replay).1,h.1,h.2.2⟩

theorem footprint {e : Nat} (f : Table e) :
    RepeatReads.raw x.cpu f x.history = RepeatReads.raw x.cpu f x.before :=
  RepeatReads.same_footprint x.cpu f x.success x.replay
    (by intro a mem _; obtain rfl := List.mem_singleton.mp mem; rfl)


/-- The byte position is computed from all the preceding variable-length
entries. Equality of the independently decoded 19-word row is sufficient.
No premise about the stream's padding, reduction or digest is required. -/
theorem located {es : List Entry} {mem e : Entry} {bs : List Byte} {i : Nat}
    (ok : VerifierReads.audit es mem bs = true) (idx : es[i]? = some e)
    (first : e.first = 2) (eq : e.row.bytes = x.row.bytes) :
    let pre := bytesOf ((es.take i).flatMap (fun y => y.words false))
    let buf := (bs.drop pre.length).take (bytesOf x.window).length
    buf = bytesOf x.window ∧
    VerifierReads.capture x.job.src x.n e.row buf = some x.draw ∧
    RepeatReads.replay x.job x.counts [x.call] e.row.bytes = some [x.visit] := by
  intro pre buf
  have rowEq : e.row = x.row := Option.some.inj
    (((FinalizeRead.decode_iff _ e.row).mpr rfl).symm.trans
      ((FinalizeRead.decode_iff _ x.row).mpr eq))
  obtain ⟨hi,hv⟩ := List.getElem?_eq_some_iff.mp idx
  have split : es = es.take i ++ e :: es.drop (i+1) := by
    rw [← hv,← List.drop_eq_getElem_cons hi,List.take_append_drop]
  have got : VerifierReads.sample x.job.src x.n e.row = some x.draw := by
    rw [rowEq]; exact x.sample
  have cap := VerifierReads.observed (e := e) (by rw [x.lookup]; exact first) got
  rw [x.lookup] at cap
  have body := (VerifierReads.capture_iff.mp cap).2.2
  rw [x.lookup,rowEq] at body
  change bytesOf (e.body false) =
    bytesOf (0 :: (x.row.words ++ VerifierReads.raw 2 x.padded)) at body
  rw [← x.bytes] at body
  have cut : buf = bytesOf x.window := by
    have app (u v : Words) : bytesOf (u ++ v) = bytesOf u ++ bytesOf v :=
      List.flatMap_append
    unfold buf pre
    rw [VerifierReads.located ok _ _ _ split]
    simp only [app,List.append_assoc,body]
    rw [List.drop_left]
    exact List.take_left
  rw [eq]
  rw [body,← cut] at cap
  exact ⟨cut,cap,x.replay⟩

end Registration

def primary : Registration :=
  ⟨RecordedChecks.cfg,RecordedChecks.base RecordedChecks.isolated,RecordedChecks.launch,
   [16],RecordedChecks.packets,RecordedChecks.inputs,15,RecordedChecks.row,
   RecordedChecks.padded,RecordedChecks.reduced,RecordedChecks.last,
   RecordedChecks.observed,RecordedChecks.records,RecordedChecks.startLabel,primaryWindow,
   RecordedChecks.bound _,rfl,RecordedChecks.seed_binding,rfl,rfl,RecordedChecks.finished,
   RecordedChecks.audit _,RecordedChecks.count_reads.2.2.1,by decide +kernel⟩

def secondary : Registration :=
  ⟨cfg,jobBase,launch,[1],[packet],inputs,0,row,padded,reduced,last,observed,
   workerRecords,startLabel,secondaryWindow,binding,rfl,seed_binding,rfl,rfl,
   done,worker_audit,rfl,by decide +kernel⟩

theorem both_captures :
    VerifierReads.capture RecordedChecks.src 15 RecordedChecks.row (bytesOf primaryWindow) =
      some primary.draw ∧
    VerifierReads.capture src 0 row (bytesOf secondaryWindow) = some secondary.draw :=
  ⟨primary.capture,secondary.capture⟩

theorem both_plays :
    complete primary.combined primary.history ∧ primary.history = fixed primary.combined ∧
    primary.history.length = 20 ∧
    complete secondary.combined secondary.history ∧ secondary.history = fixed secondary.combined ∧
    secondary.history.length = 5 :=
  ⟨primary.joined.1,primary.joined.2.1,primary.joined.2.2.1,
   secondary.joined.1,secondary.joined.2.1,secondary.joined.2.2.1⟩

/-- Keep both original start registrations. Each suffix consists only of
the later verifier check and the advancing read at that checked nonce. -/
theorem starts_preserved :
    Chronology.events (primary.prior ++ primary.after) = [RecordedChecks.startLabel] ∧
    Chronology.events (secondary.prior ++ secondary.after) = [startLabel] ∧
    primary.after.map Events.expected = [.verify 15,.full 15] ∧
    secondary.after.map Events.expected = [.verify 0,.full 0] :=
  ⟨primary.audit.2.2.2,secondary.audit.2.2.2,primary.repeat_key.2.1,secondary.repeat_key.2.1⟩

theorem same_request :
    (packet.args launch).request = job.req (encode 0) ∧
    (row.args launch).request = job.req (encode 0) ∧
    (row.args (VerifierReads.launch src row)).request = job.req (encode 0) ∧
    job.req (encode 0) = (Statement.digest src.seed,(0 : UInt64).toFin) ∧
    NativeRead (job.req (encode 0)) false .probe (.word 382661363) ∧
    NativeRead (job.req (encode 0)) false .full (row.project launch).view := by
  have j : job.req (encode 0) = (Statement.digest src.seed,(0 : UInt64).toFin) :=
    Prod.ext seed_binding rfl
  have request : (row.args launch).request = job.req (encode 0) :=
    winner.checked.request.trans j.symm
  refine ⟨request,request,request,j,?_,?_⟩
  · rw [j]; exact winner.checked.native
  · rw [j]; exact (winner.checked.full winner.agreement.2.2.2).2

theorem delegated_words :
    secondary.draw.raw = (padded.drop 1).take 12 ∧
    secondary.draw.reduced = reduced ∧
    padded = List.ofFn output ++ List.ofFn last ∧
    padded.take 13 = 382661363 :: secondary.draw.raw ∧
    padded.drop 13 = [3749029505,11773248,1259778630] ∧
    reduced = (batch []).challenges RetainedEpilogue.Unified.Blake.hashes RecordedChecks.header ∧
    last = ((batch []).afterPow RetainedEpilogue.Unified.Blake.hashes RecordedChecks.header).get := by
  have got : row.sample? launch = some secondary.draw :=
    (VerifierReads.sample_iff.mp secondary.sample).2
  have z := winner.checked.lookup got (kind := .blake2_with_extended_control)
    (b := batch []) (hdr := RecordedChecks.header) rfl rfl
  exact ⟨rfl,secondary.correspondence.2.1,by decide +kernel,
    secondary.correspondence.2.2.2.2.1,by decide +kernel,
    secondary.correspondence.2.1.symm.trans z.1,z.2.1⟩

theorem delegated_audit :
    ReadCheck.audit secondary.combined secondary.plan
      (workerRecords ++ secondary.after) = true ∧
    secondary.history.map Prod.fst = List.replicate 5 (encode 0) ∧
    (job.req (encode 0)) ≠ (primary.cpu.req (encode 15)) := by
  refine ⟨secondary.audit.2.1,rfl,?_⟩
  intro h
  have eq : (encode 0).val = (encode 15).val := congrArg (fun x : Request => x.2.val) h
  exact (by decide +kernel : (encode 0).val ≠ (encode 15).val) eq

/-! Whole-stream comparison. Only the two lookup windows are embedded.
The decoder proposes entries for VerifierReads.audit. That audit checks
all widths, work digests, raw and iterator blocks and reconstructs the
entire byte string, including tags, offsets and block indices. -/
namespace Stream

private def chunks : Nat → Words → Option (List VerifierReads.Extra × Words)
  | 0, _ => none
  | fuel+1, ws => do
    if ws.head? = some 1 then
      let some n := ws[2]? | none
      let k := n.toNat
      guard (0 < k ∧ k ≤ 239 ∧ k*11 ≤ ws.length)
      let start : Block := fun i => ws[3+i.val]?.getD 0
      let (more,tail) ← chunks fuel (ws.drop (k*11))
      return (⟨k,start⟩ :: more,tail)
    else return ([],ws)

private def rows : Nat → Words → Option (List Entry × Entry)
  | 0, ws => do
    guard (ws.head? = some 0 ∧ ws.length = 20 + 43*10)
    let r ← FinalizeRead.unpack ((ws.drop 1).take 19)
    return ([],⟨r,6,[]⟩)
  | n+1, ws => do
    guard (ws.head? = some 0)
    let r ← FinalizeRead.unpack ((ws.drop 1).take 19)
    let (groups,tail) ← chunks 240 (ws.drop 20)
    let first :: rest := groups | none
    let (es,m) ← rows n tail
    return (⟨r,first.count,rest⟩ :: es,m)

def decode (bs : List Byte) : Option (List Entry × Entry) := do
  guard (bs.length = 17676)
  rows 67 (← wordsOf bs)

def blocks (es : List Entry) := (es.flatMap VerifierReads.Entry.chunks).sum
def offset (es : List Entry) (i : Nat) :=
  (bytesOf ((es.take i).flatMap (fun e => e.words false))).length

def selected (es : List Entry) (i pos : Nat) (x : Registration) :=
  match es[i]? with
  | none => false
  | some e => decide (e.first = 2 ∧ e.row.bytes = x.row.bytes ∧ offset es i = pos)

def check (bs : List Byte) : Bool :=
  match decode bs with
  | none => false
  | some (es,m) =>
    VerifierReads.audit es m bs &&
    decide (blocks es = 239 ∧ blocks (es.take 34) = 123) &&
    selected es 0 0 primary && selected es 34 8132 secondary

/-- Index i counts work records only. The position counts bytes of every
intervening row, including independent draws. -/
def Found (es : List Entry) (bs : List Byte) (i pos : Nat) (x : Registration) : Prop :=
  ∃ e, es[i]? = some e ∧ e.first = 2 ∧ offset es i = pos ∧ e.row.bytes = x.row.bytes ∧
    (bs.drop pos).take 168 = bytesOf x.window ∧
    VerifierReads.capture x.job.src x.n e.row ((bs.drop pos).take 168) = some x.draw ∧
    RepeatReads.replay x.job x.counts [x.call] e.row.bytes = some [x.visit]

theorem find {es : List Entry} {m : Entry} {bs : List Byte}
    {i pos : Nat} {x : Registration} (ok : VerifierReads.audit es m bs = true)
    (sel : selected es i pos x = true) (len : (bytesOf x.window).length = 168) :
    Found es bs i pos x := by
  unfold selected at sel
  cases idx : es[i]? with
  | none => rw [idx] at sel; contradiction
  | some e =>
    rw [idx] at sel
    obtain ⟨first,eq,off⟩ := of_decide_eq_true sel
    refine ⟨e,idx,first,off,eq,?_⟩
    rw [← off,← len]
    exact x.located ok idx first eq

theorem sound {bs : List Byte} (ok : check bs = true) :
    ∃ es m, decode bs = some (es,m) ∧ VerifierReads.audit es m bs = true ∧
    es.length = 67 ∧ (es ++ [m]).map Entry.bits = VerifierReads.schedule ∧
    blocks es = 239 ∧ blocks (es.take 34) = 123 ∧
    m.first = 6 ∧ m.rest = [] ∧ bs = VerifierReads.wire es m ∧
    Found es bs 0 0 primary ∧ Found es bs 34 8132 secondary := by
  unfold check at ok
  cases eq : decode bs with
  | none => rw [eq] at ok; contradiction
  | some pair =>
    obtain ⟨es,m⟩ := pair
    rw [eq] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨all,counts⟩,a⟩,b⟩ := ok
    obtain ⟨n,s,f,r,w,_⟩ := VerifierReads.accounted all
    exact ⟨es,m,rfl,all,n,s,counts.1,counts.2,f,r,w,
      find all a (by decide +kernel),find all b (by decide +kernel)⟩

theorem positions {bs : List Byte} (ok : check bs = true) :
    bs.take 168 = bytesOf primaryWindow ∧ (bs.drop 8132).take 168 = bytesOf secondaryWindow ∧
    ((bs.take 168).drop 4).take 76 = RecordedChecks.row.bytes ∧
    ((bs.drop 8132).take 168 |>.drop 4).take 76 = row.bytes := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,a,_⟩,⟨_,_,_,_,_,b,_⟩⟩ := sound ok
  rw [List.drop_zero] at a
  refine ⟨a,b,?_,?_⟩
  · rw [a]; decide +kernel
  · rw [b]; decide +kernel

end Stream

/-! Bind the worker exports, archive slices and audited verifier file.
The same R5 file layout is used for the second search. Its archive field
holds only the delegated caps and nonce. The common header is checked
once in the primary prefix. -/

def eventWords : Words := observed.flatMap fun e =>
  match e with
  | .start => RecordedChecks.frame 0 launch.bits cfg.cores cfg.deterministic.toNat
  | _ => RecordedChecks.serialFrame e

theorem wire_layout :
    eventWords = RecordedChecks.frame 0 3 1 0 ++ RecordedChecks.frame 2 0 0 0 ++
      RecordedChecks.frame 3 1 0 0 ++ RecordedChecks.frame 5 0 0 0 ++
      RecordedChecks.frame 6 0 0 0 ++ RecordedChecks.frame 7 0 0 0 ∧
    eventWords.length = 48 ∧ packet.words = [0,0,0,382661363,1] ∧
    (primaryWindow.drop 1).take 19 = RecordedChecks.row.words ∧
    (secondaryWindow.drop 1).take 19 = row.words ∧
    secondaryWindow.drop 20 = [1,0,2] ++ List.ofFn output ++ [1,1,2] ++ List.ofFn last := by
  decide +kernel

def delegatedFiles : RecordedChecks.Files :=
  ⟨bytesOf sectionWords,packetBytes,bytesOf eventWords,row.bytes,
   bytesOf padded,bytesOf reduced,bytesOf (List.ofFn last)⟩

structure Evidence where
  main : RecordedChecks.Files
  delegated : RecordedChecks.Files
  evaluations : Words
  reader : List Byte

def verify (f : Evidence) : Bool :=
  RecordedChecks.matchesFiles f.main && decide (f.delegated = delegatedFiles) &&
  decide (f.evaluations.length = RetainedEpilogue.Unified.Delegation.evalWords) &&
  f.evaluations.all RetainedEpilogue.Unified.canonical && Stream.check f.reader

theorem files {f : Evidence} (ok : verify f = true) :
    f.main = RecordedChecks.expected ∧ f.delegated = delegatedFiles ∧
    Stream.check f.reader = true ∧
    ((f.reader.take 168).drop 4).take 76 = f.main.verification ∧
    (((f.reader.drop 8132).take 168).drop 4).take 76 = f.delegated.verification ∧
    wordsOf f.delegated.archivePrefix = some (initial.reads ++ nonce) ∧
    wordsOf f.delegated.events = some eventWords ∧
    wordsOf f.delegated.draw = some secondary.draw.padded ∧
    wordsOf f.delegated.reduced = some secondary.draw.reduced ∧
    wordsOf f.delegated.last = some (List.ofFn secondary.draw.last) ∧
    finish cfg launch [1] [packet] f.delegated.packets inputs 0
      f.delegated.verification padded reduced last = some row := by
  simp only [verify,RecordedChecks.matchesFiles,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨a,b⟩,_⟩,_⟩,log⟩ := ok
  obtain ⟨_,_,u,v⟩ := Stream.positions log
  rw [a,b,source_shape.2.1,delegated_words.2.1]
  exact ⟨rfl,rfl,log,u,v,NC4.Sparse.words_bytes _,NC4.Sparse.words_bytes _,
    NC4.Sparse.words_bytes _,NC4.Sparse.words_bytes _,NC4.Sparse.words_bytes _,done⟩

theorem reader {f : Evidence} (ok : verify f = true) (t : NC4.Sidecar.Setup.Cache) :
    NC4.Sidecar.Walk t (RetainedEpilogue.Unified.Delegation.starts
      RetainedEpilogue.Unified.Blake.hashes RecordedChecks.header NC4.Sidecar.Plan.done)
      ((sectionWords ++ f.evaluations).map NC4.Sidecar.Event.explicit) (batch f.evaluations) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact starts t _ ok.1.1.2 ok.1.2

/-- Read-only paths to the archive, the directory holding primary.bin
and secondary.bin, and the 350-observation export, respectively. -/
def load (archiveFile dir readerFile : System.FilePath) : IO Evidence := do
  let asBytes := fun (a : ByteArray) => a.data.toList.map UInt8.toBitVec
  let srcBytes ← IO.FS.readBinFile archiveFile
  unless srcBytes.size == 351541 * 4 do throw (IO.userError "Unexpected archive length")
  let read := fun (p : System.FilePath) => asBytes <$> IO.FS.readBinFile p
  let sectionAt := fun i j => asBytes (srcBytes.extract (4*i) (4*j))
  let fetch := fun (name : String) (part : List Byte) => do
    let sub := dir / name
    return (⟨part,← read (dir / (name ++ ".bin")),← read (sub / "events.bin"),
      ← read (sub / "verification.bin"),← read (sub / "draw.bin"),
      ← read (sub / "reduced.bin"),← read (sub / "last.bin")⟩ : RecordedChecks.Files)
  let some xs := wordsOf (sectionAt 186532 (186532 + RetainedEpilogue.Unified.Delegation.evalWords))
    | throw (IO.userError "Partial field word")
  return ⟨← fetch "primary" (sectionAt 0 1619),← fetch "secondary" (sectionAt 186146 186532),
    xs,← read readerFile⟩

def replayFiles (archiveFile dir readerFile : System.FilePath) : IO Bool := do
  return verify (← load archiveFile dir readerFile)

/-- These controls do not rely on exceptions from the host parser. -/
theorem rejected_worker :
    accept cfg inputs.dropLast 0 = false ∧ accept cfg inputs 1 = false ∧
    accept cfg (inputs.set 1 (.quiet 0 (.complete 0 382661363 true))) 0 = false ∧
    FinalizeRead.check launch 0 {row with bits := 5} = false ∧
    FinalizeRead.check launch 0 {row with output := Function.update output 7 0} = false ∧
    FinalizeRead.checkDraw launch row padded ((padded.take 12).map
      RetainedEpilogue.Unified.reduceRaw) last = false ∧
    FinalizeRead.checkDraw launch row (padded.set 15 0) reduced last = false := by
  decide +kernel

theorem rejected_window {buf : List Byte} (changed : buf ≠ bytesOf secondaryWindow) :
    VerifierReads.capture src 0 row buf = none := by
  cases h : VerifierReads.capture src 0 row buf with
  | none => rfl
  | some a =>
    obtain ⟨_,got,eq⟩ := VerifierReads.capture_iff.mp h
    obtain ⟨_,actual,bytes⟩ := VerifierReads.capture_iff.mp both_captures.2
    cases Option.some.inj (got.symm.trans actual)
    exact (changed (eq.trans bytes.symm)).elim

theorem rejected_stream {bs : List Byte}
    (changed : (bs.drop 8132).take 168 ≠ bytesOf secondaryWindow) :
    Stream.check bs = false := by
  cases ok : Stream.check bs with
  | false => rfl
  | true => exact (changed (Stream.positions ok).2.1).elim

#print axioms sectionWords
#print axioms initial
#print axioms src
#print axioms nonce
#print axioms seed
#print axioms output
#print axioms last
#print axioms padded
#print axioms reduced
#print axioms primaryWindow
#print axioms secondaryWindow
#print axioms launch
#print axioms packet
#print axioms packetBytes
#print axioms row
#print axioms pool
#print axioms cfg
#print axioms inputs
#print axioms sched
#print axioms observed
#print axioms accepted
#print axioms checked
#print axioms seed_binding
#print axioms winner
#print axioms done
#print axioms source_shape
#print axioms startLabel
#print axioms jobBase
#print axioms job
#print axioms workerRecords
#print axioms binding
#print axioms entries
#print axioms worker_audit
#print axioms workerInvariant
#print axioms worker_tables
#print axioms worker_publication
#print axioms batch
#print axioms work
#print axioms starts
#print axioms Registration
#print axioms Registration.focus
#print axioms Registration.draw
#print axioms Registration.call
#print axioms Registration.visit
#print axioms Registration.cpu
#print axioms Registration.before
#print axioms Registration.after
#print axioms Registration.combined
#print axioms Registration.history
#print axioms Registration.plan
#print axioms Registration.sample
#print axioms Registration.capture
#print axioms Registration.correspondence
#print axioms Registration.lanes
#print axioms Registration.replay
#print axioms Registration.joined
#print axioms Registration.audit
#print axioms Registration.repeat_key
#print axioms Registration.footprint
#print axioms Registration.located
#print axioms primary
#print axioms secondary
#print axioms both_captures
#print axioms both_plays
#print axioms starts_preserved
#print axioms same_request
#print axioms delegated_words
#print axioms delegated_audit
#print axioms Stream.decode
#print axioms Stream.blocks
#print axioms Stream.offset
#print axioms Stream.selected
#print axioms Stream.check
#print axioms Stream.Found
#print axioms Stream.find
#print axioms Stream.sound
#print axioms Stream.positions
#print axioms eventWords
#print axioms wire_layout
#print axioms delegatedFiles
#print axioms Evidence
#print axioms verify
#print axioms files
#print axioms reader
#print axioms load
#print axioms replayFiles
#print axioms rejected_worker
#print axioms rejected_window
#print axioms rejected_stream
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReaderChecks
