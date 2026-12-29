import NativeWorkCertified

/-!
Executable checks for the concrete FF09 reads in a chronological record.
Check each occurrence independently, including abandoned probes, discarded
answers and verifier rechecks. Verification tests the pre-assertion digest.
A correct report of a failing work test is a valid read.

Rust correspondence still needs the actual header and initial fields
or ordered machine and delegation data, the seed, u64 and limb writes,
width, operation, raw words/digests and pass flags. Reconstructed values
need a link to that execution. Capture must include each key, discard
status and batch of starts in the actual order. The flag never filters
the log. The fixed slot identifies only the family, leaving test tuples
and memory rows external. No comparison with an ideal hash is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReadCheck
open HashRead NativeAttempts WorkStops.CPU
open RetainedEpilogue.Unified
open NativeSampler.DrawLayout (input input_injective)
open Chronology (Record seen events)
attribute [local irreducible] Blake.hashes Statement.hash NativeMemoryTrials.space

variable {J K α : Type}

/-- Compare exactly the eight u32 lanes, without a function equality oracle. -/
def block (x y : Block) : Bool := decide (List.ofFn x = List.ofFn y)

private theorem block_iff (x y : Block) : block x y = true ↔ x = y := by
  rw [block,decide_eq_true_eq,List.ofFn_inj]

/-- Compare the complete native ten-word preimages before hashing. -/
def request (x y : Request) : Bool := decide (input x.1 x.2 = input y.1 y.2)

theorem request_iff (x y : Request) : request x y = true ↔ x = y := by
  rw [request,decide_eq_true_eq]
  constructor
  · intro eq
    obtain ⟨seed,nonce⟩ := input_injective eq
    exact Prod.ext seed nonce
  · rintro rfl
    rfl

/-- Idle is never an active read. Compare the family even at equal widths. -/
def slot : Option Slot → Slot → Bool
  | some (.lookup k), .lookup j => decide (k = j)
  | some .memory, .memory => true
  | _, _ => false

private theorem slot_iff (x : Option Slot) (y : Slot) : slot x y = true ↔ x = some y := by
  cases x with
  | none => cases y <;> simp [slot]
  | some x => cases x <;> cases y <;> simp [slot]

/-- Recompute the seed from Initial.message or the tagged statement
preimage. The low and high u32s are checked against the same u64. -/
def args (a : Args) : Bool :=
  decide (a.bits = a.src.width) &&
  decide (a.lo.toNat = a.nonce.toNat % 2^32) &&
  decide (a.hi.toNat = a.nonce.toNat / 2^32) &&
  block a.seed a.src.seed.get

theorem args_iff (a : Args) : args a = true ↔ a.Valid := by
  simp only [args,Bool.and_eq_true,decide_eq_true_eq,block_iff]
  exact ⟨fun ⟨⟨⟨w,l⟩,h⟩,s⟩ => ⟨s,l,h,w⟩,fun h => ⟨⟨⟨h.width,h.low⟩,h.high⟩,h.seed⟩⟩

/-- Check every adjacent transition, including unused lanes of the last
digest. Only the root has nonce limbs. -/
def chain (a : Args) {n : Nat} (d : Fin (n+1) → Block) : Bool :=
  block (d 0) a.root.get &&
  (List.finRange n).all fun i =>
    block (d i.succ) (Blake.hashes.hash (List.ofFn (d i.castSucc))).get

theorem chain_iff (a : Args) {n : Nat} (d : Fin (n+1) → Block) :
    chain a d = true ↔ Chain a d := by
  simp only [chain,Chain,Bool.and_eq_true,block_iff,List.all_eq_true,
    List.mem_finRange,forall_const]

def reading (a : Args) : Reading → Bool
  | .probe w ok => decide (w = a.root 0) && decide (ok = passes w a.bits)
  | .verify d ok => block d a.root.get && decide (ok = passes (d 0) a.bits)
  | .lookup d => !a.src.isMemory && chain a d
  | .memory d => a.src.isMemory && chain a d

theorem reading_iff (a : Args) (x : Reading) :
    reading a x = true ↔ Reading.Checked a x := by
  cases x <;> simp only [reading,Reading.Checked,Bool.and_eq_true,decide_eq_true_eq,
    block_iff,chain_iff,Bool.not_eq_true']

/-- A runtime caller needs just the two fixed projections. No evaluation
of a table, execution predicate or finish function is required. -/
def checkAt (req : J → Request) (tag : J → Option Slot) (e : Entry J) : Bool :=
  slot (tag e.key) e.args.src.slot && request (req e.key) e.args.request &&
    args e.args && reading e.args e.reading

def entry (s : Scenario J K) : Entry J → Bool :=
  checkAt s.req (fun j => (s.test j).slot)

theorem entry_iff (s : Scenario J K) (e : Entry J) :
    entry s e = true ↔ HashRead.Matches s e := by
  simp only [entry,checkAt,Bool.and_eq_true,slot_iff,request_iff,args_iff,reading_iff]
  exact ⟨fun ⟨⟨⟨t,r⟩,a⟩,w⟩ => ⟨a,w,r,t⟩,
    fun h => ⟨⟨⟨h.slot,h.request⟩,h.args⟩,h.words⟩⟩

/-- On a visit reconstructed from a preimage and a u64, only the two
external key bindings remain. This also covers failed and discarded reads. -/
theorem visit_iff (s : Scenario J K) (v : Visit J) :
    entry s v.entry = true ↔ s.req v.key = (Statement.digest v.src.seed,v.nonce.toFin) ∧
      (s.test v.key).slot = some v.src.slot := by
  rw [entry_iff]
  exact ⟨fun h => ⟨h.request,h.slot⟩,
    fun ⟨r,t⟩ => ⟨(reconstructed v).1,(reconstructed v).2,r,t⟩⟩

def recordsAt (req : J → Request) (tag : J → Option Slot) (rs : List (Record J)) : Bool :=
  rs.all fun r => checkAt req tag r.read

def records (s : Scenario J K) : List (Record J) → Bool :=
  recordsAt s.req (fun j => (s.test j).slot)

theorem records_iff (s : Scenario J K) (rs : List (Record J)) :
    records s rs = true ↔ ∀ r ∈ rs, HashRead.Matches s r.read := by
  change (rs.all fun r => entry s r.read) = true ↔ _
  simp only [List.all_eq_true,entry_iff]

/-- A concrete extractor can provide just these two functions. Bind them
to the fixed scenario on the recorded keys, with no premise on unused keys. -/
theorem bindings_iff (s : Scenario J K) (rs : List (Record J))
    (req : J → Request) (tag : J → Option Slot)
    (keys : ∀ r ∈ rs, req r.read.key = s.req r.read.key)
    (slots : ∀ r ∈ rs, tag r.read.key = (s.test r.read.key).slot) :
    recordsAt req tag rs = true ↔ ∀ r ∈ rs, HashRead.Matches s r.read := by
  rw [recordsAt,List.all_eq_true]
  refine forall_congr' fun r => forall_congr' fun mem => ?_
  rw [← entry_iff,entry,checkAt,checkAt,keys r mem,slots r mem]

/-- A second visit must pass its own check, regardless of its discard flag. -/
theorem occurrence (s : Scenario J K) (pre post : List (Record J)) (r : Record J) :
    records s (pre ++ r :: post) = (records s pre && (entry s r.read && records s post)) := by
  rw [records,recordsAt,List.all_append,List.all_cons]
  rfl

variable [DecidableEq J] (s : Scenario J K) (plan : Plan J)

def audit (rs : List (Record J)) : Bool :=
  decide (rs.length ≤ s.fuel) && records s rs && Chronology.scan s plan [] rs

theorem audit_iff (rs : List (Record J)) :
    audit s plan rs = true ↔ Chronology.scan s plan [] rs = true ∧
      (∀ r ∈ rs, HashRead.Matches s r.read) ∧ rs.length ≤ s.fuel := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq,records_iff]
  exact ⟨fun ⟨⟨l,v⟩,c⟩ => ⟨c,v,l⟩,fun ⟨c,v,l⟩ => ⟨⟨l,v⟩,c⟩⟩

/-- Same history, reservation scope and conclusions as Chronology.checked. -/
theorem checked {b : Quota} {used : Bool} {xs : List (Reservation.Attempt α)}
    {ticket : Reservation.Output α} {rs : List (Record J)}
    (ok : audit s plan rs = true) (all : events rs = Reservation.observed xs)
    (replay : Reservation.replay b used xs = true) (hit : ticket ∈ Reservation.returned xs) :
    HashRead.Evidence s (seen rs) ∧ (seen rs).length ≤ s.fuel ∧ s.next (seen rs) = none ∧
    (∃ lookups sizes, (issued plan (seen rs)).Perm (grouped lookups sizes) ∧
      outputCheck b lookups sizes = true) ∧ fixed (gated b plan s) = fixed s := by
  obtain ⟨c,v,l⟩ := (audit_iff s plan rs).mp ok
  exact Chronology.checked s plan c v l all replay hit

open NativeChain NativeReceiptBudget NativeReceiptBudget.Machine
open RetainedEpilogue
open Integrated (quota)

theorem audit_fixed (p : GuestInput.Data) (rs : List (Record J)) :
    audit (GuestInput.fixedInput s p) plan rs = audit s plan rs := by
  have scan (h : WorkView.Seen J) :
      Chronology.scan (GuestInput.fixedInput s p) plan h rs = Chronology.scan s plan h rs := by
    induction rs generalizing h with
    | nil => rfl
    | cons r rs ih =>
      rw [Chronology.scan,Chronology.scan,ih]
      rfl
  rw [audit,audit,scan]
  rfl

/-- Drop-in form of the fixed-input return premise. Changing only the
execution predicate does not affect the checks. The reservation, output,
binding and execution obligations stay attached to this very same log. -/
theorem returned_iff {U B : Type} (it : Counted.Iterations U B) (v : Release)
    (key : Boundary.Hash) (bits : Nat) (fallback : Adapter.Reader) (p : GuestInput.Data)
    (rs : List (Record J)) (out : Outcome) (id claim : Digest) :
    Certificates.Returned it s plan v key bits fallback p rs out id claim ↔
      let x := s.finish (seen rs)
      audit s plan rs = true ∧
      (∃ (A : Type) (used : Bool) (xs : List (Reservation.Attempt A))
        (ticket : Reservation.Output A), events rs = Reservation.observed xs ∧
        Reservation.replay quota used xs = true ∧ ticket ∈ Reservation.returned xs) ∧
      (∃ a, ReturnBridge.Readback it v key bits fallback x a ∧
        List.ofFn a.output = List.ofFn claim ++ List.ofFn id) ∧
      ¬ Boundary.Different v.carrierHash (trial v x).record.answer v.id (trial v x).claim ∧
      (GuestInput.runs p claim → out.executes claim) := by
  dsimp only [Certificates.Returned]
  rw [← audit_fixed s plan p rs,audit_iff,and_assoc,and_assoc]
  rfl

/- Executable regression, independent of the scenario's unused fields.
Pinned fixtures/native/erc20_320.le32, terminal memory draw only.
Same zero-based LE32 slices as archive_work.py. The digest literals
are BLAKE2s-256 of the LE32 messages, computed independently. These
checks exercise the value model, not an archived worker history. -/
namespace Terminal
open NC4.Sidecar (Words)

-- Header [0,271). Statement.header consumes [128,227) and adds 13 zeros.
private def hdr : Words :=
  [2508033701,608633088,652124698,1257786295,3132292868,216097712,2350953088,2673222512,
   3274982094,3941500153,2194795030,2748721105,1028475414,2100446584,1714094157,2514258094,
   908129747,1296432053,1225176816,2656851179,2255801034,3837251946,3470821819,632291205,
   2403040572,1730177851,1350539364,850096940,2041181045,1667027051,1015345958,1247285668,
   3210923909,2960503766,177231156,3575286993,3080126273,1633561660,1059140416,602682521,
   2059614421,3487558081,133231181,2612567733,3928936690,4283385821,3121846098,3074405077,
   2793978793,3439369602,3954074571,473227997,3863254016,2927941575,3027905934,524863769,
   1545865730,1334123463,432327133,1499382654,2957634339,1967496618,1111529327,2356344934,
   1985094058,354327099,470722248,266799910,554567639,3432302188,1447950497,1022360893,
   959065388,1230418997,437009589,4188413273,2471479556,2589277402,2789403845,1615926034,
   1575459548,815500819,568225494,2025411293,1554109764,148382329,3581189565,1907031772,
   792789429,3931591114,3798000401,993509406,3032818604,2418763517,196094146,1906332159,
   3942314478,642542021,3780015047,3278427341,2968215505,3805232772,2361692467,3259197386,
   229332617,2537595327,3132446486,4077150977,3021540204,1727435508,544440482,3491328136,
   1741913025,41336073,865416959,3116480634,1813619349,170566341,2431509458,3939929616,
   2285379387,1910298281,2349727289,1631098482,4224157140,805205077,3273216900,705865194,
   0,145714,93,0,145670,93,0,145674,
   93,0,145678,93,0,145682,93,0,
   145686,93,0,145690,93,0,145694,93,
   0,145698,93,0,145702,93,1182980955,145590,
   93,2436598112,145594,93,2952751351,145598,93,353640863,
   145602,93,436942117,145606,93,1465635013,145610,93,
   3543388705,145614,93,305532764,145618,93,3253406207,145622,
   93,1083612898,145626,93,976838319,145630,93,2271066236,
   145634,93,1123609159,145638,93,922716257,145642,93,
   4058224382,145646,93,3818814133,145650,93,0,145654,
   93,1,145658,93,0,145662,93,3858826051,
   145666,93,0,145706,93,0,145710,93,
   1382396,145716,93,1663451632,602001603,13390749,931708766,1117765363,
   209037408,452219544,170119301,1720298441,50180597,1084738654,60420656,797201721,
   1096644982,278865473,1791460640,1259141165,1256653953,777683529,444691433,1677514419,
   1201783729,769014332,499935283,1205487410,129506476,17152215,1235198215,1416662494,
   731409813,1542232928,1410198235,1816610372,1953902183,1999319548,167295343,1006087807,
   1894069632,712347751,1039502198,206253308,451846800,1,1]

-- Machine cap [401,529), preceded by the tag and top words [271,273).
private def machine : Words :=
  [128,0,1] ++ List.replicate 13 0 ++
  [2571674486,2349158035,2055151916,3192804158,819636400,293296957,2507585886,3155480766,
   2025934379,3930470538,3167996459,992882154,1695740576,1514351330,1338930657,560077483,
   2806916007,3599317109,1591809987,2083088868,2695275325,1419934163,17556093,2392220831,
   3740818303,341757851,4252117185,1876141337,845073038,387555069,3104512892,4126298514,
   1645976592,2408532234,3328497020,3507554980,774547198,3671488776,3985077644,2913611526,
   241140379,2157808012,3008965166,3097801776,662365814,346889629,772610161,3580888004,
   1732597873,4281912570,493467562,1703874513,2565410315,1593650184,2381844177,2715607466,
   3357691708,2982041928,2633981074,3987304292,3324164701,199242593,4186809503,3098766841,
   3154825640,201984820,966755392,1911069764,3816435639,432393786,4255603237,3323846223,
   519535580,1629528353,1321102928,3920219338,1356756226,327427514,3594961889,269726932,
   4112472671,1773242871,2286197214,721944813,3613755603,3291657210,785150622,244687394,
   968820698,2503375142,776554960,1950980939,1923820583,2309424731,2581028218,2811235964,
   4069735601,1983147058,2494947062,3586133391,2937537177,279511098,3927249041,216102946,
   3906912468,592609436,2803376069,84859586,765843872,256454182,748302207,1606593314,
   1818326709,1843290342,1903999524,514445697,4287018221,1936603394,914565885,1463814195,
   1406424213,3555212993,3502743521,3413365774,3377157124,3509673080,3904033857,3626877297]

-- Delegation cap [186274,186402). Source.message inserts the tag.
private def delegation : Words :=
  [2865859756,4083229807,2886137995,3585929308,4284592349,2004165066,4080757047,1649033324,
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
   4143132954,3821630612,4216751120,958299008,3967708494,2173680433,2210725633,708448966]

private def seed : Block :=
  ![0x4e5f64c3,0xede71e1b,0x384fc689,0x8a9d8913,0x447701a0,0x7c413fa7,0x69b4376a,0x93fc6873]

private def digests : Fin 6 → Block :=
  ![![0x00000743,0xdb2641f1,0x9be1d0c4,0xf0cc539f,0x3788bf5e,0xba9fbef4,0xfc75a862,0x1af45298],
    ![0x8223d086,0x6689abc9,0x02fdb1f5,0xb8a7cc5f,0xf399f232,0x2f845539,0x415d7976,0x889f2642],
    ![0xe2c78521,0xc30cf82e,0xc2e70482,0x2e5a8249,0x1a8173e9,0x63fcd6b3,0x47a1c3b1,0x2dd63a3c],
    ![0x1dcc6833,0x47da4732,0xf7b81cae,0x7905b8d8,0x499fa107,0x54708dde,0x2b986d95,0xd3ec9b61],
    ![0x540deadb,0x6c474644,0xec762e68,0x772b31fc,0x09f8b96f,0xb3f7ae80,0xe8e53581,0xa2759068],
    ![0x3df58b76,0x844b2cfd,0x92eea291,0x5144a0b8,0xaf7b951e,0x50821b0c,0x273a8447,0x9d15d2cd]]

private def arg : Args :=
  ⟨.memory hdr 1 machine delegation,seed,327954,327954,0,19⟩

private def row (x : Reading) (discard : Bool) : Record Unit :=
  ⟨⟨(),arg,x,discard⟩,[]⟩

private def test (rs : List (Record Unit)) : Bool :=
  recordsAt (fun _ => (fun i => Statement.encode (seed i),(327954 : UInt64).toFin))
    (fun _ => some .memory) rs

-- Separately confirm the 42 reduced words in this selected header.
#guard Statement.challengeOK hdr arg.src.seed arg.lo arg.hi

-- Check the probe, verifier state and six full digests at one request.
#guard test [row (.probe 1859 true) false, row (.verify (digests 0) true) false,
  row (.memory digests) false]

-- Replay retains a correctly reported discarded visit and checks its bit.
#guard test [row (.probe 1859 true) false, row (.verify (digests 0) true) true]
#guard !test [row (.probe 1859 true) false, row (.verify (digests 0) false) true]

-- Even a changed spare lane at the end of a full read must be rejected.
#guard !test [row (.memory (fun i j => if i = 5 ∧ j = 7 then 0 else digests i j)) true]

end Terminal

#print axioms request_iff
#print axioms args_iff
#print axioms chain_iff
#print axioms reading_iff
#print axioms entry_iff
#print axioms visit_iff
#print axioms records_iff
#print axioms bindings_iff
#print axioms occurrence
#print axioms audit_iff
#print axioms checked
#print axioms audit_fixed
#print axioms returned_iff
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReadCheck
