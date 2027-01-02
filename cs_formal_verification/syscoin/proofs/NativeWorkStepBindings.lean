import NativeWorkTranscriptSteps
import NativeWorkReaderChecks

/-!
Local replay at the two terminal lookup entries and the final memory
entry. Coordinates are zero-based. Archive slices are LE32 word intervals,
file positions are bytes, and the shared counter counts prior reader actions.
This client uses the historical public archive, with no release assertion.
The imported TranscriptSteps is the separate round 9 module. Inputs for
replayFiles are erc20_320.le32, reader02.bin and steps02.bin in that order.
replayWithWorkers takes the directory of primary and secondary exports last.

The closed windows below are reduced by the kernel. The theorem files
is conditional on successful executable replay of the three complete
files. It recovers the computed outputs without comparing them in audit.
It leaves the origin of intervening messages and deployment external.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.StepBindings
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf)
open RetainedEpilogue.Unified (Blake.hashes Statement.digest)
open TranscriptSteps (Action reads steps transition initial digestOf)
open FinalizeRead (Sample)
attribute [local irreducible] RetainedEpilogue.Unified.Blake.hashes
  RetainedEpilogue.Unified.Statement.hash NativeMemoryTrials.space

/-- Inputs that determine the next observation given the incoming state.
No computed digest, commitment seed, or copied block appears here. -/
inductive Command where
  | commit (payload : Words)
  | digest
  | advance
  | verify (lo hi bits : Word)
  | raw (index count : Word)
  | iter (offset : Word)
  deriving DecidableEq

def command : Action → Command
  | .commit _ m => .commit m
  | .digest _ => .digest
  | .advance .. => .advance
  | .verify r => .verify r.lo r.hi r.bits
  | .raw i c _ => .raw i c
  | .iter i _ => .iter i

variable {w s u v t : Words} {n : Nat} {a b : Action}
  {rs ss : ByteArray} {pre mid post actions : List Action}

private theorem observation {valid : Bool} {z expected x : Words}
    (h : (do guard (valid && z == expected); pure z : Option Words) = some x) :
    z = expected := by
  simp only [guard,Bool.and_eq_true,beq_iff_eq] at h
  split at h
  · rename_i ok; exact ok.2
  contradiction

private theorem forced {x y : Words}
    (h : transition w n s a = some x) (k : transition w n s b = some y)
    (same : command a = command b) : a = b := by
  cases a <;> cases b <;> simp only [command] at same <;> try contradiction
  · cases same
    simp only [transition,guard,Bool.and_eq_true,beq_iff_eq] at h k
    split at h <;> try contradiction
    split at k <;> try contradiction
    rename_i a b
    rw [← a.1.1,← b.1.1]
  · simp only [transition,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq] at h k
    rw [← h.1.1,← k.1.1]
  · simp only [transition,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq] at h k
    rw [← h.1.1.1,← k.1.1.1,← h.1.2,← k.1.2]
  · rename_i r q
    cases r; cases q
    simp only [Command.verify.injEq] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    simp only [transition,guard,Bool.and_eq_true,beq_iff_eq] at h k
    split at h <;> try contradiction
    split at k <;> try contradiction
    rename_i a b
    rw [List.ofFn_inj.mp (a.1.1.trans b.1.1.symm),
      List.ofFn_inj.mp (a.1.2.symm.trans b.1.2)]
  · cases same
    exact congrArg (Action.raw _ _) ((observation h).trans (observation k).symm)
  · cases same
    exact congrArg (Action.iter _) ((observation h).trans (observation k).symm)

/-- Determinism of observations, including repeated commands at one counter.
It is enough to compare the input commands and identify the entering state. -/
theorem unique_run {xs ys : List Action}
    (h : TranscriptSteps.run w n s xs = some u)
    (k : TranscriptSteps.run w n s ys = some v)
    (same : xs.map command = ys.map command) : xs = ys ∧ u = v := by
  induction xs generalizing n s ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,Option.some.inj (h.symm.trans k)⟩
    | cons => contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons b ys =>
      rw [TranscriptSteps.run,Option.bind_eq_bind,Option.bind_eq_some_iff] at h k
      obtain ⟨p,h,tail⟩ := h
      obtain ⟨q,k,rest⟩ := k
      obtain ⟨eq,commands⟩ := List.cons.inj same
      cases forced h k eq
      cases Option.some.inj (h.symm.trans k)
      obtain ⟨rfl,rfl⟩ := ih tail rest commands
      exact ⟨rfl,rfl⟩

private theorem appBytes (x y : Words) : bytesOf (x ++ y) = bytesOf x ++ bytesOf y :=
  List.flatMap_append

/-- Recover both physical byte ranges, the state at the cut and the exact
continuation. A shared read count never collapses distinct step records. -/
theorem segment (ok : TranscriptSteps.check w rs ss = some (pre ++ (mid ++ post),t)) :
    let i := reads pre
    let rc := bytesOf (pre.flatMap Action.read)
    let sc := bytesOf (steps 0 pre)
    let rv := bytesOf (mid.flatMap Action.read)
    let sv := bytesOf (steps i mid)
    ((ArchiveReader.bytes rs).drop rc.length).take rv.length = rv ∧
    ((ArchiveReader.bytes ss).drop sc.length).take sv.length = sv ∧
    ∃ x y, TranscriptSteps.run w 0 [] pre = some x ∧ TranscriptSteps.run w i x mid = some y ∧
      TranscriptSteps.run w (i + reads mid) y post = some t := by
  obtain ⟨_,_,r,q,z,_⟩ := TranscriptSteps.evidence ok
  obtain ⟨x,l,b⟩ := TranscriptSteps.cut z
  rw [Nat.zero_add] at b
  obtain ⟨y,h,c⟩ := TranscriptSteps.cut b
  dsimp only
  refine ⟨?_,?_,x,y,l,h,c⟩
  · rw [r,List.flatMap_append,List.flatMap_append,appBytes,appBytes,List.drop_left,List.take_left]
  · rw [q,TranscriptSteps.steps_split,Nat.zero_add,TranscriptSteps.steps_split,
      appBytes,appBytes,List.drop_left,List.take_left]

theorem replay_reset {r : FinalizeRead.Row}
    (ok : TranscriptSteps.check w rs ss = some (pre ++ .verify r :: post,t))
    (reset : initial w (reads pre) = some s) :
    List.ofFn r.seed = s ∧
    ∀ old, TranscriptSteps.run w (reads pre) old (.verify r :: post) = some t := by
  obtain ⟨_,_,z⟩ := TranscriptSteps.cut (TranscriptSteps.evidence ok).2.2.2.2.1
  rw [Nat.zero_add] at z
  refine ⟨?_,?_⟩
  · obtain ⟨_,_,h,_⟩ := TranscriptSteps.checked_work ok
    rw [reset] at h
    exact h
  · intro old
    rw [TranscriptSteps.run,transition,reset] at z ⊢
    exact z

theorem replay_no_reset {r : FinalizeRead.Row}
    (ok : TranscriptSteps.check w rs ss = some (pre ++ .verify r :: post,t))
    (no : initial w (reads pre) = none) :
    TranscriptSteps.run w 0 [] pre = some (List.ofFn r.seed) ∧
    ∀ old, TranscriptSteps.run w (reads pre) old (.verify r :: post) = some t ↔
      old = List.ofFn r.seed := by
  obtain ⟨_,p,h,_⟩ := TranscriptSteps.checked_work ok
  simp only [no,Option.getD_none] at h
  rw [h]
  refine ⟨p,fun old => ⟨?_,?_⟩⟩
  · intro z
    rw [TranscriptSteps.run,Option.bind_eq_bind,Option.bind_eq_some_iff] at z
    obtain ⟨_,y,_⟩ := z
    simp only [transition,no,Option.getD_none,guard,Bool.and_eq_true,beq_iff_eq] at y
    split at y
    · rename_i cond
      exact cond.1.1.symm.trans h
    contradiction
  · intro eq
    obtain ⟨_,q,z⟩ := TranscriptSteps.cut (TranscriptSteps.evidence ok).2.2.2.2.1
    cases Option.some.inj (q.symm.trans p)
    rwa [Nat.zero_add,← eq] at z

/-! Public LE32 slices and small measured windows. The remaining source
words are reused from the previously registered lookup records. -/

def anchor154 : Words := [69948,6839200,286441208,315036600,2932663661,1823281550,2806434999,2821196873]
def work154 : FinalizeRead.Row := ⟨![470448665,3224013693,3797310251,3566577314,4046189114,42938541,3462647945,3950522853],73233,0,17,
    ![28330,3200283550,3163054948,4014965191,2307442484,2237985421,1940817312,558547162]⟩
def tail154 : Words := [2406398566,2768080320,899273609,3348055548,3227949224,1138982860,437938606,384067730]
/-- Archive [181055,181103). -/
def payload154 : Words := [
    532146538,1836677778,1763699148,1604542101,1566605099,504239838,1783848346,1154121110,
    1683575248,58393791,1394765514,477524876,1814406093,745180935,1969782242,1943857099,
    192678279,297358614,964425109,1727372286,1734563792,1257182654,531914012,1197718732,
    1895082603,1861755874,480157006,996771641,1924893601,224784108,773528563,1305068750,
    446378062,66287389,66755820,1356979372,1257280283,1882645445,507312198,1805383638,
    922328110,1283314715,504729824,1853235617,162014740,631402087,19830575,994308862]

/-- Archive [186532,187108). -/
def payload160 : Words := [
    882601880,289381663,1277086419,1297332501,978530537,1213352512,709287579,410536532,
    592859814,1290247895,220976718,848407595,1717108097,1735037189,353612906,1447046981,
    1720897118,633619778,55456925,1389540571,846012700,536867348,1308046163,59721567,
    449304663,1416230796,608854618,1675520850,1791943722,1864715485,354059296,1804952320,
    128544476,648287281,1093077812,1139160734,1242427399,1055693941,133792454,1139611519,
    933480934,250610141,1102293997,1667303687,26872927,553843283,1186935708,1263385439,
    137814701,864371834,1618646514,427388221,456938146,1326564809,109616003,334247407,
    338197790,1512450728,83342449,244878964,554090179,1411737258,904629557,468686118,
    985096405,934286439,416578484,1389836901,1698934096,395083142,21284129,1511483095,
    268435454,0,0,0,0,0,268435454,0,
    0,0,0,0,268435454,0,0,0,
    0,0,268435454,0,0,0,0,0,
    182098937,1207457646,665160199,461321242,1048168856,1564526970,1994582458,407555075,
    1117885790,726512519,1729690787,1186852073,278452327,996565528,1294567817,1852052732,
    697169207,1465908451,774707251,1160950429,645728811,1259086510,1435952981,838109505,
    1426006764,208167297,1299151842,140009249,638597855,1962738913,317858377,206967481,
    686048799,1776142653,799525122,981821787,461783796,922489990,1979720853,1899564763,
    1157752410,1572603719,1839815785,389500353,554687310,144072494,1090420594,1279866911,
    1218276046,649541130,1383799669,618703338,202636199,535085785,1669965010,1422264762,
    187399125,1048260875,1736217304,357835023,1733138842,234576276,1917382619,1814109775,
    1723221449,1263802406,572558776,1696976911,1578733923,966095110,1648053265,943187308,
    268435454,0,0,0,0,0,268435454,0,
    0,0,0,0,268435454,0,0,0,
    0,0,268435454,0,0,0,0,0,
    397166374,337449640,1648274003,230784292,207289930,897813285,1488172273,823735813,
    1548102245,997976436,24550997,459489017,1890349822,8833245,1777125454,1812030798,
    1678351192,1625465070,1156160759,2007013544,1811843753,1693049681,1812226631,1467238808,
    1850561213,850812679,755682080,1507431169,1416092345,881067096,1693051322,1348380214,
    1608521835,1050706407,1434949993,656968296,752885144,274980941,1064751179,1697063760,
    786775495,571647668,576764825,846899797,1968465362,711300491,1534868607,655695787,
    1338142863,778815196,1371656885,1419259121,1377566875,764445226,867283614,269128337,
    1405966458,311298717,955362482,815639783,1145735690,1986864419,1509990786,1016858290,
    1948043081,220527226,153980626,676795789,81437475,1651896782,909567692,1337565591,
    127926317,1167094534,1381854454,668896510,1110118619,1575526004,127926317,1167094534,
    1381854454,668896510,1110118619,1575526004,127926317,1167094534,1381854454,668896510,
    1110118619,1575526004,127926317,1167094534,1381854454,668896510,1110118619,1575526004,
    1646239753,623939190,1261247734,913051598,975097012,1805223049,161072276,556301083,
    254769998,1134986524,60151054,357325510,630520303,1023615532,1150635721,273858468,
    319473502,319484736,1125836474,1172371942,1420447327,1646641125,792230401,1525740848,
    245783621,1360882362,849989941,21895957,130635727,338300598,407556300,227103081,
    1470905754,371600884,1981633867,1902850117,1534488188,311869534,384099281,1089233575,
    325674389,423597034,1714943383,462155508,1662708934,1530418564,1396169300,663174059,
    1226146794,1263023246,203463207,487325658,1247881247,297045543,1208327548,557090470,
    1576910074,1681173547,1621778994,86417203,1756541999,1331573744,1673240815,1264430621,
    1805464128,18465901,1777499664,1611652885,712406803,868971039,483045903,248905258,
    1765406474,193602900,953601060,1371033586,1915245345,425366992,1765406474,193602900,
    953601060,1371033586,1915245345,425366992,1765406474,193602900,953601060,1371033586,
    1915245345,425366992,1765406474,193602900,953601060,1371033586,1915245345,425366992,
    1521579872,668392954,1712294181,1872922570,1157338826,1157402949,1452463262,486435196,
    1478827104,475531341,234851173,907028503,261868050,1245716728,64389780,809941089,
    191118965,440859897,443706155,880794410,392969537,290231462,1151736302,1721141443,
    931811158,1868170480,804683083,926526656,1721340695,175089842,1132537368,1111000964,
    1279806201,1328739017,498898811,1255796330,1070372798,1719220062,90186130,609388650,
    613939461,384973121,1527028032,649719989,1106339931,1546940533,1667593836,662564893,
    1268210634,1552628415,1735194252,1567676737,1311788894,450428247,1757852807,601939259,
    1504988251,1545067965,1017971616,428813188,1451064806,1132221526,1923068025,1831682770,
    1504341066,200055133,10109095,701381450,748179574,747355598,750375951,667497949,
    394586919,608498272,132052986,1761370249,1077718662,552504571,394586919,608498272,
    132052986,1761370249,1077718662,552504571,394586919,608498272,132052986,1761370249,
    1077718662,552504571,394586919,608498272,132052986,1761370249,1077718662,552504571,
    768820258,700963027,408754315,1504295052,1223473465,1616992900,943144844,42076373,
    1218486257,1600906281,338245472,1227800474,915803736,1401575304,1703070974,661422553,
    1398942659,1558578309,1717338451,1670858716,406538399,1597762687,725770386,1268960856,
    198878272,486488123,191915691,532633016,481282150,1106531398,336228352,1996070159,
    828597298,159965669,83886578,1573568727,1785868548,623701500,1496338018,1185385390,
    871562612,180865490,217233036,1782451544,772364903,1951907746,286184187,1849536043,
    1948471942,762252655,1789614602,1437800426,636987129,1334927362,1777830858,60230330,
    341642217,1485778429,1218974975,188877677,1774115079,542631418,1829496847,692981041,
    1904964130,765611632,518205707,1139776253,1448527345,1134766328,1372518662,465909879,
    41467912,943345778,1324825405,881595238,1290583828,97775113,41467912,943345778,
    1324825405,881595238,1290583828,97775113,41467912,943345778,1324825405,881595238,
    1290583828,97775113,41467912,943345778,1324825405,881595238,1290583828,97775113]

def block160 : Words := [1095236287,2917407278,1482034057,774041459,1973281616,1207110078,1455942989,1028359941]
def block161 : Words := [2329753079,3522247787,3428786030,3064429530,831622484,581812841,37216926,969852336]
def block162 : Words := [2092800744,1380867435,4149780778,1645738818,3987405442,1310511481,3700425869,2393382375]
def block163 : Words := [3020965640,1000758009,294091769,4235685411,3984595778,2500906475,1214887794,749528713]
/-- Archive [187108,187132). -/
def payload164 : Words := [
    1581198258,1421723654,1152885558,1746757893,1029861214,1399500336,1855190289,1881918415,
    1374510937,1035552321,1517225305,1890782218,855443838,1513648256,226437585,1093925720,
    1331172801,61431015,1936676771,438060376,830630035,1826497347,2008957170,1555191151]

def viewA : Words := [3190335778,1381027025,3051675301,918472370,1353291222,1659506478,2360402083,330152726]
/-- Archive [187132,187156). -/
def payload164b : Words := [
    1345817157,384965740,1676367644,492668916,1401326176,235832744,829993287,682728842,
    1948475365,400818904,1817548582,1107760377,776704953,1499781972,333928444,853916178,
    833053446,763725919,1328656988,375124321,455097795,343460269,915742625,102718416]

def viewB : Words := [3057363408,1352145517,2160682909,3654263140,4176112464,4115824928,1642999659,2143715918]
def anchor303 : Words := [319259,589356665,3557189054,2681127562,4028943699,2880525069,4242727409,1153565895]
def work303 : FinalizeRead.Row := ⟨![923478507,222046619,3863759572,2881598374,3920338699,280995638,2301255478,3162235667],140349,0,18,
    ![342,3790481816,2755292194,566690760,1627146569,1383839837,3379767018,2069414221]⟩
def tail303 : Words := [605090964,3800086813,1425606782,613401847,127064560,2508213823,3727586296,3925470378]
/-- Archive [346996,347020). -/
def payload303 : Words := [
    277330823,1699650962,1145034400,1307488378,1924665425,1608136457,993177944,718952622,
    674282222,1824358229,1452986542,756069464,768950880,822106993,1961807777,424077563,
    44574421,267387865,276532378,867358667,1868599747,567892501,1733598286,936028771]

def memoryRow : FinalizeRead.Row := ⟨![1314874563,3991346715,944752265,2325580051,1148649888,2084650919,1773418346,2482792563],327954,0,19,
    ![1859,3676717553,2615267524,4039922591,931708766,3131031284,4235569250,452219544]⟩
def memoryBlocks : Words := [
    1859,3676717553,2615267524,4039922591,931708766,3131031284,4235569250,452219544,
    2183385222,1720298441,50180597,3098004575,4086952498,797201721,1096644982,2292131394,
    3804726561,3272407086,3269919874,777683529,444691433,1677514419,1201783729,769014332,
    499935283,1205487410,4156038318,2030418136,1235198215,1416662494,731409813,3555498849,
    1410198235,1816610372,3967168104,1999319548,167295343,3019353728,3907335553,2725613672,
    1039502198,2219519229,2465112721,1363452088,2944111902,1350703884,658146375,2635453133]

def memorySource : HashRead.Source :=
  .memory RecordedChecks.header 1
    ([128] ++ RecordedChecks.initial.tops ++ List.replicate 13 0 ++
      RecordedChecks.initial.memory) ReaderChecks.initial.memory

def pair (r : FinalizeRead.Row) (next : Words) : List Action :=
  [.verify r,.raw 0 2 (List.ofFn r.output),.raw 1 2 next]

def unified := pair RecordedChecks.row (List.ofFn RecordedChecks.last)
def delegated := pair ReaderChecks.row (List.ofFn ReaderChecks.last)

def before157 : List Action := .commit anchor154 payload154 :: pair work154 tail154
def before306 : List Action := .commit anchor303 payload303 :: pair work303 tail303

/-- The four copied blocks follow the evaluation commitment. Two further
commitments and two views share counter 164, in physical order. -/
def continuation : List Action :=
  [.commit (List.ofFn ReaderChecks.last) payload160,
   .raw 0 4 block160,.raw 1 4 block161,.raw 2 4 block162,.raw 3 4 block163,
   .commit block163 payload164,.digest viewA,.commit viewA payload164b,.digest viewB]

def iterator : List Action := (List.range 43).map fun i =>
  .iter (BitVec.ofNat 32 (i%8)) ((memoryBlocks.drop (8*(i/8))).take 8)

def lastMemory := memoryBlocks.drop 40
def memory : List Action := .verify memoryRow :: iterator
def boundary157 := before157 ++ (delegated ++ continuation)
def boundary306 := before306 ++ memory

theorem memory_seed :
    List.ofFn memorySource.seed.get = List.ofFn memoryRow.seed ∧
    memorySource.message.length = 400 ∧ memoryRow.nonce = 327954 ∧
    memoryRow.bits.toNat = memorySource.width := by decide +kernel

theorem carry154 :
    TranscriptSteps.run [] 154 anchor154 before157 = some tail154 := by decide +kernel
theorem carry303 :
    TranscriptSteps.run [] 303 anchor303 before306 = some tail303 := by decide +kernel

theorem chained :
    TranscriptSteps.run [] 160 (List.ofFn ReaderChecks.last) continuation = some viewB := by
  decide +kernel

theorem iterated :
    TranscriptSteps.run [] 307 (List.ofFn memoryRow.output) iterator = some lastMemory := by
  decide +kernel

/-- The delegated advance and the next work call have no intervening
commit. Raw block zero repeats the advanced state. Block one is also the
verification seed at 206. The nonce is at archive words [207400,207402). -/
def anchor204 : Words :=
  [1037817119,3199311701,2114216446,1979052736,3973737823,1822271598,3101380662,3061529119]
def advanced : Words :=
  [4291089047,1451165483,1295931471,2136394477,3517868047,2476583020,2239931521,1930730790]
def work206 : FinalizeRead.Row :=
  ⟨![1775286014,2753916313,1280737233,2816112631,1649270671,4208866592,3678324997,615117310],
   624,0,10,![3125213,4196969029,4007932737,289681625,255029537,2642253483,44958346,3103439189]⟩
def prefix206 : List Action :=
  [.advance anchor204 advanced,.raw 0 2 advanced,.raw 1 2 (List.ofFn work206.seed)]
def boundary206 := prefix206 ++ [.verify work206,.raw 0 1 (List.ofFn work206.output)]

theorem advance204 :
    TranscriptSteps.run [] 204 anchor204 boundary206 = some (List.ofFn work206.output) ∧
    advanced = digestOf anchor204 ∧ List.ofFn work206.seed = digestOf advanced ∧
    transition [] 206 advanced (.verify work206) = none ∧
    transition [] 204 anchor204 (.raw 0 2 advanced) = none := by decide +kernel

/-- Compare the individual source limbs before deriving the seeds. Both lookups reuse the header, and the
memory source reuses their memory caps. -/
def slice (xs : Words) (start size : Nat) := (xs.drop start).take size

def sources (xs : Words) : Bool := decide (
  xs.take 271 = RecordedChecks.header ∧
  slice xs 271 2 = RecordedChecks.initial.tops ∧
  slice xs 273 128 = RecordedChecks.initial.setup ∧
  slice xs 401 128 = RecordedChecks.initial.memory ∧
  slice xs 529 128 = RecordedChecks.initial.witness ∧
  slice xs 186146 128 = ReaderChecks.initial.setup ∧
  slice xs 186274 128 = ReaderChecks.initial.memory ∧
  slice xs 186402 128 = ReaderChecks.initial.witness)

def messages (xs : Words) : Bool := decide (
  xs.length = 351541 ∧
  slice xs 657 2 = [RecordedChecks.row.lo,RecordedChecks.row.hi] ∧
  slice xs 181055 50 = payload154 ++ [work154.lo,work154.hi] ∧
  slice xs 186530 2 = [ReaderChecks.row.lo,ReaderChecks.row.hi] ∧
  slice xs 186532 576 = payload160 ∧
  slice xs 187108 24 = payload164 ∧ slice xs 187132 24 = payload164b ∧
  slice xs 207400 2 = [work206.lo,work206.hi] ∧
  slice xs 346996 26 = payload303 ++ [work303.lo,work303.hi] ∧
  slice xs (xs.length-66) 2 = [memoryRow.lo,memoryRow.hi])

theorem origins (h : sources w = true) :
    ArchiveReader.source w "unified" = some RecordedChecks.src ∧
    ArchiveReader.source w "blake" = some ReaderChecks.src ∧
    ArchiveReader.source w "memory" = some memorySource := by
  unfold sources slice at h
  obtain ⟨a,b,c,d,e,f,g,j⟩ := of_decide_eq_true h
  simp only [ArchiveReader.source,a,b,c,d,e,f,g,j]
  exact ⟨rfl,rfl,rfl⟩

theorem resets (h : sources w = true) :
    initial w 0 = some (List.ofFn RecordedChecks.row.seed) ∧
    initial w 157 = some (List.ofFn ReaderChecks.row.seed) ∧
    initial w 306 = some (List.ofFn memoryRow.seed) := by
  obtain ⟨a,b,c⟩ := origins h
  have ua : List.ofFn RecordedChecks.src.seed.get = List.ofFn RecordedChecks.row.seed :=
    congrArg List.ofFn RecordedChecks.packet_log.launch.seed.symm
  have ub : List.ofFn ReaderChecks.src.seed.get = List.ofFn ReaderChecks.row.seed :=
    congrArg List.ofFn ReaderChecks.checked.launch.seed.symm
  simp only [initial,Option.bind_eq_bind,Option.bind_some,a,b,c,ua,ub,memory_seed.1,pure]
  exact ⟨trivial,trivial,trivial⟩

theorem start_pair (x : ReaderChecks.Registration) {old : Words}
    (bound : initial w n = some (List.ofFn x.row.seed)) :
    TranscriptSteps.run w n old (pair x.row (List.ofFn x.last)) = some (List.ofFn x.last) := by
  obtain ⟨_,_,v,pass,_,_,_,_,_⟩ := RepeatReads.finished x.success
  have ver : transition w n old (.verify x.row) = some (List.ofFn x.row.output) := by
    have hash : digestOf (List.ofFn x.row.seed ++ [x.row.lo,x.row.hi]) =
        List.ofFn x.row.output := by
      have key : x.row.seed = x.job.src.seed.get := v.args.seed
      rw [key]
      exact congrArg List.ofFn v.fields.2.2.2.2.symm
    simp only [transition,bound,Option.getD_some,guard,Bool.and_eq_true,beq_iff_eq,
      pass,hash,and_self,ite_true]
    rfl
  have h : x.row.sample? x.job = some x.draw := (VerifierReads.sample_iff.mp x.sample).2
  have last : digestOf (List.ofFn x.row.output) = List.ofFn x.last := by
    rw [FinalizeRead.Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq,x.lookup] at h
    change _ = List.ofFn x.draw.last
    rw [← h.2,← FinalizeRead.post_words x.row]
    rfl
  have second : transition w (n+1+1) (List.ofFn x.row.output) (.raw 1 2 (List.ofFn x.last))
      = some (List.ofFn x.last) := by
    simp only [transition,guard,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      show (1 : Word).toNat < (2 : Word).toNat by decide,
      ite_eq_right (by decide : (1 : Word) ≠ 0),last,and_self,ite_true]
    rfl
  have first : transition w (n+1) (List.ofFn x.row.output) (.raw 0 2 (List.ofFn x.row.output))
      = some (List.ofFn x.row.output) := by
    simp only [transition,guard,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      show (0 : Word).toNat < (2 : Word).toNat by decide,ite_true,and_self]
    rfl
  simp only [pair,TranscriptSteps.run,Action.inc,ver,first,second,Option.bind_eq_bind,Option.bind_some]

theorem pair_words (x : ReaderChecks.Registration) :
    (pair x.row (List.ofFn x.last)).flatMap Action.read = x.window := by
  have h : x.row.sample? x.job = some x.draw := (VerifierReads.sample_iff.mp x.sample).2
  have both : x.padded = List.ofFn x.row.output ++ List.ofFn x.last := by
    rw [FinalizeRead.Row.sample?,Option.ite_none_right_eq_some,Option.some.injEq,x.lookup] at h
    change x.draw.padded = List.ofFn x.row.output ++ List.ofFn x.draw.last
    rw [← h.2,← FinalizeRead.post_words x.row]
    rfl
  rw [x.bytes,both]
  simp only [pair,List.flatMap_cons,List.flatMap_nil,List.append_nil,Action.read,
    VerifierReads.raw,show List.range 2 = [0,1] by rfl,
    Nat.mul_zero,Nat.mul_one,List.drop_zero,List.take_left' List.length_ofFn,
    List.drop_left' List.length_ofFn,List.take_of_length_le (List.length_ofFn.le),
    List.cons_append,List.append_assoc]
  rfl

private theorem join_runs (l : TranscriptSteps.run w n s pre = some u)
    (r : TranscriptSteps.run w (n + reads pre) u post = some t) :
    TranscriptSteps.run w n s (pre ++ post) = some t := by
  induction pre generalizing n s with
  | nil =>
    cases Option.some.inj l
    simpa [reads] using r
  | cons x xs ih =>
    rw [TranscriptSteps.run,Option.bind_eq_bind,Option.bind_eq_some_iff] at l
    obtain ⟨z,k,p⟩ := l
    rw [List.cons_append,TranscriptSteps.run,k]
    exact ih p (by simpa [reads,Nat.add_assoc] using r)

private theorem between (h : ∀ i, n ≤ i → i < n + reads mid →
    i ≠ 0 ∧ i ≠ 157 ∧ i ≠ 306) :
    TranscriptSteps.run w n s mid = TranscriptSteps.run [] n s mid := by
  induction mid generalizing n s with
  | nil => rfl
  | cons x xs ih =>
    have same : transition w n s x = transition [] n s x := by
      cases x <;> try rfl
      obtain ⟨a,b,c⟩ := h n le_rfl (by simp [reads,Action.inc])
      have eq : initial w n = initial [] n := by
        unfold initial
        split <;> first | rfl | contradiction
      simp only [transition,eq]
    rw [TranscriptSteps.run,TranscriptSteps.run,same]
    cases transition [] n s x with
    | none => rfl
    | some z =>
      refine ih (s := z) (n := n+x.inc) ?_
      intro i lo hi
      apply h i (by omega)
      simp only [reads,List.map_cons,List.sum_cons,Nat.add_assoc] at hi ⊢
      exact hi

theorem run_unified (h : sources w = true) (old : Words) :
    TranscriptSteps.run w 0 old unified = some (List.ofFn RecordedChecks.last) :=
  start_pair ReaderChecks.primary (resets h).1

theorem run_delegated (h : sources w = true) (old : Words) :
    TranscriptSteps.run w 157 old delegated = some (List.ofFn ReaderChecks.last) :=
  start_pair ReaderChecks.secondary (resets h).2.1

theorem run_memory (h : sources w = true) (old : Words) :
    TranscriptSteps.run w 306 old memory = some lastMemory := by
  have v : transition w 306 old (.verify memoryRow) = some (List.ofFn memoryRow.output) := by
    simp only [transition,(resets h).2.2,Option.getD_some]
    decide +kernel
  rw [memory,TranscriptSteps.run,v,Option.bind_eq_bind,Option.bind_some]
  exact (between (w := w) (s := List.ofFn memoryRow.output) (n := 307) (mid := iterator)
    (by intro i lo _; omega)).trans iterated

theorem run157 (h : sources w = true) :
    TranscriptSteps.run w 154 anchor154 boundary157 = some viewB := by
  have a : TranscriptSteps.run w 154 anchor154 before157 = some tail154 := by
    rw [between (by intro i lo hi; change i < 157 at hi; omega)]
    exact carry154
  refine join_runs a (join_runs (run_delegated h tail154) ?_)
  change TranscriptSteps.run w 160 _ continuation = _
  rw [between (by intro i lo hi; change i < 164 at hi; omega)]
  exact chained

theorem run306 (h : sources w = true) :
    TranscriptSteps.run w 303 anchor303 boundary306 = some lastMemory := by
  have a : TranscriptSteps.run w 303 anchor303 before306 = some tail303 := by
    rw [between (by intro i lo hi; change i < 306 at hi; omega)]
    exact carry303
  exact join_runs a (run_memory h tail303)

open RetainedEpilogue RetainedEpilogue.Unified in
theorem delegated_reader (t : NC4.Sidecar.Setup.Cache) :
    NC4.Sidecar.Walk t (Delegation.starts Blake.hashes RecordedChecks.header NC4.Sidecar.Plan.done)
      ((ReaderChecks.sectionWords ++ payload160).map NC4.Sidecar.Event.explicit)
      (ReaderChecks.batch payload160) :=
  ReaderChecks.starts t payload160 (by decide +kernel) (by decide +kernel)

theorem run206 :
    TranscriptSteps.run w 204 anchor204 boundary206 = some (List.ofFn work206.output) := by
  rw [between (by intro i lo hi; change i < 208 at hi; omega)]
  exact advance204.1

open RetainedEpilogue.Unified in
private theorem chain_of_get (d : Seed) (msg : Words) :
    Blake.hashes.chain ⟨(List.ofFn d.get).toArray⟩ msg = Blake.hashes.chain d msg := by
  have e : (⟨(List.ofFn d.get).toArray⟩ : Seed).get = d.get := by
    funext j
    simp only [Seed.get,List.getElem?_toArray,List.getElem?_ofFn,dite_eq_left j.isLt,
      Option.getD_some]
  simp only [Blake.hashes,e]

/-- The raw copy at index zero exposes
the exact state produced by the preceding commitment. -/
theorem commit_raw {seed msg value : Words} {count : Word}
    (ok : TranscriptSteps.run w n s (.commit seed msg :: .raw 0 count value :: post) = some t) :
    s = seed ∧ value = List.ofFn (Blake.hashes.chain ⟨seed.toArray⟩ msg).get ∧
    TranscriptSteps.run w (n+1) value post = some t := by
  rw [TranscriptSteps.run,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨x,p,z⟩ := ok
  rw [TranscriptSteps.run,Option.bind_eq_bind,Option.bind_eq_some_iff] at z
  obtain ⟨y,v,q⟩ := z
  simp only [transition,guard,Bool.and_eq_true,beq_iff_eq,ite_true] at p v
  split at p <;> try contradiction
  split at v <;> try contradiction
  rename_i hp hv
  cases Option.some.inj p
  cases Option.some.inj v
  rw [← hp.1.1]
  exact ⟨rfl,hv.2,q⟩

/-- The first block is the native Batch.nextSeed of the *actual* delegated
evaluations. Its chaining input comes from the registered lookup. -/
theorem next_seed :
    block160 = List.ofFn ((ReaderChecks.batch payload160).nextSeed
      Blake.hashes RecordedChecks.header).get := by
  have z := (commit_raw (post := continuation.drop 2) (seed := List.ofFn ReaderChecks.last)
    (msg := payload160) (value := block160) (count := 4) chained).2.1
  rw [ReaderChecks.delegated_words.2.2.2.2.2.2,chain_of_get] at z
  exact z

open RetainedEpilogue.Unified in
theorem memory_words :
    (memoryBlocks.drop 1 |>.take 42).map reduceRaw = externalWords RecordedChecks.header ∧
    memoryBlocks.take 8 = List.ofFn memoryRow.output ∧ memoryBlocks.length = 48 ∧
    lastMemory.length = 8 := by decide +kernel

/-- Local repetition preserves the state. This says nothing about
inserting an extra record into a shaped pair of files. -/
theorem repeated :
    TranscriptSteps.run [] 164 viewA [.digest viewA,.digest viewA] = some viewA ∧
    TranscriptSteps.run [] 160 block160 [.raw 0 4 block160,.raw 1 4 block161] = some block161 ∧
    TranscriptSteps.run [] 307 (List.ofFn memoryRow.output) (iterator.take 8) =
      some (List.ofFn memoryRow.output) ∧
    transition [] 315 (List.ofFn memoryRow.output) (.iter 0 ((memoryBlocks.drop 8).take 8)) =
      some ((memoryBlocks.drop 8).take 8) := by decide +kernel

theorem no_reset :
    initial w 154 = none ∧ initial w 303 = none ∧
    transition w 154 (List.ofFn work154.seed) (.verify work154) = some (List.ofFn work154.output) ∧
    transition w 303 (List.ofFn work303.seed) (.verify work303) = some (List.ofFn work303.output) ∧
    transition w 154 anchor154 (.verify work154) = none ∧
    transition w 303 anchor303 (.verify work303) = none := by
  change initial [] 154 = none ∧ initial [] 303 = none ∧
    transition [] 154 (List.ofFn work154.seed) (.verify work154) = some (List.ofFn work154.output) ∧
    transition [] 303 (List.ofFn work303.seed) (.verify work303) = some (List.ofFn work303.output) ∧
    transition [] 154 anchor154 (.verify work154) = none ∧
    transition [] 303 anchor303 (.verify work303) = none
  decide +kernel

/-- Old tails are distinct from reset seeds. Shifting either verification
off its reset, reusing an earlier view, or advancing one block too soon
or too late fails the local equations. -/
theorem rejected :
    tail154 ≠ List.ofFn ReaderChecks.row.seed ∧ tail303 ≠ List.ofFn memoryRow.seed ∧
    transition [] 158 tail154 (.verify ReaderChecks.row) = none ∧
    transition [] 305 tail303 (.verify memoryRow) = none ∧
    transition [] 164 viewB (.digest viewA) = none ∧
    transition [] 161 block160 (.raw 1 4 block160) = none ∧
    transition [] 307 (List.ofFn memoryRow.output) (.iter 0 ((memoryBlocks.drop 8).take 8)) = none ∧
    transition [] 315 (List.ofFn memoryRow.output) (.iter 0 (List.ofFn memoryRow.output)) = none := by
  decide +kernel

/-- The interior windows start with measured incoming states. Only
their initial commitment or advance may be used to identify these states. -/
def firstSeed : List Action → Option Words
  | .commit seed _ :: _ | .advance seed _ :: _ => some seed
  | _ => none

def agrees (xs : List Action) (k n ro so : Nat) (s : Words) (ys : List Action) : Bool :=
  let l := xs.take k
  let m := (xs.drop k).take ys.length
  decide (l.length = k ∧ reads l = n ∧
    (bytesOf (l.flatMap Action.read)).length = ro ∧ (bytesOf (steps 0 l)).length = so ∧
    ((k = 0 ∧ s = []) ∨ firstSeed m = some s) ∧ m.map command = ys.map command)

def Found (w : Words) (rs ss : ByteArray) (xs : List Action) (t : Words)
    (k n ro so : Nat) (s : Words) (ys : List Action) (u : Words) : Prop :=
  let rv := bytesOf (ys.flatMap Action.read)
  let sv := bytesOf (steps n ys)
  ((ArchiveReader.bytes rs).drop ro).take rv.length = rv ∧
  ((ArchiveReader.bytes ss).drop so).take sv.length = sv ∧
  ∃ l r, xs = l ++ (ys ++ r) ∧ l.length = k ∧ reads l = n ∧
    (bytesOf (l.flatMap Action.read)).length = ro ∧ (bytesOf (steps 0 l)).length = so ∧
    TranscriptSteps.run w 0 [] l = some s ∧ TranscriptSteps.run w n s ys = some u ∧
    TranscriptSteps.run w (n + reads ys) u r = some t

private theorem first_seed (ok : TranscriptSteps.run w n u mid = some v)
    (h : firstSeed mid = some s) : u = s := by
  cases mid with
  | nil => contradiction
  | cons a xs =>
    cases a <;> try contradiction
    all_goals cases Option.some.inj h
    all_goals rw [TranscriptSteps.run,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    all_goals obtain ⟨_,k,_⟩ := ok
    case advance.refl =>
      simp only [transition,Option.ite_none_right_eq_some,Bool.and_eq_true,beq_iff_eq] at k
      exact k.1.1.1
    simp only [transition,guard,Bool.and_eq_true,beq_iff_eq] at k
    split at k
    · rename_i cond; exact cond.1.1
    contradiction

/-- Extract a local computation from an accepted *pair* of files. Equal
commands force every recorded output in the window, even when several
steps have the same reader index. The suffix continues from that output. -/
theorem extract {k ro so : Nat}
    (ok : TranscriptSteps.check w rs ss = some (actions,t))
    (hit : agrees actions k n ro so s mid = true)
    (localRun : TranscriptSteps.run w n s mid = some u) :
    Found w rs ss actions t k n ro so s mid u := by
  let l := actions.take k
  let m := (actions.drop k).take mid.length
  let r := (actions.drop k).drop mid.length
  have split : actions = l ++ (m ++ r) := by
    dsimp only [l,m,r]
    rw [List.take_append_drop,List.take_append_drop]
  unfold agrees at hit
  obtain ⟨len,counter,rr,st,enter,plan⟩ := of_decide_eq_true hit
  rw [split] at ok
  obtain ⟨rb,sb,x,y,p,z,q⟩ := segment ok
  change reads l = n at counter
  change (bytesOf (l.flatMap Action.read)).length = ro at rr
  change (bytesOf (steps 0 l)).length = so at st
  rw [rr] at rb
  rw [st,counter] at sb
  rw [counter] at z q
  have start : x = s := by
    rcases enter with ⟨h,rfl⟩ | first
    · have empty : l = [] := List.length_eq_zero_iff.mp (len.trans h)
      rw [empty,TranscriptSteps.run] at p
      exact (Option.some.inj p).symm
    exact first_seed z first
  subst x
  obtain ⟨eq,out⟩ := unique_run z localRun plan
  rw [eq] at rb sb split
  rw [eq,out] at q
  exact ⟨rb,sb,l,r,split,len,counter,rr,st,p,localRun,q⟩

/-- Locate the four windows by action number and both file cursors.
The two reset verifications are four actions into their windows. -/
def audit (w : Words) (xs : List Action) : Bool :=
  sources w && messages w && agrees xs 0 0 0 0 [] unified &&
    agrees xs 947 154 7964 93676 anchor154 boundary157 &&
    agrees xs 1711 204 10236 208756 anchor204 boundary206 &&
    agrees xs 1846 303 15708 214652 anchor303 boundary306

def Bound (w : Words) (rs ss : ByteArray) (xs : List Action) (t : Words) : Prop :=
  Found w rs ss xs t 0 0 0 0 [] unified (List.ofFn RecordedChecks.last) ∧
  Found w rs ss xs t 947 154 7964 93676 anchor154 boundary157 viewB ∧
  Found w rs ss xs t 1711 204 10236 208756 anchor204 boundary206 (List.ofFn work206.output) ∧
  Found w rs ss xs t 1846 303 15708 214652 anchor303 boundary306 lastMemory

theorem bind_windows (ok : TranscriptSteps.check w rs ss = some (actions,t))
    (hit : audit w actions = true) : Bound w rs ss actions t := by
  simp only [audit,Bool.and_eq_true] at hit
  obtain ⟨⟨⟨⟨⟨h,_⟩,a⟩,b⟩,d⟩,c⟩ := hit
  exact ⟨extract ok a (run_unified h []),extract ok b (run157 h),
    extract ok d run206,extract ok c (run306 h)⟩

def check (w : Words) (rs ss : ByteArray) : Bool :=
  match TranscriptSteps.check w rs ss with
  | some (xs,_) => audit w xs
  | none => false

theorem sound (ok : check w rs ss = true) :
    sources w = true ∧ messages w = true ∧
    ∃ xs out, TranscriptSteps.check w rs ss = some (xs,out) ∧ Bound w rs ss xs out := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i xs out h
  have hit := bind_windows h ok
  simp only [audit,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1.1.1,ok.1.1.1.1.2,xs,out,h,hit⟩

private theorem sub_bytes {bs rs : List Byte} {i j k : Nat}
    (h : (bs.drop i).take rs.length = rs) (fits : j+k ≤ rs.length) :
    (bs.drop (i+j)).take k = (rs.drop j).take k := by
  conv => rhs; rw [← h]
  rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega),List.drop_drop]

/-- Both physical windows of the paired input give exactly the draws of
the prior CPU registrations, including their padded tails. -/
theorem lookups (ok : check w rs ss = true) :
    VerifierReads.capture RecordedChecks.src 15 RecordedChecks.row
      ((ArchiveReader.bytes rs).take 168) = some ReaderChecks.primary.draw ∧
    VerifierReads.capture ReaderChecks.src 0 ReaderChecks.row
      (((ArchiveReader.bytes rs).drop 8132).take 168) = some ReaderChecks.secondary.draw := by
  obtain ⟨_,_,_,_,_,a,b,_⟩ := sound ok
  have x := a.1
  have y := sub_bytes (j := 168) (k := 168) b.1 (by decide +kernel)
  have p : unified.flatMap Action.read = ReaderChecks.primaryWindow :=
    pair_words ReaderChecks.primary
  have q : ((bytesOf (boundary157.flatMap Action.read)).drop 168).take 168 =
      bytesOf ReaderChecks.secondaryWindow := by
    have eq : delegated.flatMap Action.read = ReaderChecks.secondaryWindow :=
      pair_words ReaderChecks.secondary
    rw [boundary157,List.flatMap_append,List.flatMap_append,eq]
    decide +kernel
  rw [List.drop_zero,p,show (bytesOf ReaderChecks.primaryWindow).length = 168 by decide +kernel] at x
  rw [q] at y
  rw [x,show 8132 = 7964 + 168 by rfl,y]
  exact ReaderChecks.both_captures

/-- Exact cut just before a reset. The prefix has a specific, different
outgoing state. Replaying the actual suffix no longer depends on it. -/
def ResetAt (w : Words) (xs : List Action) (t : Words) (k n ro so : Nat)
    (prev : Words) (row : FinalizeRead.Row) : Prop :=
  initial w n = some (List.ofFn row.seed) ∧ prev ≠ List.ofFn row.seed ∧
  ∃ l r, xs = l ++ (.verify row :: r) ∧ l.length = k ∧ reads l = n ∧
    (bytesOf (l.flatMap Action.read)).length = ro ∧ (bytesOf (steps 0 l)).length = so ∧
    TranscriptSteps.run w 0 [] l = some prev ∧
    ∀ old, TranscriptSteps.run w n old (.verify row :: r) = some t

private theorem reset_cut {k ro so : Nat} {row : FinalizeRead.Row}
    (ok : TranscriptSteps.check w rs ss = some (actions,t))
    (f : Found w rs ss actions t k n ro so s (mid ++ .verify row :: post) u)
    (p : TranscriptSteps.run w n s mid = some v)
    (h : initial w (n + reads mid) = some (List.ofFn row.seed)) (ne : v ≠ List.ofFn row.seed) :
    ResetAt w actions t (k + mid.length) (n + reads mid)
      (ro + (bytesOf (mid.flatMap Action.read)).length)
      (so + (bytesOf (steps n mid)).length) v row := by
  obtain ⟨_,_,l,r,eq,len,count,a,b,z,_⟩ := f
  have idx : reads (l ++ mid) = n + reads mid := by
    rw [← count]
    simp only [reads,List.map_append,List.sum_append]
  rw [List.append_assoc,← List.append_assoc l mid,List.cons_append] at eq
  rw [eq] at ok
  refine ⟨h,ne,l ++ mid,post ++ r,eq,by rw [List.length_append,len],idx,?_,?_,?_,?_⟩
  · rw [List.flatMap_append,appBytes,List.length_append,a]
  · rw [TranscriptSteps.steps_split,Nat.zero_add,count,appBytes,List.length_append,b]
  · exact join_runs z (by rwa [Nat.zero_add,count])
  rw [← idx] at h ⊢
  exact (replay_reset ok h).2

/-- Two resets in one accepted chronology. The second window consumes
the complete suffix, fixing the final state of the 1894-action replay. -/
theorem positions (ok : check w rs ss = true) :
    ∃ xs, TranscriptSteps.check w rs ss = some (xs,lastMemory) ∧
      ResetAt w xs lastMemory 951 157 8132 93912 tail154 ReaderChecks.row ∧
      ResetAt w xs lastMemory 1850 306 15876 214792 tail303 memoryRow := by
  obtain ⟨h,_,xs,out,all,_,a,_,b⟩ := sound ok
  have total := (TranscriptSteps.evidence all).2.1
  unfold TranscriptSteps.shaped at total
  have size := (of_decide_eq_true total).1
  obtain ⟨_,_,l,r,eq,len,_,_,_,_,_,done⟩ := id b
  rw [eq,List.length_append,List.length_append,len,
    show boundary306.length = 48 by decide +kernel] at size
  have empty : r = [] := List.length_eq_zero_iff.mp (by omega)
  rw [empty,TranscriptSteps.run] at done
  cases Option.some.inj done
  have p : TranscriptSteps.run w 154 anchor154 before157 = some tail154 := by
    rw [between (by intro i lo hi; change i < 157 at hi; omega)]
    exact carry154
  have q : TranscriptSteps.run w 303 anchor303 before306 = some tail303 := by
    rw [between (by intro i lo hi; change i < 306 at hi; omega)]
    exact carry303
  refine ⟨xs,all,?_,?_⟩
  · exact reset_cut (mid := before157) (row := ReaderChecks.row)
      (post := delegated.tail ++ continuation) all a p (resets h).2.1 rejected.1
  · exact reset_cut (mid := before306) (row := memoryRow) (post := iterator)
      all b q (resets h).2.2 rejected.2.1

/-- At work action 1714, the only input state that replays the suffix
is the previous raw block. This occurrence has no commitment at 206. -/
theorem inherited206 (ok : check w rs ss = true) :
    ∃ l r, TranscriptSteps.check w rs ss = some (l ++ .verify work206 :: r,lastMemory) ∧
      l.length = 1714 ∧ reads l = 206 ∧ initial w 206 = none ∧
      TranscriptSteps.run w 0 [] l = some (digestOf advanced) ∧
      ∀ old, TranscriptSteps.run w 206 old (.verify work206 :: r) = some lastMemory ↔
        old = digestOf advanced := by
  obtain ⟨_,_,_,_,all,_,_,g,_⟩ := sound ok
  obtain ⟨_,p,_⟩ := positions ok
  cases Option.some.inj (p.symm.trans all)
  obtain ⟨_,_,l,r,eq,len,counter,_⟩ := g
  rw [boundary206,List.append_assoc,← List.append_assoc l prefix206,List.cons_append] at eq
  rw [eq] at all
  have idx : reads (l ++ prefix206) = 206 := by
    rw [show reads (l ++ prefix206) = reads l + reads prefix206 by
      simp only [reads,List.map_append,List.sum_append],counter]
    rfl
  have h := replay_no_reset all (by rw [idx]; rfl)
  rw [idx,advance204.2.2.1] at h
  exact ⟨_,_,all,by rw [List.length_append,len]; rfl,idx,rfl,h⟩

/-- Two distinct views at one reader index. Each commitment uses the
preceding state as chaining value. A digest view never advances it. -/
theorem views164 :
    viewA = List.ofFn (Blake.hashes.chain ⟨block163.toArray⟩ payload164).get ∧
    viewB = List.ofFn (Blake.hashes.chain ⟨viewA.toArray⟩ payload164b).get ∧
    viewA ≠ viewB ∧ reads (continuation.drop 5) = 0 ∧
    (steps 164 (continuation.drop 5)).length = 92 := by decide +kernel

/-- Cross-check the fast LE32 parser by re-encoding every word, so
the offsets used for resets, nonces and commitments refer to one file. -/
def unpackArchive (le : ByteArray) : Option Words := do
  let w ← ArchiveReader.streamWords le
  if ArchiveReader.bytes le = bytesOf w then some w else none

theorem archive_bytes {le : ByteArray} (h : unpackArchive le = some w) :
    ArchiveReader.bytes le = bytesOf w ∧ NC4.Sparse.wordsOf (ArchiveReader.bytes le) = some w := by
  simp only [unpackArchive,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq] at h
  obtain ⟨_,_,e,rfl⟩ := h
  exact ⟨e,by rw [e,NC4.Sparse.words_bytes]⟩

def checkBytes (le rs ss : ByteArray) : Bool :=
  match unpackArchive le with
  | some w => check w rs ss
  | none => false

theorem files {le : ByteArray} (ok : checkBytes le rs ss = true) :
    ∃ w xs, NC4.Sparse.wordsOf (ArchiveReader.bytes le) = some w ∧
      sources w = true ∧ messages w = true ∧
      TranscriptSteps.check w rs ss = some (xs,lastMemory) ∧
      Bound w rs ss xs lastMemory := by
  unfold checkBytes at ok
  split at ok <;> try contradiction
  rename_i w h
  obtain ⟨a,b,xs,out,c,d⟩ := sound ok
  obtain ⟨_,p,_⟩ := positions ok
  cases Option.some.inj (p.symm.trans c)
  exact ⟨w,xs,(archive_bytes h).2,a,b,c,d⟩

/-- Read just the three public files. Use replayWithWorkers for the
independent worker exports as well. -/
def replayFiles (le reader stepsFile : System.FilePath) : IO Bool := do
  return checkBytes (← IO.FS.readBinFile le) (← IO.FS.readBinFile reader) (← IO.FS.readBinFile stepsFile)

/-- Optional join to the two pre-registered worker exports. Neither
worker record is inferred from the historical archive. -/
def withWorkers (w : Words) (rs ss : ByteArray) (f : ReaderChecks.Evidence) : Bool :=
  check w rs ss && ReaderChecks.verify f &&
    decide (f.reader = ArchiveReader.bytes rs ∧ f.evaluations = slice w 186532 576)

theorem workers {f : ReaderChecks.Evidence} (ok : withWorkers w rs ss f = true) :
    check w rs ss = true ∧ f.main = RecordedChecks.expected ∧
    f.delegated = ReaderChecks.delegatedFiles ∧
    ((ArchiveReader.bytes rs).drop 4).take 76 = f.main.verification ∧
    ((ArchiveReader.bytes rs).drop 8136).take 76 = f.delegated.verification ∧
    f.evaluations = payload160 ∧
    block160 = List.ofFn ((ReaderChecks.batch f.evaluations).nextSeed
      Blake.hashes RecordedChecks.header).get := by
  simp only [withWorkers,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h,g⟩,r,fields⟩ := ok
  obtain ⟨a,b,_,p,q,_⟩ := ReaderChecks.files g
  have m := (sound h).2.1
  unfold messages at m
  have eq := fields.trans (of_decide_eq_true m).2.2.2.2.1
  rw [r,List.drop_take,List.take_take,Nat.min_eq_left (by decide)] at p
  rw [r,List.drop_take,List.take_take,Nat.min_eq_left (by decide),List.drop_drop] at q
  exact ⟨h,a,b,p,q,eq,by rw [eq]; exact next_seed⟩

def replayWithWorkers (le reader stepsFile dir : System.FilePath) : IO Bool := do
  let some w := unpackArchive (← IO.FS.readBinFile le) | return false
  return withWorkers w (← IO.FS.readBinFile reader) (← IO.FS.readBinFile stepsFile)
    (← ReaderChecks.load le dir reader)

#print axioms Command
#print axioms command
#print axioms unique_run
#print axioms segment
#print axioms replay_reset
#print axioms replay_no_reset
#print axioms anchor154
#print axioms work154
#print axioms tail154
#print axioms payload154
#print axioms payload160
#print axioms block160
#print axioms block161
#print axioms block162
#print axioms block163
#print axioms payload164
#print axioms viewA
#print axioms payload164b
#print axioms viewB
#print axioms anchor303
#print axioms work303
#print axioms tail303
#print axioms payload303
#print axioms memoryRow
#print axioms memoryBlocks
#print axioms memorySource
#print axioms pair
#print axioms unified
#print axioms delegated
#print axioms before157
#print axioms before306
#print axioms continuation
#print axioms iterator
#print axioms lastMemory
#print axioms memory
#print axioms boundary157
#print axioms boundary306
#print axioms memory_seed
#print axioms carry154
#print axioms carry303
#print axioms chained
#print axioms iterated
#print axioms anchor204
#print axioms advanced
#print axioms work206
#print axioms prefix206
#print axioms boundary206
#print axioms advance204
#print axioms slice
#print axioms sources
#print axioms messages
#print axioms origins
#print axioms resets
#print axioms start_pair
#print axioms pair_words
#print axioms run_unified
#print axioms run_delegated
#print axioms run_memory
#print axioms run157
#print axioms run306
#print axioms delegated_reader
#print axioms run206
#print axioms commit_raw
#print axioms next_seed
#print axioms memory_words
#print axioms repeated
#print axioms no_reset
#print axioms rejected
#print axioms firstSeed
#print axioms agrees
#print axioms Found
#print axioms extract
#print axioms audit
#print axioms Bound
#print axioms bind_windows
#print axioms check
#print axioms sound
#print axioms lookups
#print axioms ResetAt
#print axioms positions
#print axioms inherited206
#print axioms views164
#print axioms unpackArchive
#print axioms archive_bytes
#print axioms checkBytes
#print axioms files
#print axioms replayFiles
#print axioms withWorkers
#print axioms workers
#print axioms replayWithWorkers

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.StepBindings
