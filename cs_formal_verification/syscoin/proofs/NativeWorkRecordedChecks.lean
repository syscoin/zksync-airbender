import NativeWorkCompleteLaunch

/-!
Independent client of the recorded serial Unified lookup. The historical
input is words [0,1619) of fixtures/native/erc20_320.le32. The fresh
serial export is for that input. This proves a completed work call,
not release eligibility, receipt acceptance or a guest execution.

Base cf8e626aeffa349aaa7c2ff97892ec0d55da6e22, R4 at
7f19cd235fa41c2b0e3c1e05fb6630c29415322b, R5 through NativeWorkCompleteLaunch.
For a read-only file comparison after compiling, import this module and run
#eval Ledger.NativeAdaptiveOracle.Blocks.Concrete.RecordedChecks.replayFiles
  "/path/to/erc20_320.le32" "/path/to/round5/records"
The kernel checks the embedded values independently of the file system.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.RecordedChecks
open NativeChain WorkStops.CPU WorkView Bridge.Worker
open Bridge.Worker.RecordedRun
open RetainedEpilogue.Unified (Statement.digest)
open NC4.Sidecar (Word Words)
open NC4.Sparse (Byte bytesOf)
open HashRead (Block)
open ProbePacket (Packet Launch)
open scoped Classical

/-- Archive header [0,271), tops [271,273), three successive 128-word
caps, then the two nonce limbs. No evaluation words enter this search. -/
def archive : Words := [
    2508033701,608633088,652124698,1257786295,3132292868,216097712,2350953088,2673222512,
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
    1894069632,712347751,1039502198,206253308,451846800,1,1,0,
    1,2508033701,608633088,652124698,1257786295,3132292868,216097712,2350953088,
    2673222512,3274982094,3941500153,2194795030,2748721105,1028475414,2100446584,1714094157,
    2514258094,908129747,1296432053,1225176816,2656851179,2255801034,3837251946,3470821819,
    632291205,2403040572,1730177851,1350539364,850096940,2041181045,1667027051,1015345958,
    1247285668,3210923909,2960503766,177231156,3575286993,3080126273,1633561660,1059140416,
    602682521,2059614421,3487558081,133231181,2612567733,3928936690,4283385821,3121846098,
    3074405077,2793978793,3439369602,3954074571,473227997,3863254016,2927941575,3027905934,
    524863769,1545865730,1334123463,432327133,1499382654,2957634339,1967496618,1111529327,
    2356344934,1985094058,354327099,470722248,266799910,554567639,3432302188,1447950497,
    1022360893,959065388,1230418997,437009589,4188413273,2471479556,2589277402,2789403845,
    1615926034,1575459548,815500819,568225494,2025411293,1554109764,148382329,3581189565,
    1907031772,792789429,3931591114,3798000401,993509406,3032818604,2418763517,196094146,
    1906332159,3942314478,642542021,3780015047,3278427341,2968215505,3805232772,2361692467,
    3259197386,229332617,2537595327,3132446486,4077150977,3021540204,1727435508,544440482,
    3491328136,1741913025,41336073,865416959,3116480634,1813619349,170566341,2431509458,
    3939929616,2285379387,1910298281,2349727289,1631098482,4224157140,805205077,3273216900,
    705865194,2571674486,2349158035,2055151916,3192804158,819636400,293296957,2507585886,
    3155480766,2025934379,3930470538,3167996459,992882154,1695740576,1514351330,1338930657,
    560077483,2806916007,3599317109,1591809987,2083088868,2695275325,1419934163,17556093,
    2392220831,3740818303,341757851,4252117185,1876141337,845073038,387555069,3104512892,
    4126298514,1645976592,2408532234,3328497020,3507554980,774547198,3671488776,3985077644,
    2913611526,241140379,2157808012,3008965166,3097801776,662365814,346889629,772610161,
    3580888004,1732597873,4281912570,493467562,1703874513,2565410315,1593650184,2381844177,
    2715607466,3357691708,2982041928,2633981074,3987304292,3324164701,199242593,4186809503,
    3098766841,3154825640,201984820,966755392,1911069764,3816435639,432393786,4255603237,
    3323846223,519535580,1629528353,1321102928,3920219338,1356756226,327427514,3594961889,
    269726932,4112472671,1773242871,2286197214,721944813,3613755603,3291657210,785150622,
    244687394,968820698,2503375142,776554960,1950980939,1923820583,2309424731,2581028218,
    2811235964,4069735601,1983147058,2494947062,3586133391,2937537177,279511098,3927249041,
    216102946,3906912468,592609436,2803376069,84859586,765843872,256454182,748302207,
    1606593314,1818326709,1843290342,1903999524,514445697,4287018221,1936603394,914565885,
    1463814195,1406424213,3555212993,3502743521,3413365774,3377157124,3509673080,3904033857,
    3626877297,1586646719,3620674576,2580090442,1681093386,4223846213,3465370773,4087038719,
    2825381848,2765873093,35565095,2833488041,1085645836,2894107878,4153748330,3214902851,
    4013643332,1867462485,1647435439,4010751981,3214830548,2713212436,2003650531,1500632314,
    2594347094,1820045036,2174753337,3821181003,3787896901,4081038554,318468691,692908845,
    510249849,3785568716,2867791494,1493053834,158577660,1029805565,2908647901,799268396,
    2883808603,1433213449,331037910,2732807004,1702581498,2804908042,1377342909,2050545798,
    3687912146,950027498,3193884304,3446540086,81565573,491684531,3904863767,3986818630,
    611076443,2663546526,1862326486,1534015728,2010607941,3007750775,1138888298,2955229104,
    3528040282,314542485,449862867,4221580918,360854884,3595801262,2122713920,1671705550,
    3662761903,3391720611,4230469525,246029529,231213802,201016618,3945649378,3588963316,
    2890652928,3932070529,39161915,2225994609,2470551094,2585609785,159261913,2945320465,
    97280568,3490977869,3498097602,2076150377,2535390107,1640928750,2084689251,2129573229,
    3926209718,358407407,1628540304,96817812,1622163195,1942203165,3126073422,1479706108,
    1529096344,1766470867,455184500,546094086,3308347991,1691837224,3653435165,1719401076,
    1513271369,3385544273,1248364956,2530611337,3710014055,4242529017,1734977826,1733778371,
    744458420,3652427912,3201785944,2394736939,830907944,2015187869,1162254751,2854926452,
    1057336973,15,0]

def header := archive.take 271
def chunk (i len : Nat) := (archive.drop i).take len

def initial : RetainedEpilogue.Unified.Initial :=
  ⟨chunk 271 2,chunk 273 128,chunk 401 128,chunk 529 128⟩

def src : HashRead.Source := .lookup .unified_reduced_machine initial header

def seed : Block := ![3502485410,81082572,1948388479,3845454698,2771595157,3285111399,3068949458,4087870611]
def output : Block := ![23029400,3709854764,3879350916,3752656002,2537564665,3051602193,1234908059,1807267863]
def last : Block := ![2957984245,2952633603,2107608425,3223044113,1975090560,101932529,3844588171,3898141706]

def padded : Words := [
    23029400,3709854764,3879350916,3752656002,2537564665,3051602193,1234908059,1807267863,
    2957984245,2952633603,2107608425,3223044113,1975090560,101932529,3844588171,3898141706]
def reduced : Words := [
    1696588843,1866084995,1739390081,524298744,1038336272,1234908059,1807267863,944718324,
    939367682,94342504,1209778192,1975090560]

def winning : Packet := ⟨0,15,0,23029400,true⟩
def losers : List Packet := [
    ⟨0,0,0,2181590025,false⟩,
    ⟨0,1,0,4292140622,false⟩,
    ⟨0,2,0,3572240306,false⟩,
    ⟨0,3,0,1892013472,false⟩,
    ⟨0,4,0,3374950425,false⟩,
    ⟨0,5,0,3362222098,false⟩,
    ⟨0,6,0,4242144972,false⟩,
    ⟨0,7,0,1019417540,false⟩,
    ⟨0,8,0,2559476302,false⟩,
    ⟨0,9,0,1078236096,false⟩,
    ⟨0,10,0,664205442,false⟩,
    ⟨0,11,0,3943464752,false⟩,
    ⟨0,12,0,2991928980,false⟩,
    ⟨0,13,0,1707679477,false⟩,
    ⟨0,14,0,2881611181,false⟩]
def packets : List Packet := losers ++ [winning]
def packetBytes := ProbePacket.wire packets
def launch : Launch := ⟨src,seed,5,1⟩
def row : FinalizeRead.Row := ⟨seed,15,0,5,output⟩
def verifyBytes := row.bytes
def pool : Pool := ⟨fun i => (seed i).toFin,1,false,fun _ => 0⟩
def cfg := pool.search (.lookup .unified_reduced_machine) 0

/-- One serial worker. Start occupies index zero, so the issue ticket
for the ith completion is 2*i+1. There are no atomic updates here. -/
def body (i : Nat) (p : Packet) : List RecordedRun.Input :=
  [.issue 0 i p.raw.toNat, .quiet 0 (.complete (2*i+1) p.raw.toNat p.passed)]

def inputs := packets.zipIdx.flatMap fun p => body p.2 p.1
def sched := scheduler inputs

/-- Issue order, worker replay and packet hashing are checked together. -/
theorem accepts_ok : accepts cfg launch [16] packets packetBytes inputs 15 = true := by decide +kernel
theorem draw_ok : FinalizeRead.checkDraw launch row padded reduced last = true := by decide +kernel
theorem verify_ok : FinalizeRead.check launch 15 row = true := by decide +kernel

attribute [local irreducible] RetainedEpilogue.Unified.Blake.hashes
  RetainedEpilogue.Unified.Statement.hash NativeMemoryTrials.space

theorem packet_log : ProbePacket.Checked launch [16] packets := by
  have h := accepts_ok
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (ProbePacket.audit_iff launch [16] packets).mp h.1.1.2

theorem seed_binding : cfg.seed = Statement.digest launch.src.seed :=
  congrArg (fun b : Block => fun i => (b i).toFin) packet_log.launch.seed

theorem worker_ok : accept cfg inputs 15 = true := by
  have h := accepts_ok
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1

theorem winner : FinalizeRead.Winner launch 15 row winning 15 := by
  have v := (packet_log.packets losers winning [] rfl).1
  rw [show ProbePacket.ordinal winning.index losers = 15 by decide +kernel] at v
  exact ⟨(FinalizeRead.check_iff packet_log.launch 15 row).mp verify_ok,v,rfl,rfl⟩

theorem finalized : FinalizeRead.finalize launch [16] 15 verifyBytes = some row :=
  (FinalizeRead.finalize_iff packet_log 15 verifyBytes row).mpr
    ⟨rfl,losers,winning,[],rfl,by
      rw [show ProbePacket.ordinal winning.index losers = 15 by decide +kernel]
      exact winner⟩

theorem finished :
    finish cfg launch [16] packets packetBytes inputs 15 verifyBytes padded reduced last =
      some row := by
  unfold finish
  rw [show (15 : UInt64).toNat = 15 by rfl,ite_eq_left accepts_ok,finalized]
  change (if FinalizeRead.checkDraw launch row padded reduced last then some row else none) = _
  exact ite_eq_left draw_ok

/-- Retain all sixteen issued words, including the fifteen failed attempts. -/
theorem outcomes :
    packets.map Packet.value = List.range 16 ∧
    packets.map Packet.passed = List.replicate 15 false ++ [true] ∧
    onlyIssues inputs = packets.map packetInput ∧
    packetBytes.length = 320 ∧ verifyBytes.length = 76 := by decide +kernel

/-- The serial worker publishes on completion. There is no atomic
update or inter-worker ordering claim. The join sees a completed worker. -/
theorem published :
    ∃ z, Events.boundary cfg sched (feed cfg [] inputs) = some z ∧
      z.history = (inputs.map RecordedRun.Input.event).reverse ++ [.start] ∧
      z.winner = some 15 ∧ (∀ x ∈ z.rows, x.phase = .done) ∧
      Events.demand cfg sched z = .check 15 := by
  obtain ⟨z,past,hist,win,_⟩ := join cfg worker_ok
  obtain ⟨_,pick,done⟩ := Events.join_only cfg sched z 15 win
  exact ⟨z,past,hist,pick,done,win⟩

def k := encode 15
def probes := feed cfg [] inputs
def checkedHistory : Seen Key := (k,Visible.word 23029400) :: probes
def history : Seen Key := (k,(row.project launch).view) :: checkedHistory
def observed : List Events.Event :=
  [.start] ++ inputs.map RecordedRun.Input.event ++ [.verify 15,.digest 23029400,.full 15]

theorem reads :
    Events.next cfg sched probes = some (k,.probe) ∧
    Events.next cfg sched checkedHistory = some (k,.full) ∧
    NativeRead (cfg.seed,k) false .probe (.word 23029400) ∧
    NativeRead (cfg.seed,k) false .full (row.project launch).view := by
  have h := final_reads cfg worker_ok 23029400
  have pass : cfg.pass 23029400 = true := by decide +kernel
  rw [seed_binding]
  exact ⟨h.1,h.2.trans (ite_eq_left pass),winner.checked.native,
    (winner.checked.full winner.agreement.2.2.2).2⟩

private theorem journal_for {J : Type} (c : Config J) {xs : List RecordedRun.Input} {n : Nat}
    (ok : accept c xs n = true) (v : Nat) (y : Nat × NativeSampler.LookupWork.Pair) :
    let h := feed c [] xs
    let j := c.header.key n
    let u := (j,Visible.lookup y) :: (j,Visible.word v) :: h
    (Events.journal c (scheduler xs) u).reverse =
      [.start] ++ xs.map RecordedRun.Input.event ++ [.verify n,.digest v,.full n] := by
  obtain ⟨z,past,hist,win,al⟩ := join c ok
  have turn : scheduler xs (.verify n :: z.history) = .join := by
    simpa [picks] using al (.verify n :: z.history) (by simp)
  simp only [Events.journal,Events.boundary,Events.verified,Option.bind_eq_bind,Option.bind,
    past,win,Events.Demand.finalNonce,pure,Events.Final.recorded,Events.Final.requested,turn,
    ite_true]
  simp [hist]

theorem journal :
    (Events.journal cfg sched history).reverse = observed ∧ observed.length = 36 :=
  ⟨journal_for cfg worker_ok 23029400 (HashRead.lookupValue (row.blocks 1)),by decide +kernel⟩

/-- The following 160 Ext6 evaluations, at word offsets [659,1619). -/
def evaluations : Words := [
    583836858,1270105881,1081821,204231923,896269758,733340721,1876560678,279794028,
    1169984713,1719897239,89085099,1191465991,345475242,613500976,1047581797,1645432500,
    1944604376,1914722195,1132814612,1824018222,37428135,52727823,124041716,1024281630,
    1002965030,818334827,1301933664,1284522419,697784901,1050591468,384265107,1998511868,
    802586618,573856624,1929257597,1346292299,1859451503,1097701955,1304653489,1691408085,
    742839596,761654583,1715575526,1675716521,1595465382,1154286110,1252796075,327051526,
    1312504480,1301146112,1596184659,487543339,1239160913,775717688,1534873885,1741049753,
    1009453490,1267006311,306866014,1142040161,1461775602,762464565,1465900959,1532049252,
    1129900017,1480120360,1558895238,553397744,1004124913,22077672,259241045,1525052190,
    268435454,0,0,0,0,0,268435454,0,
    0,0,0,0,268435454,0,0,0,
    0,0,268435454,0,0,0,0,0,
    951803798,375141986,963308538,1157344194,867781874,1602202641,943033807,1203571869,
    586633022,1522029334,240109823,756699772,1570950867,416624446,897929909,176388930,
    1825149714,992013126,1530701005,320270083,443572177,1209079896,1709831701,481417518,
    809504776,42805124,1144653284,828144272,127055106,1180495696,1779669651,56755895,
    1149457951,1339695000,962562606,1116140591,1906017965,4189537,1683354946,1444234192,
    1700082777,659158644,1807772427,673065664,1423805794,1184574409,1442915232,1124616287,
    1845619425,1916155700,698473730,759693287,435103349,1657985714,838305386,1022662151,
    1990386314,144616864,76268889,344474546,1449337143,1601154682,806829158,788105613,
    1351346528,199264417,1769810274,95704802,1793349497,1202515532,1604244422,1540735036,
    268435454,0,0,0,0,0,268435454,0,
    0,0,0,0,268435454,0,0,0,
    0,0,268435454,0,0,0,0,0,
    444154112,1355002737,107560710,596909461,1536177503,921303175,278318446,68684856,
    112043329,959804647,1077034440,640156610,877509442,892862520,500001377,1329440824,
    1565135524,908603683,1747356398,114891325,1636507314,420526184,1859407362,128478749,
    606027353,1314857107,244044840,305665093,205205067,876025231,2006124411,888433667,
    35978802,1561822456,779051442,821963667,402817985,1477847552,552896573,1523485565,
    470628314,268979867,1382700569,622246687,1727131940,978732002,1649510347,1414370584,
    763605901,1110434844,1168169411,787809083,828238822,253839037,196474549,1786404205,
    1299857480,899898023,679159702,1573780319,345631288,1516898402,23095700,655865145,
    1989186379,890849356,118638045,860689254,200825451,1470405812,1964215182,510506708,
    1635935930,1565197425,271541072,1982436644,310121172,1075429320,1635935930,1565197425,
    271541072,1982436644,310121172,1075429320,1635935930,1565197425,271541072,1982436644,
    310121172,1075429320,1635935930,1565197425,271541072,1982436644,310121172,1075429320,
    840930922,1284785384,104223303,630689726,762828247,1398643348,1842304303,782571019,
    1516239812,1401686681,92303918,964057720,1139874702,1448526166,1494088368,1177675271,
    23885178,1950087130,1302402613,1874993369,18826753,1830099730,1037238684,1328788138,
    435891786,25106338,184700318,1999165407,1424268871,1893455803,110234555,1707207243,
    1085942022,1621704634,1848730726,517478337,1877720,1548208720,1917767139,918819729,
    1420555027,333542495,1736033276,1408205394,347233773,1804368554,1806449783,257760740,
    267233620,1343518948,1091052190,1003683955,1108881463,1648079989,183689171,101207442,
    487468018,287139788,330244754,800376037,1710583326,350276484,1845225559,910492509,
    1299787218,4678167,1745002896,726682082,1135617985,380730013,1631237369,663250810,
    1471061609,893318317,1319216228,1887634083,1438287001,1924074621,1471061609,893318317,
    1319216228,1887634083,1438287001,1924074621,1471061609,893318317,1319216228,1887634083,
    1438287001,1924074621,1471061609,893318317,1319216228,1887634083,1438287001,1924074621,
    502849822,150377349,205427916,963414871,1344473394,447810699,349458893,1614225829,
    761072597,1239109901,909724872,1989831792,1565132321,124273579,1051240412,1108049373,
    1937395397,1739651409,1444474835,1045793399,1558903999,1807019584,1500385495,1233791170,
    121791380,1175200146,114380724,1993263020,821980889,1246929232,1136910638,1501503326,
    59776078,825776653,407941159,314878985,1997862302,112324873,1584463773,953127856,
    645392946,1813209374,264831938,26796901,1625741870,1874248857,1005000500,1974064179,
    1755970090,551845558,1097020929,1794416026,1936221642,1940941455,500603654,773049088,
    530232088,176160678,1700161086,1929679921,791428633,341259465,515627478,367814746,
    617453333,1647751228,842254145,157578138,1147108441,314171183,1062930026,191398339,
    1051732296,1685416158,254619540,1771167058,1165303200,1817938401,1051732296,1685416158,
    254619540,1771167058,1165303200,1817938401,1051732296,1685416158,254619540,1771167058,
    1165303200,1817938401,1051732296,1685416158,254619540,1771167058,1165303200,1817938401,
    972206114,565574395,844460196,1983265802,1477556354,161399226,215597338,492066887,
    3407367,423303538,794602356,800341980,1069014890,296583869,893771183,1552883793,
    1521620330,870359987,1408212893,492011206,198659201,519923939,1153397807,451798674,
    447572141,107119745,118487462,814547928,1707387827,647454321,1218042165,1322902909,
    1160597340,1911004850,1027239688,1769545683,135226360,1847784051,1934245936,1838696242,
    1093395281,272805948,1006600568,1904643404,1823812818,1266407110,245931395,1360409792,
    1721772376,1272332637,1504588055,1048105947,1734248456,1689663467,1794959741,1781679670,
    1032012589,399512553,1297804718,367548242,734910271,532134622,823205119,1946488470,
    1270025713,883389460,654189486,866281778,292681005,1008804388,392517632,448844337,
    627953651,1612029518,21851000,792035420,1441986518,1016817992,627953651,1612029518,
    21851000,792035420,1441986518,1016817992,627953651,1612029518,21851000,792035420,
    1441986518,1016817992,627953651,1612029518,21851000,792035420,1441986518,1016817992,
    1689588893,647726662,1828911224,1461688204,1940080913,1468591703,842944612,1658702404,
    765368024,933916935,1189330737,1089143107,896556149,1440775782,1919255361,1143891261,
    431074186,187214794,25220935,453419410,333225874,1315177470,4628307,1074183248,
    1527041473,888085808,910435576,1385410918,1720573325,1348100905,1800063078,621152597,
    1890208802,1075233381,585223239,994127172,201009672,85494342,407327798,1479870396,
    706354183,1062176086,1804023046,198794266,1387503707,1574294882,78750503,1627176983,
    718689526,911637359,242815581,1565829404,973054115,80923025,713675500,1958041067,
    872163928,1744296402,758734802,736161244,25809429,143264433,750377005,463215725,
    1842850454,472677866,934975366,1216722997,1286719561,1495059669,660577775,1949188449,
    718482194,928401493,1570093475,1230384571,1821884810,980472981,718482194,928401493,
    1570093475,1230384571,1821884810,980472981,718482194,928401493,1570093475,1230384571,
    1821884810,980472981,718482194,928401493,1570093475,1230384571,1821884810,980472981,
    146053443,1005050023,1718081535,1188887648,1876173257,736099218,964604150,796609102,
    2008243957,238680534,277802783,43654884,1979493106,1183997180,690778227,1146028587,
    238232211,219129699,1240073679,1129403803,689750455,377635646,731944878,1443609966,
    1057048083,1010223860,624927371,1169818892,1715813409,1316158800,170676423,652527776,
    817668474,1016066680,1696262656,1742533591,1144451966,1913853015,524983981,63404949,
    672771044,1381891652,1675602112,1394490574,1394380145,117242297,679531968,1251933811,
    1026405871,254583588,300914614,1371661002,1199669979,532097894,1798472823,584006805,
    1323062974,353333179,1547534804,1102257508,491814794,256258942,1290571895,1018629938,
    690832540,83773962,656940968,297801156,905798592,1021659032,656052078,1433995334,
    1378165571,1834181541,133881824,1162133744,1742931250,1528096268,1378165571,1834181541,
    133881824,1162133744,1742931250,1528096268,1378165571,1834181541,133881824,1162133744,
    1742931250,1528096268,1378165571,1834181541,133881824,1162133744,1742931250,1528096268,
    1779921895,1109477665,1646036384,177070922,263600071,860873832,353462253,1501218778,
    1109815389,736508996,1997270986,1058592725,163762481,1117306029,1834686991,935010941,
    1904781039,1685616856,696887855,1914116913,79026209,629812999,752305014,92997075,
    1998200298,526432606,607606171,77046946,1828370978,1748708093,1521701480,1897637445,
    637624775,1768610438,1767667043,1100340312,521362835,1820579458,1680671363,1314936881,
    543823714,918236865,152776647,807188339,1119912525,384961754,954684190,934160105,
    710950646,1729297075,811699018,128789717,363774744,394336726,1424255032,1848522747,
    192077166,1801627630,351633587,398677012,188131545,636443805,1838253146,451602948,
    1742622374,729016103,28839548,482136528,1244119293,1827431810,829893693,458506143,
    1844691608,1586640952,1592240601,1433808801,911633103,1678107592,1789168082,548737343,
    769742552,1791079318,1387575043,1615785513,154088899,964630951,1964660295,338955445,
    1519090678,6030869,1176109026,94312729,232097531,900354124,87062800,342906886,
    1623623629,1123094846,871518858,662075938,1219377443,1311009428,353462253,1501218778,
    1109815389,736508996,1997270986,1058592725,163762481,1117306029,1834686991,935010941,
    1904781039,1685616856,696887855,1914116913,79026209,629812999,752305014,92997075,
    923169055,1159326976,1175738900,1236506568,1013461341,508379056,1650927281,181410953,
    1019041877,1845213837,1522745804,712622285,521362835,1820579458,1680671363,1314936881,
    543823714,918236865,152776647,807188339,1119912525,384961754,954684190,934160105,
    710950646,1729297075,811699018,128789717,363774744,394336726,1424255032,1848522747,
    192077166,1801627630,351633587,398677012,188131545,636443805,1838253146,451602948,
    1742622374,729016103,28839548,482136528,1244119293,1827431810,829893693,458506143,
    1844691608,1586640952,1592240601,1433808801,911633103,1678107592,1789168082,548737343,
    769742552,1791079318,1387575043,1615785513,154088899,964630951,1964660295,338955445,
    1519090678,6030869,1176109026,94312729,232097531,900354124,87062800,342906886]

section Reader
open RetainedEpilogue.Unified
def batch : Batch := ⟨initial,chunk 657 2,evaluations⟩
def prefixWords := archive ++ evaluations

theorem prefix_shape : header.length = 271 ∧ (initial.message header).length = 428 ∧
    prefixWords = header ++ batch.reads ∧ batch.shape ∧ batch.nonce = [15,0] := by
  unfold Batch.shape Initial.shape
  decide +kernel

theorem terminal_work : batch.powOK Blake.hashes header = true ∧
    output = (batch.powSeed Blake.hashes header).get := by
  have h : output = (batch.powSeed Blake.hashes header).get := winner.checked.fields.2.2.2.2
  refine ⟨?_,h⟩
  unfold Batch.powOK
  rw [← h]
  decide +kernel

/-- Stop at the first evaluation commitment, without consuming or validating
the rest of the terminal proof. No implicit reads are needed for this prefix. -/
theorem reader (t : NC4.Sidecar.Setup.Cache) :
    NC4.Sidecar.Walk t (start Blake.hashes header NC4.Sidecar.Plan.done)
      (batch.reads.map NC4.Sidecar.Event.explicit) batch :=
  start_iff.mpr ⟨batch,[],prefix_shape.2.2.2.1,terminal_work.1,
    (List.append_nil _).symm,.done _⟩

theorem challenges :
    reduced = batch.challenges Blake.hashes header ∧
    last = (batch.afterPow Blake.hashes header).get ∧
    (HashRead.lookupValue (row.blocks 1)).2.1.map NativeSampler.reduce =
      NativeLookupHash.stored batch header 0 ∧
    (HashRead.lookupValue (row.blocks 1)).2.2.map NativeSampler.reduce =
      NativeLookupHash.stored batch header 1 := by
  obtain ⟨a,got,_,red,ret⟩ := (FinalizeRead.checkDraw_iff _ _ _ _ _).mp draw_ok
  rw [red,ret]
  exact winner.checked.lookup got (kind := .unified_reduced_machine) (b := batch)
    (hdr := header) rfl prefix_shape.2.2.2.2

theorem lanes :
    padded.length = 16 ∧ reduced.length = 12 ∧
    FinalizeRead.exposed row.verify.view = [23029400] ∧
    FinalizeRead.exposed (row.project launch).view = (padded.take 13).map BitVec.toNat := by
  obtain ⟨a,got,_,front,view⟩ := winner.prefix_words
  obtain ⟨b,got',eq,_,_⟩ := (FinalizeRead.checkDraw_iff _ _ _ _ _).mp draw_ok
  cases Option.some.inj (got.symm.trans got')
  refine ⟨rfl,rfl,rfl,?_⟩
  change a.padded.take 13 = winning.raw :: a.raw at front
  rw [eq,front,view,List.map_cons]
end Reader

/-- The work caller accepts arbitrary outer receipt fields and any admissible
lookup tuples. Neither acceptance by that adapter nor a price for it is used. -/
structure Client (K : Type) where
  outer : Scenario Key K
  tuples : Key → List (Syscoin.BabyBear6.E39610A6.L ×
    NativeSampler.LookupWork.Tuple .unified_reduced_machine)
  fits : ∀ j, (tuples j).length ≤ (lookupLayout .unified_reduced_machine).fractions

variable {K : Type} (d : Client K)
def base := pool.lookup d.outer .unified_reduced_machine d.tuples d.fits
def call := Events.job cfg sched (base d)
def plan := Events.plan cfg sched

theorem bound : Binding cfg (base d) workers :=
  lookup_binding pool d.outer .unified_reduced_machine d.tuples d.fits

theorem distinct : Function.Injective (call d).req := injective pool

theorem genuine_issues : Genuine cfg (base d) inputs :=
  genuine cfg (bound d) rfl seed_binding packet_log outcomes.2.2.1

/-- The record is the fixed work play, including both final requests.
The seed, job binding and finish check have no external proof arguments. -/
theorem recorded_call :
    complete (call d) history ∧ history = fixed (call d) ∧ verifyBytes = row.bytes ∧
    ∃ a, row.sample? launch = some a ∧ padded = a.padded ∧
      reduced = a.reduced ∧ last = a.last :=
  recorded cfg (bound d) rfl seed_binding rfl finished

theorem first_request :
    Events.next cfg sched [] = some (encode 0,.probe) ∧ plan [] = [.lookup] := by
  have q : Events.quiet cfg sched (Events.initial cfg) = none := rfl
  have b : Events.boundary cfg sched [] = some (Events.initial cfg) := by
    rw [Events.boundary,Events.settle,q]
  have x : Events.demand cfg sched (Events.initial cfg) = .issue 0 0 := rfl
  have nn : NativeWorkSchedule.nonce cfg.size 0 0 = 0 := by
    change NativeWorkSchedule.nonce 1 0 0 = 0
    decide +kernel
  simp only [Events.next,plan,Events.plan,b,x,Events.request,nn]
  exact ⟨rfl,rfl⟩

theorem lookup_plan (h : Seen Key) :
    plan h = if h.isEmpty then [.lookup] else [] := by
  have serialLookup : serial cfg.header.slot = true := rfl
  have bill : ∀ q, Events.bill cfg (Events.demand cfg sched q) = [] := by
    intro q
    unfold Events.demand
    rw [serialLookup]
    split <;> first | rfl | split <;> first | rfl | split <;> rfl
  unfold plan Events.plan
  cases Events.boundary cfg sched h <;> simp only [bill,List.append_nil]
  all_goals rfl

theorem single_start (h : Seen Key) : plan h ++ issued plan h = [.lookup] := by
  induction h with
  | nil => rw [lookup_plan]; rfl
  | cons a h ih => rw [lookup_plan,issued]; exact ih

theorem gate : gated Integrated.quota plan (call d) = call d := by
  have keep : (fun h => if check Integrated.quota (plan h ++ issued plan h)
      then (call d).next h else none) = (call d).next := by
    funext h
    rw [single_start]
    rfl
  unfold gated
  rw [keep]

/-- The start label is the observed final nonce for this isolated lookup.
It is used for the charge projection only. Publication follows from join.
Discard flags are local bookkeeping, absent from the five-word packets. -/
def startLabel : Matches.Event := .lookup (.unified_reduced_machine,0) 15
def issueRecord (p : Packet) : Chronology.Record Key :=
  ⟨⟨RetainedEpilogue.Unified.Statement.nonce p.lo p.hi,p.args launch,
     .probe p.raw p.passed,!p.passed⟩,if p.value = 0 then [startLabel] else []⟩
def verifyRecord : Chronology.Record Key := ⟨⟨k,row.args launch,row.verify,false⟩,[]⟩
def fullRecord : Chronology.Record Key := ⟨⟨k,row.args launch,row.project launch,false⟩,[]⟩
def records := packets.map issueRecord ++ [verifyRecord,fullRecord]

theorem count_reads : records.length = 18 ∧ history.length = 18 ∧
    Chronology.events records = [startLabel] ∧ issued plan history = [.lookup] := by
  refine ⟨rfl,rfl,?_,single_start checkedHistory⟩
  rfl

theorem seen : Chronology.seen records = history := by rfl

theorem entries : ReadCheck.records (call d) records = true := by
  apply (ReadCheck.records_iff _ _).mpr
  intro r hr
  rcases List.mem_append.mp hr with issued | final
  · obtain ⟨p,mem,rfl⟩ := List.mem_map.mp issued
    obtain ⟨pre,post,eq⟩ := List.append_of_mem mem
    have v := (packet_log.packets pre p post eq).1
    exact v.toMatches (call d) _ (!p.passed) (Prod.ext seed_binding rfl) rfl
  · rcases List.mem_cons.mp final with rfl | tail
    · exact winner.checked.toMatches (call d) k false (Prod.ext seed_binding rfl) rfl
    · obtain rfl := List.mem_singleton.mp tail
      exact (winner.toMatches (call d) k false (Prod.ext seed_binding rfl) rfl).1

/-- Pull commands from the already authenticated fixed play, checking the
charge before each reply. The scan reuses the authenticated commands. -/
private def labels : Bool → List (Chronology.Record Key) → Bool
  | _,[] => true
  | first,r :: rs =>
    decide (r.starts.filterMap Matches.charge = if first then [.lookup] else []) &&
      labels false rs

private theorem prior {s : Scenario Key K} (xs h : Seen Key)
    (ok : authentic s (xs ++ h)) : authentic s h := by
  induction xs with
  | nil => exact ok
  | cons a xs ih => cases a; exact ih ok.1

private theorem scan_of_play {s : Scenario Key K}
    (rs : List (Chronology.Record Key)) (h : Seen Key)
    (ok : complete s (Chronology.seen rs ++ h)) (starts : labels h.isEmpty rs = true) :
    Chronology.scan s plan h rs = true := by
  induction rs generalizing h with
  | nil =>
    change complete s h at ok
    rw [Chronology.scan,ok.2.2]
    rfl
  | cons r rs ih =>
    have link : Chronology.seen (r :: rs) ++ h =
        Chronology.seen rs ++ r.read.pair :: h := by
      simp only [Chronology.seen,HashRead.history,List.map_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append]
    rw [link] at ok
    obtain ⟨_,depth,read,native⟩ := prior (Chronology.seen rs) (r.read.pair :: h) ok.1
    have dep : Events.depth r.read.reading.view = depth := by
      rw [native_read native]
      cases depth <;> cases mode s r.read.key <;> rfl
    have same : Events.depth r.read.reading.view = r.read.reading.depth := by
      cases r.read.reading <;> rfl
    simp only [labels,Bool.and_eq_true,decide_eq_true_eq] at starts
    apply (Chronology.step _ _).mpr
    rw [← same,dep,lookup_plan]
    exact ⟨⟨read,starts.1⟩,ih _ ok starts.2⟩

theorem audit : Events.audit cfg sched (base d) observed records = true := by
  have done := (recorded_call d).1
  have ok : complete (call d) (Chronology.seen records ++ []) := by
    rw [seen,List.append_nil]
    exact done
  have sc := scan_of_play records [] ok (by decide +kernel)
  have size : records.length ≤ (call d).fuel := by
    rw [count_reads.1,← count_reads.2.1]
    exact done.2.1
  have ops : observed.filterMap Events.operation = records.map Events.expected := by
    decide +kernel
  simp only [Events.audit,Bool.and_eq_true,decide_eq_true_eq,seen]
  exact ⟨⟨⟨⟨⟨sc,entries d⟩,size⟩,rfl⟩,journal.1.symm⟩,ops⟩

theorem aligned_reads :
    HashRead.Evidence (call d) history ∧
    Bridge.Aligned plan history [startLabel] ∧
    observed.filterMap (Events.projected cfg) =
      records.map (fun r => (r.read.key,r.read.reading.depth)) := by
  have z := Events.audit_sound cfg sched (audit d)
  dsimp only at z
  rw [seen,count_reads.2.2.1] at z
  exact ⟨z.1,z.2.2.2.1,z.2.2.2.2.2.2.2⟩

/-- The same schedule is fixed before querying the ideal table. A different
table may stop differently. Only the fixed play above has this exact log. -/
def invariant : Bridge.Adaptive.Invariant (call d) workers plan (fun _ => []) := by
  have h := audit d
  cases e : records with
  | nil => have n := count_reads.1; rw [e] at n; contradiction
  | cons r rs =>
    rw [e] at h
    exact Events.checkedInvariant cfg sched (bound d) h

theorem all_tables (f : Key → QueryOracle.Answer NativeMemoryTrials.space) :
    Bridge.Simulates (gated Integrated.quota plan (call d)) workers f plan := by
  rw [gate]
  exact (invariant d).simulates f

theorem fixed_call :
    complete (gated Integrated.quota plan (call d)) history ∧
    history = fixed (gated Integrated.quota plan (call d)) ∧
    (gated Integrated.quota plan (call d)).next history = none := by
  rw [gate]
  have h := recorded_call d
  exact ⟨h.1,h.2.1,h.1.2.2⟩

/-- At the work boundary the native trial uses exactly the verified pair,
including the challenge limbs that cross the digest boundary. -/
theorem trial :
    (row.project launch).view = .lookup (NativeLookupHash.reply batch header (0,())).1 ∧
    NativeLookupStream.Matches RetainedEpilogue.Unified.Statement.hash cfg.seed k
      (NativeLookupHash.reply batch header (0,())) ∧
    NativeAttempts.Lookup.work NativeLookupHash.kind (NativeLookupHash.reply batch header (0,())) := by
  have h := reads.2.2.2
  rw [seed_binding] at h ⊢
  exact ⟨(native_read h).trans (native_read
      (.lookup .full batch header 15 0 prefix_shape.2.2.2.2)).symm,
    NativeLookupHash.same header prefix_shape.2.2.2.2 (0,()),
    (NativeLookupHash.paid _ _ _).mp terminal_work.1⟩

theorem start_winner :
    Matches.consume [] [((.unified_reduced_machine,0),row.nonce)]
      (Chronology.events records) = true ∧
    (Chronology.events records).filterMap Matches.winner =
      [((.unified_reduced_machine,0),15)] ∧
    (Chronology.events records).filterMap Matches.charge = issued plan history := by
  rw [count_reads.2.2.1,count_reads.2.2.2]
  exact ⟨by decide +kernel,rfl,rfl⟩

theorem machine :
    RecordedRun.run cfg 1 (Events.initial cfg) inputs =
      some ⟨[⟨16,.done⟩],some 15,(inputs.map RecordedRun.Input.event).reverse ++ [.start]⟩ ∧
    observed.filterMap Events.operation =
      (List.range 16).map Events.Operation.probe ++ [.verify 15,.full 15] := by
  decide +kernel

/-- A concrete type inhabitant for the quantified work tests. The inert
receipt fields are unused and make no assertion of a guest return. -/
def isolated : Client Unit where
  outer := {
    req := pool.request
    test := fun _ => .lookup .unified_reduced_machine [] (Nat.zero_le _)
    trace := fun _ => ⟨0,0,Nat.zero_le _,Nat.zero_le _⟩
    next := Events.next cfg sched
    fuel := cfg.fuel + 1
    finish := fun _ => CertificateChecks.Example.inactive
    executes := fun _ _ => False
    extra := fun _ => false }
  tuples := fun _ => []
  fits := fun _ => Nat.zero_le _

theorem reachable :
    let t := gated Integrated.quota plan (call isolated)
    complete t history ∧ history = fixed t ∧
    t.next probes = some (k,.probe) ∧ t.next checkedHistory = some (k,.full) ∧
    t.next history = none ∧ history.length = 18 ∧
    HashRead.Evidence t history ∧ Function.Injective t.req := by
  dsimp only
  rw [gate]
  have z := recorded_call isolated
  exact ⟨z.1,z.2.1,reads.1,reads.2.1,z.1.2.2,count_reads.2.1,
    (aligned_reads isolated).1,distinct isolated⟩

/-- The original 54/54/5 quota applies to this same caller on every table. -/
theorem histories :
    let t := gated Integrated.quota plan (call d)
    Histories t.test t.trace t.req (ask t) t.fuel workers 54 54 5 :=
  Events.histories cfg sched Integrated.quota (bound d)

/-! Byte binding for this particular serial export. Each event contains four
little-endian u64s. All four high limbs vanish in this fixture. For the one
serial lane the packet index equals the issued nonce. The completion ticket
is the event position of the issue. The word and pass bit reside in the
packet, not in the completion frame. No general parallel decoder is implied. -/
def frame (a b c d : Nat) : Words :=
  [BitVec.ofNat 32 a,0,BitVec.ofNat 32 b,0,BitVec.ofNat 32 c,0,BitVec.ofNat 32 d,0]

def serialFrame : Events.Event → Words
  | .start => frame 0 launch.bits cfg.cores cfg.deterministic.toNat
  | .issue w n => frame 2 w n n
  | .complete ticket _ _ => frame 3 ticket 0 0
  | .verify n => frame 5 n 0 0
  | .digest _ => frame 6 0 0 0
  | .full n => frame 7 n 0 0
  | .poll .. | .update .. => []

def eventWords := observed.flatMap serialFrame

theorem wire_layout :
    eventWords = frame 0 5 1 0 ++
      (List.range 16).flatMap (fun i => frame 2 0 i i ++ frame 3 (2*i+1) 0 0) ++
      frame 5 15 0 0 ++ frame 6 0 0 0 ++ frame 7 15 0 0 ∧
    eventWords.length = 36 * 8 ∧ prefixWords.length = 1619 ∧
    row.words = List.ofFn seed ++ [15,0,5] ++ List.ofFn output ∧
    padded = List.ofFn output ++ List.ofFn last := by decide +kernel

structure Files where
  archivePrefix : List Byte
  packets : List Byte
  events : List Byte
  verification : List Byte
  draw : List Byte
  reduced : List Byte
  last : List Byte
  deriving DecidableEq

def expected : Files :=
  ⟨bytesOf prefixWords,packetBytes,bytesOf eventWords,verifyBytes,
    bytesOf padded,bytesOf reduced,bytesOf (List.ofFn last)⟩

def matchesFiles (x : Files) := decide (x = expected)

/-- This is an exact known-answer comparison, not an attestation of origin.
A successful comparison binds every byte of each of the six Rust files and
only the indicated prefix of the archive. -/
theorem byte_binding {x : Files} (ok : matchesFiles x = true) :
    NC4.Sparse.wordsOf x.archivePrefix = some (header ++ batch.reads) ∧
    NC4.Sparse.wordsOf x.events = some ((Events.journal cfg sched history).reverse.flatMap
      serialFrame) ∧
    x.packets = ProbePacket.wire packets ∧
    FinalizeRead.decode x.verification = some row ∧
    NC4.Sparse.wordsOf x.draw = some padded ∧
    NC4.Sparse.wordsOf x.reduced = some reduced ∧
    NC4.Sparse.wordsOf x.last = some (List.ofFn last) ∧
    finish cfg launch [16] packets x.packets inputs 15 x.verification padded reduced last =
      some row := by
  have eq : x = expected := of_decide_eq_true ok
  rw [eq,← prefix_shape.2.2.1,journal.1]
  exact ⟨NC4.Sparse.words_bytes _,NC4.Sparse.words_bytes _,rfl,
    (FinalizeRead.decode_iff _ _).mpr rfl,NC4.Sparse.words_bytes _,NC4.Sparse.words_bytes _,
    NC4.Sparse.words_bytes _,finished⟩

/-- Supply paths to erc20_320.le32 and the records directory containing
primary.bin and primary/. All access is read-only. -/
def loadFiles (archiveFile dir : System.FilePath) : IO Files := do
  let bytes := fun (a : ByteArray) => a.data.toList.map UInt8.toBitVec
  let src ← IO.FS.readBinFile archiveFile
  unless src.size == 351541 * 4 do throw (IO.userError "Unexpected archive size")
  let read := fun (path : System.FilePath) => bytes <$> IO.FS.readBinFile path
  let sub := dir / "primary"
  return ⟨bytes (src.extract 0 (1619*4)),← read (dir / "primary.bin"),
    ← read (sub / "events.bin"),← read (sub / "verification.bin"),
    ← read (sub / "draw.bin"),← read (sub / "reduced.bin"),← read (sub / "last.bin")⟩

/-- After compiling, use #eval with the paths described in loadFiles. -/
def replayFiles (archiveFile dir : System.FilePath) : IO Bool := do
  let x ← loadFiles archiveFile dir
  return matchesFiles x &&
    (finish cfg launch [16] packets x.packets inputs 15 x.verification padded reduced last).isSome

theorem exact_binding : matchesFiles expected = true := by
  exact decide_eq_true rfl

section Controls
/-- A false completion ticket, an unfinished last issue and the wrong
winner all fail, even though the winning digest itself is genuine. -/
theorem rejected_history :
    accept cfg (inputs.set 1 (.quiet 0 (.complete 0 2181590025 false))) 15 = false ∧
    accept cfg inputs.dropLast 15 = false ∧ accept cfg inputs 14 = false ∧
    Matches.consume [] [((.unified_reduced_machine,0),14)] [startLabel] = false := by
  decide +kernel

theorem rejected_final_word :
    Events.next cfg sched ((k,Visible.word (2^27)) :: probes) = none :=
  (final_reads cfg worker_ok (2^27)).2.trans (ite_eq_right (by decide +kernel))

/-- A changed losing word still fails the work bound, but is not authentic.
Changing a non-leading digest lane leaves the paid work word intact. -/
theorem rejected_hashes :
    ProbePacket.check launch 0 0 ⟨0,0,0,2181590026,false⟩ = false ∧
    ProbePacket.check launch 0 15 {winning with passed := false} = false ∧
    FinalizeRead.check launch 14 row = false ∧
    FinalizeRead.check launch 15 {row with output := Function.update output 7 0} = false := by
  decide +kernel

/-- The spare lane is excluded from the 13 exposed words but included
in the independent comparison of the physical padded draw. -/
theorem rejected_draw :
    FinalizeRead.checkDraw launch row (padded.set 15 0) reduced last = false ∧
    FinalizeRead.checkDraw launch row padded (reduced.set 11 0) last = false ∧
    FinalizeRead.checkDraw launch row padded reduced (Function.update last 7 0) = false := by
  decide +kernel

theorem rejected_journal {obs : List Events.Event} (changed : obs ≠ observed) :
    Events.audit cfg sched (base d) obs records = false := by
  cases h : Events.audit cfg sched (base d) obs records with
  | false => rfl
  | true =>
    have same := (Events.audit_sound cfg sched h).2.2.2.2.2.1
    rw [seen,journal.1] at same
    exact (changed same).elim
end Controls

#print axioms archive
#print axioms header
#print axioms chunk
#print axioms initial
#print axioms src
#print axioms seed
#print axioms output
#print axioms last
#print axioms padded
#print axioms reduced
#print axioms winning
#print axioms losers
#print axioms packets
#print axioms packetBytes
#print axioms launch
#print axioms row
#print axioms verifyBytes
#print axioms pool
#print axioms cfg
#print axioms body
#print axioms inputs
#print axioms sched
#print axioms accepts_ok
#print axioms draw_ok
#print axioms verify_ok
#print axioms packet_log
#print axioms seed_binding
#print axioms worker_ok
#print axioms winner
#print axioms finalized
#print axioms finished
#print axioms outcomes
#print axioms published
#print axioms k
#print axioms probes
#print axioms checkedHistory
#print axioms history
#print axioms observed
#print axioms reads
#print axioms journal
#print axioms evaluations
#print axioms batch
#print axioms prefixWords
#print axioms prefix_shape
#print axioms terminal_work
#print axioms reader
#print axioms challenges
#print axioms lanes
#print axioms Client
#print axioms base
#print axioms call
#print axioms plan
#print axioms bound
#print axioms distinct
#print axioms genuine_issues
#print axioms recorded_call
#print axioms first_request
#print axioms lookup_plan
#print axioms single_start
#print axioms gate
#print axioms startLabel
#print axioms issueRecord
#print axioms verifyRecord
#print axioms fullRecord
#print axioms records
#print axioms count_reads
#print axioms seen
#print axioms entries
#print axioms audit
#print axioms aligned_reads
#print axioms invariant
#print axioms all_tables
#print axioms fixed_call
#print axioms trial
#print axioms start_winner
#print axioms machine
#print axioms isolated
#print axioms reachable
#print axioms histories
#print axioms frame
#print axioms serialFrame
#print axioms eventWords
#print axioms wire_layout
#print axioms Files
#print axioms expected
#print axioms matchesFiles
#print axioms byte_binding
#print axioms loadFiles
#print axioms replayFiles
#print axioms exact_binding
#print axioms rejected_history
#print axioms rejected_final_word
#print axioms rejected_hashes
#print axioms rejected_draw
#print axioms rejected_journal
end Ledger.NativeAdaptiveOracle.Blocks.Concrete.RecordedChecks
