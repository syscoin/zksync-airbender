import NativeUnifiedLayout
import NativeWhirProfile

/-! SYSCOIN. Blake2_with_extended_control/native140. The shared templates
render the emitted reader schedule. The large descriptor and placement
tables are checked at elaboration using the byte-preserving source slices
from inputs.sh. No generated polynomial is evaluated by this parser. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace RetainedEpilogue.Unified.Delegation
open Gkr (Config width totalEvals)
open Gkr.Source (numbers)

def dimensions : Widths := ⟨20,1139,96,0,6,16,1,1,1,3,10,16,8,6,4⟩
def reductions := (List.range 16).map fun j => (23-j,4+j)
def mains : List Config :=
  [⟨7,8,0,6,6⟩,⟨6,15,0,8,8⟩,⟨5,25,0,15,15⟩,⟨4,45,0,25,25⟩,
   ⟨3,87,0,45,45⟩,⟨2,167,0,87,87⟩,⟨1,328,0,167,167⟩,⟨0,707,432,328,328⟩]
def rawWidths : String := include_str "blake_widths.rs"
def rawLookup : String := include_str "blake_lookup.rs"
def rawReduced : String := include_str "blake_reductions.rs"
def rawStages : String := include_str "blake_stages.rs"
def rawLayout : String := include_str "blake_layout.rs"
def rawDesc : String := include_str "blake_descriptors.rs"
def rawInitial : String := include_str "blake_initial.rs"

/-- The Blake reader hardcodes zero address shift. This is the only
traceLog-dependent field in the shared lookup renderer. -/
theorem widths_source :
    renderSizes dimensions = rawWidths ∧
    renderLookup {dimensions with traceLog := 14} = rawLookup := by decide +kernel

#guard (String.join (reductions.map Gkr.Source.dimension)).replace "10usize * 2" "6usize * 2" == rawReduced
#guard ((String.join (mains.map Gkr.Source.mainLayer)).replace "24usize, GKR" "20usize, GKR" ++
  Gkr.Source.close) == rawStages

elab "blakeReduced" : term => return Lean.toExpr (numbers rawReduced)
elab "blakeStages" : term => return Lean.toExpr (numbers rawStages)

theorem source_calls :
    reductions.flatMap (fun p => [p.2,p.1,6,2]) = blakeReduced ∧
    mains.flatMap (fun c => [c.idx,c.inputs,dimensions.traceLog,c.idx,c.regular] ++
      (if c.extra == 0 then [] else [c.extra])) = blakeStages := by decide +kernel

def decodeClaim (line : String) : Option (List Nat) := do
  match numbers line with
  | [1,i,0] => pure [i]
  | [2,i,j] => pure [i,j]
  | _ => none

def descs (s : String) : Option (List Nat) := do
  let rows := (s.splitOn "\n").filter (·.startsWith "        (")
  let [n] := numbers ((s.splitOn "\n").headD "") | none
  guard (rows.length == n)
  return (← rows.mapM decodeClaim).flatten

/- Common compute_claim consumes the flattened descriptor sequence
in reverse Horner order. All eight source descriptors cover every input
once, and none inserts an implicit zero. -/
#guard ((rawDesc.splitOn "const DESCS: ").drop 1).mapM descs ==
  some (mains.reverse.map (fun c => List.range c.inputs))

def layout (s : String) : Option (List Nat) := do
  let [ks,ps] := s.splitOn "const LAYOUT_POS:" | none
  let 1139::k := numbers ks | none
  let 1139::p := numbers ps | none
  guard (k.length == 1139 && p.length == 1139)
  let perm := (k.zip p).map (fun (tag,index) => if tag == 0 then index else 707 + index)
  guard (k.all (· < 2) && perm.mergeSort (· ≤ ·) == List.range 1139)
  return perm

elab "blakePlacement" : term => do
  let some p := layout rawLayout | throwError "unexpected Blake claim layout"
  return Lean.toExpr p

def placement : List Nat := blakePlacement

def firstRows := ((rawInitial.splitOn "\n").take 22).map Whir.fields
#guard firstRows.map (·.headD 0) ==
  [0,164,19,0,1,9,57,21,194,18,16,128,2,225,25,164,19,136,25,8,3,4194304]
#guard firstRows[6]? == some [57,135,2] && firstRows[7]? == some [21,21,21] &&
  firstRows[13]? == some [225,538,6]

def opening (role : String) (i cols off : Nat) : String :=
  let item := fun n => "                    " ++ toString n ++ "usize,\n"
  "                process_oracle_query_single_value_multiproof::<\n" ++
  item cols ++ item 21 ++ item cols ++
  "                    &mut multiproof_stack_" ++ toString i ++ ",\n" ++ item 21 ++
  "                    initial_transcript." ++ role ++ "_caps_slice(),\n" ++ item off

#guard String.intercalate "\n" ((rawInitial.splitOn "\n").drop 22) ==
  opening "memory" 0 57 0 ++ opening "witness" 1 135 57 ++ opening "setup" 2 2 192 ++
  "    pub const TWO_ADIC_GENERATOR: Self = Self::new(440564289);\n"

def evalWords := dimensions.evals * dimensions.degree
def initWords := 3 * capWords + 2 + evalWords
def calls := width reductions + dimensions.traceLog * mains.length
def fixed := initWords + 72 * reductions.length + totalEvals mains + 2
def complete := fixed + calls * 24
def least := fixed + calls * 18
def most := complete - (reductions.length + mains.length) * 6

theorem accounting :
    initWords = 962 ∧ totalEvals mains = 10884 ∧ width reductions = 184 ∧
    calls = 344 ∧ fixed = 13000 ∧ complete = 21256 ∧ least = 19192 ∧
    most = 21112 ∧ 57 + 135 + 2 = 194 ∧ 194 * 164 = 31816 := by decide +kernel

#print axioms widths_source
#print axioms source_calls
#print axioms accounting
end RetainedEpilogue.Unified.Delegation
