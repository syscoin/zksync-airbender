import NativeWorkReducedRecorded

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.Recorded

open NativeChain
open NC4.Sidecar (Words Word Walk stream run_complete)
open NC4.Sparse (wordsOf bytesOf)
open V33.Guest (Buf)
open V33.NativeRoute.Settlement (cache)
open RetainedEpilogue (atWord requireOK)
open RetainedEpilogue.Counted (Call explicit_stream)
open RetainedEpilogue.Unified
open Ledger.NativeAdaptiveOracle.WorkStops
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open Ledger.NativeAdaptiveOracle.Blocks.WorkQuantum
open OpeningTrace (Frame)
open LogReadback (Files payload)
open CPU.Bridge.Sequence
open DenseWorkers (Job)

/-! ### Optional read-only adapters

The pure theorems above start at the supplied buffers. Filesystem
identity, common origin, durability and synchronization are external.
An IO failure propagates. Missing completion is represented by none.
For large observation files, use the streaming cursor transitions above.
-/

private def readBytes (path : System.FilePath) : IO Buf := do
  let data ← IO.FS.readBinFile path
  return ArchiveReader.bytes data

private def completion (dir : System.FilePath) : IO (Option Buf) := do
  let path := dir / "complete"
  if (← path.pathExists) then return some (← readBytes path)
  else return none

def readFiles (dir : System.FilePath) : IO Files := do
  let marker ← completion dir
  let proof ← readBytes (dir / "proof.le32")
  let requests ← readBytes (dir / "requests.le32")
  let reads ← readBytes (dir / "reads.le32")
  let actions ← readBytes (dir / "actions.le32")
  let starts ← readBytes (dir / "starts.le32")
  let events ← readBytes (dir / "events.le32")
  return ⟨proof,requests,reads,actions,starts,events,marker⟩

def readProducer (app allCaps products : System.FilePath) : IO Producer := do
  let marker ← completion app
  let owner ← readBytes (app / "owner.le32")
  let caps ← readBytes allCaps
  let starts ← readBytes (app / "starts.le32")
  let events ← readBytes (app / "events.le32")
  let challenges ← readBytes (app / "challenges.le32")
  let productWords ← readBytes products
  return ⟨marker,owner,caps,starts,events,challenges,productWords⟩

/-- Paths in order are FF09_APP_OUTPUT, FF09_ALL_CAPS, FF09_PRODUCTS
and FF09_STANDALONE. A caller can inspect the actual returned length. -/
def replayFiles (app allCaps products dir : System.FilePath) :
    IO (Option (Item × Words × Checked)) := do
  let producer ← readProducer app allCaps products
  let files ← readFiles dir
  return fixture producer files

/-- The bank is trusted separately. The final path is the original
little-endian ND input including all four setup caps. -/
def parentFiles (app allCaps products dir parentTape : System.FilePath)
    (bank : Bank) (others : List Item) : IO (Option (Item × Portion)) := do
  let producer ← readProducer app allCaps products
  let files ← readFiles dir
  let tape ← readBytes parentTape
  return compareFirst producer files bank tape others

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.Recorded

def main (args : List String) : IO Unit := do
  let [app,caps,products,dir] := args
    | throw (IO.userError "expected APP_DIR ALL_CAPS_FILE PRODUCTS_FILE COMPONENT_DIR")
  let some (_,words,_) ← Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.Recorded.replayFiles app caps products dir
    | throw (IO.userError "standalone or producer inputs rejected")
  IO.println s!"PASS standalone slot 6 sequence 0, {words.length} words"
  IO.println "Parent membership requires separate bank and tape observations."
