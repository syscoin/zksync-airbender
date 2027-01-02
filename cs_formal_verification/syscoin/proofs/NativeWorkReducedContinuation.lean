import NativeWorkReducedRead
import NativeWorkAppDenseWhir
import NativeWorkWidths
import NativeGateValues
import NativeWhirRound
import NativeUnifiedMain
import NC4Round

/-!
Full-word continuation of ReducedReader.machine. The only extra observation
argument to code is the pre-existing per-occurrence standalone I/T log.

Source scope: verifier/src/generated/<family>/native140/{mod,constants,gkr,whir}.rs.
The tables below are data, in Rust order. DESCS expands to the first used
indices. LAYOUT_POS and EXTRA_POS are rebased onto regular ++ extra.
The gate blocks are in emission order, with the simple gate lists inside
them still in descriptor order. Lookup and permutation columns use raw
Montgomery coefficients. The finite checks concern these extracted values.
They do not certify the translation from Rust, the compiled guest or the
physical origin of any invocation.

The dense bridge consumes all four cubic and all three quadratic
coefficients. No sidecar inference or pinned depth-21 setup read occurs.
The variable part of a proof is computed from the drawn indices and the
per-oracle path stacks. No total machine size or success bit is supplied.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

namespace Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.Continuation

open NativeChain NativeReceiptBudget
open NC4.Sidecar (Word Words Walk Event stream run_complete)
open NC4.Sidecar.Stack (Item Action decideLevel checkDuplicate)
open RetainedEpilogue (readN requireOK atWord)
open RetainedEpilogue.Counted (Call explicit_stream)
open RetainedEpilogue.Unified
open RetainedEpilogue.Unified.Ext (Elem add sub mul dot horner equal zero)
open V33.NativeRoute.Settlement (cache)
open Ledger.NativeAdaptiveOracle.WorkStops.Emission
open Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App
open OpeningTrace (Frame Book)

attribute [local irreducible] Blake.hashes V33.Pinned.Unrolled.words

inductive Family where
  | alu | jump | shift | mem
  deriving DecidableEq

def Family.kind : Family → Kind
  | .alu => .add_sub_lui_auipc_mop
  | .jump => .jump_branch_slt
  | .shift => .shift_binop
  | .mem => .mem_word_only

def Family.slot : Family → Fin 4
  | .alu => 0
  | .jump => 1
  | .shift => 2
  | .mem => 3

structure Main where
  cfg : Gkr.Config
  zeros : Nat
  layout : List Nat
  gates : List Gkr.Generated.Block
  lookup : List Gkr.Lookup.Check
  perm : List Gkr.Permutation.Check

structure Spec where
  memory : Nat
  witness : Nat
  setup : Nat
  addresses : Nat
  lookupBits : Nat
  lastOrder : List Nat
  mains : List Main

def Spec.cols (p : Spec) := p.memory + p.witness + p.setup

/-! Generated data. A simple gate of arity two contributes its numerator
then denominator. The high zero outputs have no previous-claim index. -/

def alu3 : Main :=
  ⟨⟨3,10,0,8,8⟩, 0,
   List.range 10,
   [.simple [⟨.aggregate,6,7,4,5⟩,
      ⟨.copy,0,0,0,0⟩,
      ⟨.copy,1,0,0,0⟩,
      ⟨.copy,2,0,0,0⟩,
      ⟨.copy,3,0,0,0⟩,
      ⟨.copy,8,0,0,0⟩,
      ⟨.copy,9,0,0,0⟩]],
   [],
   []⟩

def alu2 : Main :=
  ⟨⟨2,15,0,10,10⟩, 0,
   List.range 15,
   [.simple [⟨.mask,1,0,0,0⟩,
      ⟨.mask,2,0,0,0⟩,
      ⟨.aggregate,5,6,3,4⟩,
      ⟨.aggregate,11,12,9,10⟩,
      ⟨.copy,7,0,0,0⟩,
      ⟨.copy,8,0,0,0⟩,
      ⟨.copy,13,0,0,0⟩,
      ⟨.copy,14,0,0,0⟩]],
   [],
   []⟩

def alu1 : Main :=
  ⟨⟨1,23,0,15,15⟩, 0,
   List.range 23,
   [.simple [⟨.copy,0,0,0,0⟩,
      ⟨.product,1,3,0,0⟩,
      ⟨.product,2,4,0,0⟩,
      ⟨.mixed,9,10,11,0⟩,
      ⟨.aggregate,7,8,5,6⟩,
      ⟨.mixed,18,19,20,0⟩,
      ⟨.aggregate,16,17,14,15⟩,
      ⟨.copy,12,0,0,0⟩,
      ⟨.copy,13,0,0,0⟩,
      ⟨.copy,21,0,0,0⟩,
      ⟨.copy,22,0,0,0⟩]],
   [],
   []⟩

def alu0 : Main :=
  ⟨⟨0,59,15,23,23⟩, 30,
   [59,60,22,23,61,24,25,26,27,62,63,64,28,29,65,30,31,32,33,34,35,36,37,38,39,40,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,66,67,68,69,70,71,72,73,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58],
   [.poly ⟨0,[.load 18,.finish 18,.sub 18]⟩,
    .poly ⟨0,[.load 17,.finish 17,.sub 17]⟩,
    .poly ⟨0,[.load 16,.finish 16,.sub 16]⟩,
    .poly ⟨0,[.load 14,.finish 14,.sub 14]⟩,
    .poly ⟨0,[.load 13,.finish 13,.sub 13]⟩,
    .poly ⟨0,[.load 10,.finish 10,.sub 10]⟩,
    .poly ⟨0,[.load 9,.finish 9,.sub 9]⟩,
    .poly ⟨0,[.load 8,.finish 8,.sub 8]⟩,
    .poly ⟨0,[.load 7,.finish 7,.sub 7]⟩,
    .poly ⟨0,[.load 6,.finish 6,.sub 6]⟩,
    .poly ⟨0,[.load 5,.finish 5,.sub 5]⟩,
    .poly ⟨0,[.load 4,.finish 4,.sub 4]⟩,
    .poly ⟨0,[.load 3,.finish 3,.sub 3]⟩,
    .poly ⟨0,[.load 2,.finish 2,.sub 2]⟩,
    .poly ⟨2013233153,[.term 35 2013257729,.sub 36,.term 39 8192,.add 40]⟩,
    .poly ⟨1509916673,[.load 35,.scale 1981808641,.scaled 39 62914560,.finish 35,.load 39,.scale 1981808641,.finish 39,.term 35 1761599489,.term 39 251666432]⟩,
    .poly ⟨262144,[.term 33 65536,.add 34,.term 37 2013200385,.sub 38]⟩,
    .poly ⟨2013003793,[.load 33,.scale 1,.scaled 37 2013265919,.finish 33,.load 37,.scale 1,.finish 37,.term 33 2013200393,.term 37 65528]⟩,
    .poly ⟨0,[.load 31,.finish 9]⟩,
    .poly ⟨0,[.load 30,.finish 9]⟩,
    .poly ⟨0,[.load 25,.finish 9]⟩,
    .poly ⟨0,[.load 24,.finish 9]⟩,
    .poly ⟨0,[.load 27,.finish 9]⟩,
    .poly ⟨0,[.load 26,.finish 9]⟩,
    .poly ⟨0,[.load 2,.plus 4,.finish 1,.load 13,.scaled 14 1744970275,.plus 23,.plus 27,.minus 31,.finish 2,.load 13,.scaled 14 1744970275,.minus 23,.plus 27,.plus 31,.finish 3,.load 13,.scaled 14 1744970275,.minus 31,.plus 34,.finish 4,.load 12,.plus 13,.scaled 14 1744970275,.minus 31,.finish 5,.load 12,.plus 13,.scaled 14 1744970275,.minus 31,.finish 6,.load 12,.plus 13,.scaled 14 1744970275,.minus 31,.finish 7,.load 12,.plus 13,.scaled 14 1744970275,.minus 31,.finish 8,.term 5 2013200385,.term 6 2013200385,.term 7 2013200385,.term 8 2013200385]⟩,
    .poly ⟨0,[.load 2,.plus 4,.finish 0,.load 13,.scale 1744970275,.plus 22,.plus 26,.minus 30,.finish 2,.load 13,.scale 1744970275,.minus 22,.plus 26,.plus 30,.finish 3,.load 13,.scale 1744970275,.minus 30,.plus 33,.finish 4,.load 11,.scaled 13 1744970275,.minus 30,.finish 5,.load 11,.scaled 13 1744970275,.minus 30,.finish 6,.load 11,.scaled 13 1744970275,.minus 30,.finish 7,.load 11,.scaled 13 1744970275,.minus 30,.finish 8,.add 5,.add 6,.add 7,.add 8]⟩,
    .poly ⟨0,[.load 14,.neg,.finish 5,.load 14,.neg,.finish 6,.load 14,.neg,.finish 7,.load 14,.neg,.finish 8,.add 5,.add 6,.add 7,.add 8]⟩,
    .poly ⟨0,[.load 22,.neg,.scaled 23 1744970275,.minus 26,.scaled 27 1744970275,.plus 30,.scaled 31 268295646,.finish 5,.load 22,.neg,.scaled 23 1744970275,.plus 26,.scaled 27 268295646,.plus 30,.scaled 31 268295646,.finish 6,.load 15,.neg,.plus 30,.scaled 31 268295646,.finish 7,.load 15,.neg,.plus 30,.scaled 31 268295646,.finish 8]⟩,
    .poly ⟨0,[.load 28,.scaled 29 268295646,.finish 8,.load 26,.scale 1,.scaled 27 65536,.finish 22,.load 26,.scale 65536,.plus 27,.finish 23,.sub 15]⟩,
    .poly ⟨0,[.load 32,.finish 32,.sub 32]⟩,
    .simple [⟨.copy,32,0,0,0⟩,
      ⟨.product,43,44,0,0⟩,
      ⟨.product,45,46,0,0⟩,
      ⟨.product,47,48,0,0⟩,
      ⟨.product,49,50,0,0⟩,
      ⟨.setup,11,19,41,0⟩,
      ⟨.initial,12,30,0,0⟩,
      ⟨.initial,31,37,0,0⟩,
      ⟨.copy,38,0,0,0⟩,
      ⟨.setup,39,20,42,0⟩,
      ⟨.initial,40,51,0,0⟩,
      ⟨.initial,52,53,0,0⟩,
      ⟨.initial,54,55,0,0⟩,
      ⟨.copy,56,0,0,0⟩,
      ⟨.cached,32,57,21,58⟩]],
   [⟨66,[⟨0,[(1744830467,20),(268435454,0),(133099247,42)]⟩]⟩,
    ⟨67,[⟨133099247,[(1744830467,21),(268435454,1),(1744830467,42)]⟩]⟩,
    ⟨68,[⟨1744830467,[(1744830467,20),(268435454,5),(133099247,43)]⟩]⟩,
    ⟨69,[⟨133099247,[(1744830467,21),(268435454,6),(1744830467,43)]⟩]⟩,
    ⟨70,[⟨1476395013,[(1744830467,20),(268435454,10),(133099247,44)]⟩]⟩,
    ⟨71,[⟨133099247,[(1744830467,21),(268435454,11),(1744830467,44)]⟩]⟩,
    ⟨72,[⟨0,[(268435454,18)]⟩,⟨0,[(268435454,19)]⟩,⟨0,[(268435454,4)]⟩,⟨0,[(268435454,9)]⟩,⟨0,[(268435454,14)]⟩,⟨0,[(268435454,26)]⟩,⟨0,[(268435454,27)]⟩,⟨0,[(268435454,28),(536870908,29),(1073741816,30),(134217711,31),(268435422,32),(536870844,33),(1073741688,34),(134217455,35),(268434910,36)]⟩]⟩,
    ⟨73,[⟨0,[(268435454,48)]⟩,⟨0,[(268435454,49)]⟩,⟨0,[(268435454,50)]⟩,⟨0,[(268435454,51)]⟩,⟨0,[(268435454,52)]⟩,⟨0,[(268435454,53)]⟩,⟨0,[(268435454,54)]⟩,⟨0,[(268435454,55)]⟩]⟩],
   [⟨58,⟨0,[]⟩,[(0,⟨0,[(268435454,4)]⟩),(2,⟨0,[(268435454,0)]⟩),(3,⟨0,[(268435454,1)]⟩),(4,⟨0,[(268435454,2)]⟩),(5,⟨0,[(268435454,3)]⟩)]⟩,
    ⟨59,⟨0,[]⟩,[(0,⟨0,[(268435454,9)]⟩),(2,⟨0,[(268435454,5)]⟩),(3,⟨0,[(268435454,6)]⟩),(4,⟨0,[(268435454,7)]⟩),(5,⟨0,[(268435454,8)]⟩)]⟩,
    ⟨60,⟨0,[]⟩,[(0,⟨0,[(268435454,4)]⟩),(2,⟨0,[(268435454,20)]⟩),(3,⟨0,[(268435454,21)]⟩),(4,⟨0,[(268435454,2)]⟩),(5,⟨0,[(268435454,3)]⟩)]⟩,
    ⟨61,⟨0,[]⟩,[(0,⟨0,[(268435454,9)]⟩),(2,⟨268435454,[(268435454,20)]⟩),(3,⟨0,[(268435454,21)]⟩),(4,⟨0,[(268435454,7)]⟩),(5,⟨0,[(268435454,8)]⟩)]⟩,
    ⟨62,⟨0,[]⟩,[(0,⟨0,[(268435454,14)]⟩),(2,⟨0,[(268435454,10)]⟩),(3,⟨0,[(268435454,11)]⟩),(4,⟨0,[(268435454,12)]⟩),(5,⟨0,[(268435454,13)]⟩)]⟩,
    ⟨63,⟨536870908,[]⟩,[(0,⟨0,[]⟩),(2,⟨0,[(268435454,20)]⟩),(3,⟨0,[(268435454,21)]⟩),(4,⟨0,[(268435454,18)]⟩),(5,⟨0,[(268435454,19)]⟩)]⟩,
    ⟨64,⟨0,[]⟩,[(0,⟨0,[(268435454,14)]⟩),(2,⟨536870908,[(268435454,20)]⟩),(3,⟨0,[(268435454,21)]⟩),(4,⟨0,[(268435454,15)]⟩),(5,⟨0,[(268435454,16)]⟩)]⟩,
    ⟨65,⟨536870908,[]⟩,[(0,⟨0,[]⟩),(2,⟨0,[(268435454,24)]⟩),(3,⟨0,[(268435454,25)]⟩),(4,⟨0,[(268435454,22)]⟩),(5,⟨0,[(268435454,23)]⟩)]⟩]⟩

def aluSpec : Spec :=
  ⟨26,22,8,74,3,[2,3,4,5,0,1,6,7],[alu3,alu2,alu1,alu0]⟩

def jump3 : Main :=
  ⟨⟨3,10,0,8,8⟩, 0,
   List.range 10,
   [.simple [⟨.aggregate,6,7,4,5⟩,
      ⟨.copy,0,0,0,0⟩,
      ⟨.copy,1,0,0,0⟩,
      ⟨.copy,2,0,0,0⟩,
      ⟨.copy,3,0,0,0⟩,
      ⟨.copy,8,0,0,0⟩,
      ⟨.copy,9,0,0,0⟩]],
   [],
   []⟩

def jump2 : Main :=
  ⟨⟨2,17,0,10,10⟩, 0,
   List.range 17,
   [.simple [⟨.mask,1,0,0,0⟩,
      ⟨.mask,2,0,0,0⟩,
      ⟨.aggregate,5,6,3,4⟩,
      ⟨.aggregate,11,12,9,10⟩,
      ⟨.copy,7,0,0,0⟩,
      ⟨.copy,8,0,0,0⟩,
      ⟨.aggregate,15,16,13,14⟩]],
   [],
   []⟩

def jump1 : Main :=
  ⟨⟨1,25,0,17,17⟩, 0,
   List.range 25,
   [.simple [⟨.copy,0,0,0,0⟩,
      ⟨.product,1,3,0,0⟩,
      ⟨.product,2,4,0,0⟩,
      ⟨.mixed,7,8,9,0⟩,
      ⟨.copy,5,0,0,0⟩,
      ⟨.copy,6,0,0,0⟩,
      ⟨.mixed,16,17,18,0⟩,
      ⟨.aggregate,14,15,12,13⟩,
      ⟨.copy,10,0,0,0⟩,
      ⟨.copy,11,0,0,0⟩,
      ⟨.aggregate,23,24,21,22⟩,
      ⟨.copy,19,0,0,0⟩,
      ⟨.copy,20,0,0,0⟩]],
   [],
   []⟩

def jump0 : Main :=
  ⟨⟨0,62,25,25,25⟩, 26,
   [65,66,26,27,67,68,69,28,29,70,71,72,73,74,75,30,31,32,33,34,35,36,76,37,38,39,0,1,62,2,3,4,5,6,7,8,9,10,11,12,13,63,64,14,15,16,17,18,19,20,21,22,23,24,25,77,78,79,80,81,82,83,84,85,86,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61],
   [.poly ⟨0,[.load 22,.finish 22,.sub 22]⟩,
    .poly ⟨0,[.load 21,.finish 21,.sub 21]⟩,
    .poly ⟨0,[.load 20,.finish 20,.sub 20]⟩,
    .poly ⟨0,[.load 13,.finish 13,.sub 13]⟩,
    .poly ⟨0,[.load 12,.finish 12,.sub 12]⟩,
    .poly ⟨0,[.load 11,.finish 11,.sub 11]⟩,
    .poly ⟨0,[.load 10,.finish 10,.sub 10]⟩,
    .poly ⟨0,[.load 6,.finish 6,.sub 6]⟩,
    .poly ⟨0,[.load 5,.finish 5,.sub 5]⟩,
    .poly ⟨0,[.load 4,.finish 4,.sub 4]⟩,
    .poly ⟨0,[.load 3,.finish 3,.sub 3]⟩,
    .poly ⟨0,[.load 2,.finish 2,.sub 2]⟩,
    .poly ⟨2013233153,[.term 35 2013257729,.sub 36,.term 38 8192,.add 39]⟩,
    .poly ⟨1509916673,[.load 35,.scale 1981808641,.scaled 38 62914560,.finish 35,.load 38,.scale 1981808641,.finish 38,.term 35 1761599489,.term 38 251666432]⟩,
    .poly ⟨0,[.load 19,.neg,.finish 6,.add 19,.sub 31]⟩,
    .poly ⟨0,[.load 18,.neg,.finish 6,.add 18,.sub 30]⟩,
    .poly ⟨0,[.load 8,.finish 2,.load 8,.finish 3,.sub 19]⟩,
    .poly ⟨0,[.load 7,.finish 2,.load 7,.finish 3,.load 15,.finish 4,.sub 18]⟩,
    .poly ⟨0,[.load 17,.finish 2,.load 17,.finish 3,.load 17,.finish 16]⟩,
    .poly ⟨0,[.load 2,.plus 3,.plus 16,.finish 1,.load 12,.scaled 13 1744970275,.plus 34,.minus 37,.finish 2,.load 12,.scaled 13 1744970275,.plus 27,.minus 37,.finish 3,.load 12,.scaled 13 1744970275,.plus 34,.minus 37,.finish 4,.load 12,.scaled 13 1744970275,.plus 34,.minus 37,.finish 5]⟩,
    .poly ⟨0,[.load 2,.plus 3,.plus 16,.finish 0,.load 9,.neg,.scaled 12 1744970275,.plus 33,.finish 2,.load 9,.neg,.scaled 12 1744970275,.plus 26,.finish 3,.load 9,.neg,.scaled 12 1744970275,.plus 33,.finish 4,.load 9,.neg,.scaled 12 1744970275,.plus 33,.finish 5,.term 4 1073741816,.term 5 1073741816,.term 16 939524105]⟩,
    .poly ⟨0,[.load 15,.finish 5,.sub 16]⟩,
    .poly ⟨0,[.load 4,.neg,.finish 1,.add 14,.sub 29]⟩,
    .poly ⟨0,[.load 4,.finish 1,.load 8,.neg,.plus 10,.scaled 11 1744970275,.plus 34,.finish 2,.load 8,.neg,.plus 10,.scaled 11 1744970275,.plus 34,.finish 3,.load 8,.plus 10,.scaled 11 1744970275,.minus 27,.plus 29,.finish 4,.load 8,.plus 10,.scaled 11 1744970275,.minus 27,.plus 29,.finish 5]⟩,
    .poly ⟨0,[.load 4,.finish 0,.load 7,.neg,.scaled 10 1744970275,.plus 33,.finish 2,.load 7,.neg,.scaled 10 1744970275,.plus 33,.finish 3,.load 7,.scaled 10 1744970275,.minus 26,.plus 28,.finish 4,.load 7,.scaled 10 1744970275,.minus 26,.plus 28,.finish 5,.term 2 1073741816,.term 3 1073741816]⟩,
    .poly ⟨0,[.load 32,.finish 32,.sub 32]⟩,
    .simple [⟨.copy,32,0,0,0⟩,
      ⟨.product,42,43,0,0⟩,
      ⟨.product,44,45,0,0⟩,
      ⟨.product,46,47,0,0⟩,
      ⟨.product,48,49,0,0⟩,
      ⟨.setup,7,23,40,0⟩,
      ⟨.initial,8,34,0,0⟩,
      ⟨.copy,9,0,0,0⟩,
      ⟨.setup,38,24,41,0⟩,
      ⟨.initial,39,50,0,0⟩,
      ⟨.initial,51,52,0,0⟩,
      ⟨.initial,53,54,0,0⟩,
      ⟨.copy,55,0,0,0⟩,
      ⟨.cached,32,56,25,57⟩,
      ⟨.initial,58,59,0,0⟩,
      ⟨.initial,60,61,0,0⟩]],
   [⟨75,[⟨0,[(1744830467,20),(268435454,0),(133099247,49)]⟩]⟩,
    ⟨76,[⟨133099247,[(1744830467,21),(268435454,1),(1744830467,49)]⟩]⟩,
    ⟨77,[⟨1744830467,[(1744830467,20),(268435454,5),(133099247,50)]⟩]⟩,
    ⟨78,[⟨133099247,[(1744830467,21),(268435454,6),(1744830467,50)]⟩]⟩,
    ⟨79,[⟨1476395013,[(1744830467,20),(268435454,10),(133099247,51)]⟩]⟩,
    ⟨80,[⟨133099247,[(1744830467,21),(268435454,11),(1744830467,51)]⟩]⟩,
    ⟨81,[⟨0,[(268435454,18)]⟩,⟨0,[(268435454,19)]⟩,⟨0,[(268435454,4)]⟩,⟨0,[(268435454,9)]⟩,⟨0,[(268435454,14)]⟩,⟨0,[(268435454,26)]⟩,⟨0,[(268435454,27)]⟩,⟨0,[(268435454,28)]⟩,⟨0,[(268435454,29),(536870908,30),(1073741816,31),(134217711,32),(268435422,33)]⟩,⟨268435358,[]⟩]⟩,
    ⟨83,[⟨0,[(268435454,34),(268435454,35)]⟩,⟨0,[(268435454,41)]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨268435454,[]⟩]⟩,
    ⟨84,[⟨0,[(268435454,3)]⟩,⟨0,[(268435454,42)]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨1342177270,[]⟩]⟩,
    ⟨85,[⟨0,[(133099247,28),(536591292,38),(1073182584,41),(268295646,42),(268435454,43)]⟩,⟨0,[(268435454,44)]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨268435390,[]⟩]⟩,
    ⟨86,[⟨0,[(268435454,36)]⟩,⟨0,[(268435454,46)]⟩,⟨0,[(268435454,22)]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨536870908,[]⟩]⟩,
    ⟨82,[⟨0,[(268435454,55)]⟩,⟨0,[(268435454,56)]⟩,⟨0,[(268435454,57)]⟩,⟨0,[(268435454,58)]⟩,⟨0,[(268435454,59)]⟩,⟨0,[(268435454,60)]⟩,⟨0,[(268435454,61)]⟩,⟨0,[(268435454,62)]⟩,⟨0,[(268435454,63)]⟩,⟨0,[(268435454,64)]⟩]⟩],
   [⟨67,⟨0,[]⟩,[(0,⟨0,[(268435454,4)]⟩),(2,⟨0,[(268435454,0)]⟩),(3,⟨0,[(268435454,1)]⟩),(4,⟨0,[(268435454,2)]⟩),(5,⟨0,[(268435454,3)]⟩)]⟩,
    ⟨68,⟨0,[]⟩,[(0,⟨0,[(268435454,9)]⟩),(2,⟨0,[(268435454,5)]⟩),(3,⟨0,[(268435454,6)]⟩),(4,⟨0,[(268435454,7)]⟩),(5,⟨0,[(268435454,8)]⟩)]⟩,
    ⟨69,⟨0,[]⟩,[(0,⟨0,[(268435454,4)]⟩),(2,⟨0,[(268435454,20)]⟩),(3,⟨0,[(268435454,21)]⟩),(4,⟨0,[(268435454,2)]⟩),(5,⟨0,[(268435454,3)]⟩)]⟩,
    ⟨70,⟨0,[]⟩,[(0,⟨0,[(268435454,9)]⟩),(2,⟨268435454,[(268435454,20)]⟩),(3,⟨0,[(268435454,21)]⟩),(4,⟨0,[(268435454,7)]⟩),(5,⟨0,[(268435454,8)]⟩)]⟩,
    ⟨71,⟨0,[]⟩,[(0,⟨0,[(268435454,14)]⟩),(2,⟨0,[(268435454,10)]⟩),(3,⟨0,[(268435454,11)]⟩),(4,⟨0,[(268435454,12)]⟩),(5,⟨0,[(268435454,13)]⟩)]⟩,
    ⟨72,⟨536870908,[]⟩,[(0,⟨0,[]⟩),(2,⟨0,[(268435454,20)]⟩),(3,⟨0,[(268435454,21)]⟩),(4,⟨0,[(268435454,18)]⟩),(5,⟨0,[(268435454,19)]⟩)]⟩,
    ⟨73,⟨0,[]⟩,[(0,⟨0,[(268435454,14)]⟩),(2,⟨536870908,[(268435454,20)]⟩),(3,⟨0,[(268435454,21)]⟩),(4,⟨0,[(268435454,15)]⟩),(5,⟨0,[(268435454,16)]⟩)]⟩,
    ⟨74,⟨536870908,[]⟩,[(0,⟨0,[]⟩),(2,⟨0,[(268435454,24)]⟩),(3,⟨0,[(268435454,25)]⟩),(4,⟨0,[(268435454,22)]⟩),(5,⟨0,[(268435454,23)]⟩)]⟩]⟩

def jumpSpec : Spec :=
  ⟨26,29,10,87,4,[2,3,4,5,0,1,6,7],[jump3,jump2,jump1,jump0]⟩

def shift3 : Main :=
  ⟨⟨3,12,0,8,8⟩, 0,
   List.range 12,
   [.simple [⟨.aggregate,4,5,2,3⟩,
      ⟨.aggregate,8,9,6,7⟩,
      ⟨.copy,0,0,0,0⟩,
      ⟨.copy,1,0,0,0⟩,
      ⟨.copy,10,0,0,0⟩,
      ⟨.copy,11,0,0,0⟩]],
   [],
   []⟩

def shift2 : Main :=
  ⟨⟨2,17,0,12,12⟩, 0,
   List.range 17,
   [.simple [⟨.mask,1,0,0,0⟩,
      ⟨.mask,2,0,0,0⟩,
      ⟨.aggregate,9,10,7,8⟩,
      ⟨.copy,5,0,0,0⟩,
      ⟨.copy,6,0,0,0⟩,
      ⟨.aggregate,15,16,13,14⟩,
      ⟨.copy,11,0,0,0⟩,
      ⟨.copy,12,0,0,0⟩,
      ⟨.copy,3,0,0,0⟩,
      ⟨.copy,4,0,0,0⟩]],
   [],
   []⟩

def shift1 : Main :=
  ⟨⟨1,24,40,17,17⟩, 0,
   [0,1,2,3,4,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],
   [.simple [⟨.copy,0,0,0,0⟩,
      ⟨.product,1,3,0,0⟩,
      ⟨.product,2,4,0,0⟩,
      ⟨.mixed,5,6,7,0⟩,
      ⟨.mixed,14,15,16,0⟩,
      ⟨.aggregate,12,13,10,11⟩,
      ⟨.copy,8,0,0,0⟩,
      ⟨.copy,9,0,0,0⟩,
      ⟨.initial,19,20,0,0⟩,
      ⟨.initial,21,22,0,0⟩,
      ⟨.mixed,17,18,23,0⟩]],
   [⟨59,[⟨0,[(268435454,5)]⟩,⟨0,[(268435454,6)]⟩,⟨0,[(268435454,7)]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[(268435454,8)]⟩]⟩,
    ⟨60,[⟨0,[(268435454,9)]⟩,⟨0,[(268435454,10)]⟩,⟨0,[(268435454,11)]⟩,⟨0,[(268435454,12)]⟩,⟨0,[(268435454,13)]⟩,⟨0,[(268435454,14)]⟩,⟨0,[(268435454,15)]⟩,⟨0,[(268435454,16)]⟩,⟨0,[]⟩,⟨0,[(268435454,17)]⟩]⟩,
    ⟨61,[⟨0,[(268435454,18)]⟩,⟨0,[(268435454,19)]⟩,⟨0,[(268435454,20)]⟩,⟨0,[(268435454,21)]⟩,⟨0,[(268435454,22)]⟩,⟨0,[(268435454,23)]⟩,⟨0,[(268435454,24)]⟩,⟨0,[(268435454,25)]⟩,⟨0,[]⟩,⟨0,[(268435454,26)]⟩]⟩,
    ⟨62,[⟨0,[(268435454,27)]⟩,⟨0,[(268435454,28)]⟩,⟨0,[(268435454,29)]⟩,⟨0,[(268435454,30)]⟩,⟨0,[(268435454,31)]⟩,⟨0,[(268435454,32)]⟩,⟨0,[(268435454,33)]⟩,⟨0,[(268435454,34)]⟩,⟨0,[]⟩,⟨0,[(268435454,35)]⟩]⟩,
    ⟨63,[⟨0,[(268435454,36)]⟩,⟨0,[(268435454,37)]⟩,⟨0,[(268435454,38)]⟩,⟨0,[(268435454,39)]⟩,⟨0,[(268435454,40)]⟩,⟨0,[(268435454,41)]⟩,⟨0,[(268435454,42)]⟩,⟨0,[(268435454,43)]⟩,⟨0,[]⟩,⟨0,[(268435454,44)]⟩]⟩],
   []⟩

def shift0 : Main :=
  ⟨⟨0,65,21,64,59⟩, 12,
   [65,66,28,29,30,31,67,68,69,32,33,34,35,70,71,72,73,74,75,36,37,38,39,40,41,42,43,44,45,46,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,76,77,78,79,80,81,82,83,84,85,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64],
   [.poly ⟨0,[.load 24,.finish 24,.sub 24]⟩,
    .poly ⟨0,[.load 23,.finish 23,.sub 23]⟩,
    .poly ⟨0,[.load 22,.finish 22,.sub 22]⟩,
    .poly ⟨0,[.load 4,.finish 4,.sub 4]⟩,
    .poly ⟨0,[.load 3,.finish 3,.sub 3]⟩,
    .poly ⟨2013233153,[.term 41 2013257729,.sub 42,.term 45 8192,.add 46]⟩,
    .poly ⟨1509916673,[.load 41,.scale 1981808641,.scaled 45 62914560,.finish 41,.load 45,.scale 1981808641,.finish 45,.term 41 1761599489,.term 45 251666432]⟩,
    .poly ⟨262144,[.term 39 65536,.add 40,.term 43 2013200385,.sub 44]⟩,
    .poly ⟨2013003793,[.load 39,.scale 1,.scaled 43 2013265919,.finish 39,.load 43,.scale 1,.finish 43,.term 39 2013200393,.term 43 65528]⟩,
    .poly ⟨0,[.load 8,.scaled 9 268434910,.plus 12,.scaled 13 268434910,.plus 16,.scaled 17 268434910,.plus 20,.scaled 21 268434910,.finish 3,.load 8,.scaled 9 268434910,.finish 4,.sub 37]⟩,
    .poly ⟨0,[.load 6,.scaled 7 268434910,.plus 10,.scaled 11 268434910,.plus 14,.scaled 15 268434910,.plus 18,.scaled 19 268434910,.finish 3,.load 6,.scaled 7 268434910,.finish 4,.sub 36]⟩,
    .poly ⟨0,[.load 38,.finish 38,.sub 38]⟩,
    .simple [⟨.setup,43,25,47,0⟩,
      ⟨.copy,44,0,0,0⟩,
      ⟨.setup,45,26,48,0⟩,
      ⟨.initial,46,57,0,0⟩,
      ⟨.initial,58,59,0,0⟩,
      ⟨.initial,60,61,0,0⟩,
      ⟨.copy,62,0,0,0⟩,
      ⟨.cached,38,63,27,64⟩],
    .poly ⟨0,[.load 4,.finish 2,.term 3 402653165]⟩,
    .poly ⟨0,[.load 21,.finish 3]⟩,
    .poly ⟨0,[.load 20,.finish 3]⟩,
    .poly ⟨0,[.load 19,.finish 3]⟩,
    .poly ⟨0,[.load 18,.finish 3]⟩,
    .poly ⟨0,[.load 3,.finish 2]⟩,
    .poly ⟨0,[.load 3,.finish 0,.load 5,.finish 3,.load 9,.finish 4]⟩,
    .poly ⟨0,[.load 31,.finish 3,.load 5,.plus 35,.finish 4]⟩,
    .poly ⟨0,[.load 31,.finish 4,.term 3 805306362]⟩,
    .poly ⟨0,[.load 4,.finish 2,.term 3 402653165]⟩,
    .poly ⟨0,[.load 17,.finish 3]⟩,
    .poly ⟨0,[.load 16,.finish 3]⟩,
    .poly ⟨0,[.load 15,.finish 3]⟩,
    .poly ⟨0,[.load 14,.finish 3]⟩,
    .poly ⟨0,[.load 3,.finish 2]⟩,
    .poly ⟨0,[.load 3,.finish 0,.load 5,.finish 3,.load 8,.finish 4]⟩,
    .poly ⟨0,[.load 30,.finish 3,.load 5,.plus 34,.finish 4]⟩,
    .poly ⟨0,[.load 30,.finish 4,.term 3 536870908]⟩,
    .poly ⟨0,[.load 4,.finish 2,.term 3 402653165]⟩,
    .poly ⟨0,[.load 13,.finish 3]⟩,
    .poly ⟨0,[.load 12,.finish 3]⟩,
    .poly ⟨0,[.load 11,.finish 3]⟩,
    .poly ⟨0,[.load 10,.finish 3]⟩,
    .poly ⟨0,[.load 3,.finish 2]⟩,
    .poly ⟨0,[.load 3,.finish 0,.load 5,.finish 3,.load 7,.finish 4]⟩,
    .poly ⟨0,[.load 4,.finish 1,.load 29,.finish 3,.load 33,.finish 4]⟩,
    .poly ⟨0,[.load 29,.finish 4,.add 3]⟩,
    .poly ⟨0,[.load 4,.finish 2,.term 3 402653165]⟩,
    .poly ⟨0,[.load 9,.finish 3]⟩,
    .poly ⟨0,[.load 8,.finish 3]⟩,
    .poly ⟨0,[.load 7,.finish 3]⟩,
    .poly ⟨0,[.load 6,.finish 3]⟩,
    .poly ⟨0,[.load 3,.finish 2]⟩,
    .poly ⟨0,[.load 3,.finish 0,.load 5,.finish 3,.load 6,.finish 4]⟩,
    .poly ⟨0,[.load 4,.finish 0,.load 28,.finish 3,.load 32,.finish 4]⟩,
    .poly ⟨0,[.load 28,.finish 4]⟩,
    .poly ⟨0,[.term 3 134217711,.term 4 805306362]⟩,
    .poly ⟨0,[.load 5,.finish 3]⟩,
    .poly ⟨0,[.load 33,.finish 3,.load 5,.finish 4]⟩,
    .poly ⟨0,[.load 4,.finish 1,.load 32,.finish 3]⟩,
    .simple [⟨.copy,38,0,0,0⟩,
      ⟨.product,49,50,0,0⟩,
      ⟨.product,51,52,0,0⟩,
      ⟨.product,53,54,0,0⟩,
      ⟨.product,55,56,0,0⟩]],
   [⟨78,[⟨0,[(1744830467,24),(268435454,0),(133099247,52)]⟩]⟩,
    ⟨79,[⟨133099247,[(1744830467,25),(268435454,1),(1744830467,52)]⟩]⟩,
    ⟨80,[⟨1744830467,[(1744830467,24),(268435454,7),(133099247,53)]⟩]⟩,
    ⟨81,[⟨133099247,[(1744830467,25),(268435454,8),(1744830467,53)]⟩]⟩,
    ⟨82,[⟨1476395013,[(1744830467,24),(268435454,14),(133099247,54)]⟩]⟩,
    ⟨83,[⟨133099247,[(1744830467,25),(268435454,15),(1744830467,54)]⟩]⟩,
    ⟨84,[⟨0,[(268435454,22)]⟩,⟨0,[(268435454,23)]⟩,⟨0,[(268435454,6)]⟩,⟨0,[(268435454,13)]⟩,⟨0,[(268435454,18)]⟩,⟨0,[(268435454,30)]⟩,⟨0,[(268435454,31)]⟩,⟨0,[(268435454,32)]⟩,⟨0,[(268435454,33),(536870908,34)]⟩,⟨268435358,[]⟩]⟩,
    ⟨85,[⟨0,[(268435454,58)]⟩,⟨0,[(268435454,59)]⟩,⟨0,[(268435454,60)]⟩,⟨0,[(268435454,61)]⟩,⟨0,[(268435454,62)]⟩,⟨0,[(268435454,63)]⟩,⟨0,[(268435454,64)]⟩,⟨0,[(268435454,65)]⟩,⟨0,[(268435454,66)]⟩,⟨0,[(268435454,67)]⟩]⟩],
   [⟨70,⟨0,[]⟩,[(0,⟨0,[(268435454,6)]⟩),(2,⟨0,[(268435454,0)]⟩),(3,⟨0,[(268435454,1)]⟩),(4,⟨0,[(268435454,2),(268434910,3)]⟩),(5,⟨0,[(268435454,4),(268434910,5)]⟩)]⟩,
    ⟨71,⟨0,[]⟩,[(0,⟨0,[(268435454,13)]⟩),(2,⟨0,[(268435454,7)]⟩),(3,⟨0,[(268435454,8)]⟩),(4,⟨0,[(268435454,9),(268434910,10)]⟩),(5,⟨0,[(268435454,11),(268434910,12)]⟩)]⟩,
    ⟨72,⟨0,[]⟩,[(0,⟨0,[(268435454,6)]⟩),(2,⟨0,[(268435454,24)]⟩),(3,⟨0,[(268435454,25)]⟩),(4,⟨0,[(268435454,2),(268434910,3)]⟩),(5,⟨0,[(268435454,4),(268434910,5)]⟩)]⟩,
    ⟨73,⟨0,[]⟩,[(0,⟨0,[(268435454,13)]⟩),(2,⟨268435454,[(268435454,24)]⟩),(3,⟨0,[(268435454,25)]⟩),(4,⟨0,[(268435454,9),(268434910,10)]⟩),(5,⟨0,[(268435454,11),(268434910,12)]⟩)]⟩,
    ⟨74,⟨0,[]⟩,[(0,⟨0,[(268435454,18)]⟩),(2,⟨0,[(268435454,14)]⟩),(3,⟨0,[(268435454,15)]⟩),(4,⟨0,[(268435454,16)]⟩),(5,⟨0,[(268435454,17)]⟩)]⟩,
    ⟨75,⟨536870908,[]⟩,[(0,⟨0,[]⟩),(2,⟨0,[(268435454,24)]⟩),(3,⟨0,[(268435454,25)]⟩),(4,⟨0,[(268435454,22)]⟩),(5,⟨0,[(268435454,23)]⟩)]⟩,
    ⟨76,⟨0,[]⟩,[(0,⟨0,[(268435454,18)]⟩),(2,⟨536870908,[(268435454,24)]⟩),(3,⟨0,[(268435454,25)]⟩),(4,⟨0,[(268435454,19)]⟩),(5,⟨0,[(268435454,20)]⟩)]⟩,
    ⟨77,⟨536870908,[]⟩,[(0,⟨0,[]⟩),(2,⟨0,[(268435454,28)]⟩),(3,⟨0,[(268435454,29)]⟩),(4,⟨0,[(268435454,26)]⟩),(5,⟨0,[(268435454,27)]⟩)]⟩]⟩

def shiftSpec : Spec :=
  ⟨30,28,10,86,4,[4,5,6,7,0,1,2,3],[shift3,shift2,shift1,shift0]⟩

def mem3 : Main :=
  ⟨⟨3,10,0,8,8⟩, 0,
   List.range 10,
   [.simple [⟨.aggregate,6,7,4,5⟩,
      ⟨.copy,0,0,0,0⟩,
      ⟨.copy,1,0,0,0⟩,
      ⟨.copy,2,0,0,0⟩,
      ⟨.copy,3,0,0,0⟩,
      ⟨.copy,8,0,0,0⟩,
      ⟨.copy,9,0,0,0⟩]],
   [],
   []⟩

def mem2 : Main :=
  ⟨⟨2,15,4,10,10⟩, 0,
   [15,16,17,18,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],
   [.simple [⟨.mask,1,0,0,0⟩,
      ⟨.mask,2,0,0,0⟩,
      ⟨.mixed,3,4,5,0⟩,
      ⟨.aggregate,10,11,8,9⟩,
      ⟨.copy,6,0,0,0⟩,
      ⟨.copy,7,0,0,0⟩,
      ⟨.mixed,12,13,14,0⟩]],
   [⟨18,[⟨0,[(268435454,0)]⟩,⟨0,[(268435454,1)]⟩,⟨0,[(268435454,2)]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[]⟩,⟨0,[(268435454,3)]⟩]⟩],
   []⟩

def mem1 : Main :=
  ⟨⟨1,27,0,19,18⟩, 2,
   List.range 27,
   [.poly ⟨0,[.load 6,.neg,.finish 6,.add 6]⟩,
    .poly ⟨0,[.load 5,.neg,.finish 5,.add 5]⟩,
    .simple [⟨.copy,0,0,0,0⟩,
      ⟨.product,1,3,0,0⟩,
      ⟨.product,2,4,0,0⟩,
      ⟨.mixed,13,14,15,0⟩,
      ⟨.copy,7,0,0,0⟩,
      ⟨.mixed,22,23,24,0⟩,
      ⟨.aggregate,20,21,18,19⟩,
      ⟨.copy,16,0,0,0⟩,
      ⟨.copy,17,0,0,0⟩,
      ⟨.copy,25,0,0,0⟩,
      ⟨.copy,26,0,0,0⟩],
    .poly ⟨0,[.load 12,.scale 1073741752,.finish 8]⟩,
    .simple [⟨.copy,10,0,0,0⟩,
      ⟨.copy,11,0,0,0⟩],
    .poly ⟨0,[.load 9,.finish 8]⟩],
   [],
   []⟩

def mem0 : Main :=
  ⟨⟨0,49,18,27,27⟩, 13,
   [49,50,11,12,51,52,53,13,14,15,16,17,54,55,56,57,18,19,20,21,22,23,24,25,26,27,28,29,30,0,1,2,3,4,5,6,7,8,9,10,58,59,60,61,62,63,64,65,66,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48],
   [.poly ⟨0,[.load 7,.finish 7,.sub 7]⟩,
    .poly ⟨0,[.load 6,.finish 6,.sub 6]⟩,
    .poly ⟨0,[.load 5,.finish 5,.sub 5]⟩,
    .poly ⟨0,[.load 4,.finish 4,.sub 4]⟩,
    .poly ⟨0,[.load 15,.finish 15,.sub 15]⟩,
    .poly ⟨2013233153,[.term 25 2013257729,.sub 26,.term 29 8192,.add 30]⟩,
    .poly ⟨1509916673,[.load 25,.scale 1981808641,.scaled 29 62914560,.finish 25,.load 29,.scale 1981808641,.finish 29,.term 25 1761599489,.term 29 251666432]⟩,
    .poly ⟨262144,[.term 23 65536,.add 24,.term 27 2013200385,.sub 28]⟩,
    .poly ⟨2013003793,[.load 23,.scale 1,.scaled 27 2013265919,.finish 23,.load 27,.scale 1,.finish 27,.term 23 2013200393,.term 27 65528]⟩,
    .poly ⟨0,[.load 15,.finish 4]⟩,
    .poly ⟨0,[.load 17,.minus 19,.finish 15,.add 19]⟩,
    .poly ⟨0,[.load 15,.neg,.finish 0,.load 15,.finish 1,.load 16,.minus 18,.finish 15,.sub 1,.add 18]⟩,
    .poly ⟨0,[.load 22,.finish 22,.sub 22]⟩,
    .simple [⟨.copy,22,0,0,0⟩,
      ⟨.setup,27,8,31,0⟩,
      ⟨.copy,28,0,0,0⟩,
      ⟨.setup,29,9,32,0⟩,
      ⟨.initial,30,41,0,0⟩,
      ⟨.initial,42,43,0,0⟩,
      ⟨.initial,44,45,0,0⟩,
      ⟨.copy,46,0,0,0⟩,
      ⟨.cached,22,47,10,48⟩],
    .poly ⟨0,[.load 4,.finish 14,.sub 14,.add 21]⟩,
    .poly ⟨0,[.load 4,.finish 13,.sub 13,.add 20]⟩,
    .poly ⟨0,[.load 16,.neg,.scaled 17 1744970275,.plus 18,.scaled 19 268295646,.finish 15,.add 16,.term 17 268295646]⟩,
    .simple [⟨.copy,4,0,0,0⟩],
    .poly ⟨939524233,[.load 17,.neg,.plus 19,.finish 15,.term 4 268295646,.add 17]⟩,
    .poly ⟨0,[.load 16,.scale 1,.scaled 17 65536,.scaled 18 2013265920,.scaled 19 2013200385,.finish 15,.term 2 1,.term 3 65536,.term 11 1,.term 12 65536,.term 16 2013265920,.term 17 2013200385]⟩,
    .poly ⟨0,[.load 16,.scale 65536,.scaled 18 2013200385,.finish 15,.term 2 65536,.term 11 65536,.term 16 2013200385]⟩,
    .simple [⟨.copy,22,0,0,0⟩,
      ⟨.product,33,34,0,0⟩,
      ⟨.product,35,36,0,0⟩,
      ⟨.product,37,38,0,0⟩,
      ⟨.product,39,40,0,0⟩]],
   [⟨59,[⟨0,[(1744830467,23),(268435454,0),(133099247,34)]⟩]⟩,
    ⟨60,[⟨133099247,[(1744830467,24),(268435454,1),(1744830467,34)]⟩]⟩,
    ⟨61,[⟨1744830467,[(1744830467,23),(268435454,5),(133099247,35)]⟩]⟩,
    ⟨62,[⟨133099247,[(1744830467,24),(268435454,6),(1744830467,35)]⟩]⟩,
    ⟨63,[⟨1476395013,[(1744830467,23),(268435454,12),(133099247,36)]⟩]⟩,
    ⟨64,[⟨133099247,[(1744830467,24),(268435454,13),(1744830467,36)]⟩]⟩,
    ⟨65,[⟨0,[(268435454,21)]⟩,⟨0,[(268435454,22)]⟩,⟨0,[(268435454,4)]⟩,⟨0,[(268435454,29)]⟩,⟨0,[(268435454,30)]⟩,⟨0,[(268435454,31)]⟩,⟨0,[(268435454,32)]⟩,⟨0,[(268435454,9)]⟩,⟨268435358,[]⟩]⟩,
    ⟨66,[⟨0,[(268435454,40)]⟩,⟨0,[(268435454,41)]⟩,⟨0,[(268435454,42)]⟩,⟨0,[(268435454,43)]⟩,⟨0,[(268435454,44)]⟩,⟨0,[(268435454,45)]⟩,⟨0,[(268435454,46)]⟩,⟨0,[(268435454,47)]⟩,⟨0,[(268435454,48)]⟩]⟩],
   [⟨51,⟨0,[]⟩,[(0,⟨0,[(268435454,4)]⟩),(2,⟨0,[(268435454,0)]⟩),(3,⟨0,[(268435454,1)]⟩),(4,⟨0,[(268435454,2)]⟩),(5,⟨0,[(268435454,3)]⟩)]⟩,
    ⟨52,⟨268435454,[(1744830467,9)]⟩,[(0,⟨0,[(268435454,10)]⟩),(1,⟨0,[(268435454,11)]⟩),(2,⟨0,[(268435454,5)]⟩),(3,⟨0,[(268435454,6)]⟩),(4,⟨0,[(268435454,7)]⟩),(5,⟨0,[(268435454,8)]⟩)]⟩,
    ⟨53,⟨0,[]⟩,[(0,⟨0,[(268435454,4)]⟩),(2,⟨0,[(268435454,23)]⟩),(3,⟨0,[(268435454,24)]⟩),(4,⟨0,[(268435454,2)]⟩),(5,⟨0,[(268435454,3)]⟩)]⟩,
    ⟨54,⟨268435454,[(1744830467,9)]⟩,[(0,⟨0,[(268435454,10)]⟩),(1,⟨0,[(268435454,11)]⟩),(2,⟨268435454,[(268435454,23)]⟩),(3,⟨0,[(268435454,24)]⟩),(4,⟨0,[(268435454,7)]⟩),(5,⟨0,[(268435454,8)]⟩)]⟩,
    ⟨55,⟨0,[(268435454,9)]⟩,[(0,⟨0,[(268435454,16)]⟩),(1,⟨0,[(268435454,17)]⟩),(2,⟨0,[(268435454,12)]⟩),(3,⟨0,[(268435454,13)]⟩),(4,⟨0,[(268435454,14)]⟩),(5,⟨0,[(268435454,15)]⟩)]⟩,
    ⟨56,⟨536870908,[]⟩,[(0,⟨0,[]⟩),(2,⟨0,[(268435454,23)]⟩),(3,⟨0,[(268435454,24)]⟩),(4,⟨0,[(268435454,21)]⟩),(5,⟨0,[(268435454,22)]⟩)]⟩,
    ⟨57,⟨0,[(268435454,9)]⟩,[(0,⟨0,[(268435454,16)]⟩),(1,⟨0,[(268435454,17)]⟩),(2,⟨536870908,[(268435454,23)]⟩),(3,⟨0,[(268435454,24)]⟩),(4,⟨0,[(268435454,18)]⟩),(5,⟨0,[(268435454,19)]⟩)]⟩,
    ⟨58,⟨536870908,[]⟩,[(0,⟨0,[]⟩),(2,⟨0,[(268435454,27)]⟩),(3,⟨0,[(268435454,28)]⟩),(4,⟨0,[(268435454,25)]⟩),(5,⟨0,[(268435454,26)]⟩)]⟩]⟩

def memSpec : Spec :=
  ⟨29,11,9,67,3,[2,3,4,5,0,1,6,7],[mem3,mem2,mem1,mem0]⟩

def Family.spec : Family → Spec
  | .alu => aluSpec
  | .jump => jumpSpec
  | .shift => shiftSpec
  | .mem => memSpec

def permutationOK (n : Nat) (xs : List Nat) : Bool :=
  xs.length == n && (List.range n).all xs.contains

def Main.valid (m : Main) : Bool :=
  let c := m.cfg
  let n := c.regular + c.extra
  decide (c.used ≤ c.inputs) && permutationOK n m.layout &&
    m.gates.all (Gkr.Generated.Block.fits c.regular) &&
    (m.gates.map Gkr.Generated.Block.terms).sum == c.used + m.zeros &&
    m.lookup.all (Gkr.Lookup.fits n) && m.perm.all (Gkr.Permutation.fits n)

def Spec.valid (p : Spec) : Bool :=
  permutationOK 8 p.lastOrder && p.mains.all Main.valid &&
    p.mains.map (fun m => m.cfg.idx) == [3,2,1,0] &&
    (p.mains.map (fun m => m.cfg.inputs) ++ [p.addresses]) ==
      (8 :: p.mains.map (fun m => m.cfg.regular + m.cfg.extra)) &&
    decide (p.cols + 2 ≤ p.addresses)

theorem tables (f : Family) :
    f.spec.valid = true ∧ (Ledger.table .ff09 f.kind).work = f.spec.lookupBits := by
  cases f <;> decide +kernel

/-! The initial draw takes the first four coordinates and one batch
challenge from four digest blocks after the commitment of the 768 words. -/

structure Input where
  spec : Spec
  init : Initial
  evals : Words
  ctx : Gkr.Generated.Context

def lookupSeed (e : Words) (b : Batch) : Seed :=
  let p := b.init
  let s := Blake.hashes.hash (p.tops ++ e ++ p.setup ++ p.memory ++ p.witness)
  Gkr.proofSeed Blake.hashes s b.nonce

def incoming (f : Family) (e : Words) (b : Batch) : Input :=
  let s := lookupSeed e b
  let raw := List.ofFn s ++ List.ofFn (Blake.hashes.hash (List.ofFn s))
  ⟨f.spec,b.init,b.evals,⟨e,b.init.tops,((raw.drop 1).take 12).map reduceRaw⟩⟩

def firstSeed (e : Words) (b : Batch) : Seed :=
  Blake.hashes.chain (Blake.hashes.hash (List.ofFn (lookupSeed e b))) b.evals

theorem same_draw (f : Family) (h : Words) (b : Batch) :
    lookupSeed (externalWords h) b = b.powSeed Blake.hashes h ∧
    (incoming f (externalWords h) b).ctx.lookup = b.challenges Blake.hashes h ∧
    firstSeed (externalWords h) b = b.nextSeed Blake.hashes h := by
  exact ⟨rfl,rfl,rfl⟩

def initialLayer (s : Seed) (xs : Words) : Gkr.Layer :=
  let d := Gkr.draw Blake.hashes s 4
  let raw := (d.1.take 30).map reduceRaw
  let pt := Ext.group 4 raw
  let weights := Ext.eqs pt
  let cs := (List.range 8).map fun i => dot (Ext.group 16 (xs.drop (96*i))) weights
  ⟨d.2,pt,cs,Ext.get raw 4⟩

def reduceOK (p : Spec) (i : Nat) (base : Elem) (req : Gkr.Request) (xs : Words) :=
  let ord := if i = 4 then p.lastOrder else List.range 8
  let a := fun (j : Nat) => Ext.get xs (2 * (ord[j]?.getD 0))
  let b := fun (j : Nat) => Ext.get xs (2 * (ord[j]?.getD 0) + 1)
  let cs := (List.range 8).map fun j =>
    if j = 2 ∨ j = 4 ∨ j = 6 then add (mul (a j) (b (j+1))) (mul (b j) (a (j+1)))
    else mul (a j) (b j)
  equal (mul (horner cs base) req.weight) req.claim

def reducedLayer (s : Seed) (pt : List Elem) (xs : Words) : Gkr.Layer :=
  let d := Gkr.draw Blake.hashes (Blake.hashes.chain s xs) 2
  let raw := (d.1.take 12).map reduceRaw
  let r := Ext.get raw 0
  let weights := Ext.eqs [r]
  let cs := (List.range 8).map fun j => dot (Ext.group 2 (xs.drop (12*j))) weights
  ⟨d.2,r :: pt,cs,Ext.get raw 1⟩

def gateValues (a : Input) (m : Main) (xs : Words) :=
  m.gates.reverse.flatMap (Gkr.Generated.Block.values a.ctx xs)

theorem gate_count (a : Input) (m : Main) (xs : Words) :
    (gateValues a m xs).length = (m.gates.map Gkr.Generated.Block.terms).sum := by
  have aux (bs : List Gkr.Generated.Block) :
      (bs.flatMap (Gkr.Generated.Block.values a.ctx xs)).length =
        (bs.map Gkr.Generated.Block.terms).sum := by
    induction bs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.flatMap_cons,List.length_append,Gkr.Generated.Block.width,ih,
        List.map_cons,List.sum_cons]
  rw [gateValues,aux,List.map_reverse,List.sum_reverse]

def mainOK (a : Input) (m : Main) (base : Elem) (req : Gkr.Request) (xs : Words) :=
  equal (mul (horner (gateValues a m xs) base) req.weight) req.claim

def cachedOK (a : Input) (m : Main) (pt cs : List Elem) : Bool :=
  Gkr.Lookup.verify m.lookup a.ctx.alpha cs &&
  Gkr.Permutation.verify m.perm a.ctx.external cs &&
  (m.cfg.idx != 0 ||
    (equal (Gkr.Generated.rangeCheck 16 pt) (cs[a.spec.cols]?.getD zero) &&
     equal (Gkr.Generated.rangeCheck 19 pt) (cs[a.spec.cols+1]?.getD zero)))

/-! A path is a data-dependent sequence of eight-word requests. Computing
its shape uses only the two indices and the current stack. The evaluator
threads the actual digest in the same direction, with a separate held
digest for adjacent duplicates. A sibling is never supplied by a log. -/

abbrev Hash := NC4.Sidecar.Digest

structure Route where
  count : Nat
  apply : Hash → Words → Option Whir.Saved

def ascend (multi : Bool) (capacity : Nat) (capWords : Words) (i j : Nat) :
    Nat → Nat → List Item → Route
  | 0, l, stack =>
    ⟨0,fun d _ =>
      if List.ofFn d = (capWords.drop ((i >>> l)*8)).take 8 then some ⟨stack,none⟩
      else none⟩
  | n+1, l, stack =>
    match (if multi then decideLevel i j l stack else Action.ask) with
    | .defer =>
      ⟨0,fun d _ => if stack.length < capacity then some ⟨⟨l,d⟩::stack,none⟩ else none⟩
    | .reuse left rest =>
      let after := ascend multi capacity capWords i j n (l+1) rest
      ⟨after.count,fun d xs => after.apply (Whir.parent left d) xs⟩
    | .ask =>
      let after := ascend multi capacity capWords i j n (l+1) stack
      ⟨after.count+1,fun d xs =>
        let other := NC4.Sidecar.Stack.decode (xs.take 8)
        let next := if (i >>> l) &&& 1 = 1 then Whir.parent other d else Whir.parent d other
        after.apply next (xs.drop 8)⟩

theorem ascend_count (multi : Bool) (capacity : Nat) (capWords : Words) (i j n l : Nat)
    (stack : List Item) :
    let a := ascend multi capacity capWords i j n l stack
    a.count ≤ n ∧ (multi = false → a.count = n) := by
  induction n generalizing l stack with
  | zero => exact ⟨le_rfl,fun _ => rfl⟩
  | succ n ih =>
    rw [ascend]
    cases eq : (if multi then decideLevel i j l stack else Action.ask) with
    | defer =>
      exact ⟨Nat.zero_le _,fun h => by simp [h] at eq⟩
    | reuse left rest =>
      exact ⟨Nat.le.step (ih (l+1) rest).1,fun h => by simp [h] at eq⟩
    | ask =>
      exact ⟨Nat.succ_le_succ (ih (l+1) stack).1,
        fun h => congrArg Nat.succ ((ih (l+1) stack).2 h)⟩

inductive Bank where
  | memory | witness | setup | later

abbrev Round := DenseWhir.Round
abbrev Query := DenseWhir.Query

/-- Same build profile as DenseWhir.authenticate for 16-node caps.
The base uses three separate depth-20 stacks. Internal calls allocate
the maximum internal depth. The last call has its own depth-10 stack. -/
def multi (r : Round) := decide (32 ≤ r.queries)
def depth (r : Round) := r.width - 4
def capacity (r : Round) := if r.folds = 1 then 20 else if r.oodBits = 0 then 10 else 17

def route (r : Round) (capWords : Words) (i j : Nat) (s : Whir.Saved) :=
  if multi r && j == i then Route.mk 0 (fun d _ => some ⟨s.stack,some d⟩)
  else ascend (multi r) (capacity r) capWords i j (depth r) 0 s.stack

theorem route_count (r : Round) (capWords : Words) (i j : Nat) (s : Whir.Saved) :
    (route r capWords i j s).count ≤ depth r ∧
    (multi r = false → (route r capWords i j s).count = depth r) := by
  unfold route
  split
  · rename_i h
    exact ⟨Nat.zero_le _,fun off => by simp [off] at h⟩
  · exact ascend_count _ _ _ _ _ _ _ _

theorem duplicate (r : Round) (capWords : Words) (i : Nat) (s : Whir.Saved)
    (on : multi r = true) (d : Hash) :
    (route r capWords i i s).count = 0 ∧
    (route r capWords i i s).apply d [] = some ⟨s.stack,some d⟩ := by
  simp [route,on]

/-! Static order. An authentication command consumes only raw siblings.
Zero extra words denotes a pure commit/check transition. All guards on
at-point evaluations precede the corresponding extra words. -/

inductive Op where
  | cubic (layer pos used : Nat)
  | compress (layer : Nat)
  | regular (m : Main)
  | extra (m : Main)
  | batch
  | quadratic
  | foldWork (bits : Nat)
  | cap
  | oodWork (bits : Nat)
  | value
  | monomials
  | queries (r : Round)
  | data (r : Round) (k : Bank)
  | auth (r : Round) (k : Bank)

def Op.fixed (p : Spec) : Op → Nat
  | .cubic .. => 24
  | .compress _ => 96
  | .regular m => 6*m.cfg.regular
  | .extra m => 6*m.cfg.extra
  | .batch | .foldWork _ | .oodWork _ | .queries _ => 2
  | .quadratic => 18
  | .cap => 128
  | .value => 6
  | .monomials => 12
  | .data _ .memory => 2*p.memory
  | .data _ .witness => 2*p.witness
  | .data _ .setup => 2*p.setup
  | .data r .later => 6*2^r.folds
  | .auth .. => 0

def Op.fields : Op → Bool
  | .cubic .. | .compress _ | .regular _ | .extra _ | .quadratic
  | .value | .monomials | .data .. => true
  | _ => false

def Op.bits : Op → Option Nat
  | .batch => some 11
  | .foldWork n | .oodWork n => some n
  | .queries r => some r.queryBits
  | _ => none

def compressionOps (z : Nat × Nat) : List Op :=
  (List.range z.2).map (fun j => Op.cubic z.1 j 8) ++ [.compress z.1]

def mainOps (m : Main) : List Op :=
  (List.range 24).map (fun j => Op.cubic m.cfg.idx j m.cfg.used) ++ [.regular m,.extra m]

def gkrOps (p : Spec) : List Op :=
  Gkr.schedule.flatMap compressionOps ++ p.mains.flatMap mainOps ++ [.batch]

def openOps (r : Round) : List Op :=
  let banks : List Bank := if r.folds = 1 then [.memory,.witness,.setup] else [.later]
  banks.flatMap fun k => [Op.data r k,.auth r k]

def roundOps (r : Round) : List Op :=
  (List.replicate r.folds [Op.quadratic,.foldWork r.foldBits]).flatten ++
  (if r.oodBits = 0 then [Op.monomials] else [.cap,.oodWork r.oodBits,.value]) ++
  [.queries r] ++ (List.replicate r.queries (openOps r)).flatten

def whirOps : List Op := DenseWhir.schedule.flatMap roundOps
def program (p : Spec) : List Op := gkrOps p ++ whirOps

def cost (p : Spec) (ops : List Op) := (ops.map (Op.fixed p)).sum

def Family.whirOffset : Family → Nat
  | .alu => 12592
  | .jump => 12694
  | .shift => 12934
  | .mem => 12598

def Family.fixedWords : Family → Nat
  | .alu => 95852
  | .jump => 101858
  | .shift => 104066
  | .mem => 91266

theorem round_sizes :
    DenseWhir.schedule.map DenseWhir.Round.folds = [1,5,5,5,4,3] ∧
    DenseWhir.schedule.map DenseWhir.Round.queries = [328,150,38,30,25,23] ∧
    DenseWhir.schedule.map depth = [20,16,17,14,12,10] ∧
    DenseWhir.schedule.map capacity = [20,17,17,17,17,10] ∧
    DenseWhir.schedule.map multi = [true,true,true,false,false,false] ∧
    DenseWhir.schedule.map (fun r => 8*r.blocks) = [248,96,32,24,16,16] := by
  decide +kernel

theorem widths (f : Family) :
    (program f.spec).filterMap Op.bits = WorkStops.CPU.Widths.ff09 f.kind ∧
    ((program f.spec).filterMap Op.bits).length = 35 := by
  cases f <;> decide +kernel

theorem offsets (f : Family) :
    1154 + cost f.spec (gkrOps f.spec) = f.whirOffset ∧
    1154 + cost f.spec (program f.spec) = f.fixedWords := by
  cases f <;> decide +kernel

theorem every_query (r : Round) (raw : Words) :
    ((DenseWhir.ordered r raw).map DenseWhir.Query.input).Perm (List.range r.queries) ∧
    (DenseWhir.ordered r raw).length = r.queries := by
  have h := DenseWhir.order_preserved r raw
  exact ⟨h,by simpa only [List.length_map,List.length_range] using h.length_eq⟩

/-! Mutable values of the generated reader, expressed as pure updates.
The input, commands and source are external to the state. In particular
a value check has no way to choose its own next instruction. -/

structure State where
  seed : Seed
  point : List Elem
  claims : List Elem
  base : Elem
  req : Gkr.Request := ⟨zero,Ext.one⟩
  fresh : List Elem := []
  pending : Words := []
  claim : Elem := zero
  gamma : List Elem := []
  scale : Elem := Ext.one
  terms : List DenseWhir.Term := []
  alphas : List Elem := []
  outside : Elem := zero
  weights : Array Elem := #[]
  priorCap : Words := []
  newCap : Words := []
  todo : List Query := []
  prev : Option Nat := none
  paths : Whir.Paths := {}
  data : Words := []
  coeffs : List Elem := []
  agreements : List (Elem × Elem) := []

def reset (l : Gkr.Layer) : State :=
  {seed := l.seed, point := l.point, claims := l.claims, base := l.base}

def start (e : Words) (b : Batch) := reset (initialLayer (firstSeed e b) b.evals)

/-- Defer fold-agreement rejection until after all final authentications.
The 576 terms are the 571 query entries from rounds 0 through 4 and
the five out-of-domain entries. DenseWhir.advance combines each evolving
prefactor with its coefficient. -/
def State.finish (s : State) : Bool :=
  match s.point with
  | [z] =>
    s.todo.isEmpty && s.coeffs.length == 2 && s.agreements.length == 23 &&
    s.agreements.all (fun pair => equal (horner s.coeffs pair.1) pair.2) &&
    s.terms.length == 576 &&
    equal (DenseWhir.expected z s.scale s.terms s.coeffs) s.claim
  | _ => false

def State.saved (s : State) : Bank → Whir.Saved
  | .memory | .later => s.paths.memory
  | .witness => s.paths.witness
  | .setup => s.paths.setup

def State.save (s : State) (v : Whir.Saved) : Bank → Whir.Paths
  | .memory | .later => {s.paths with memory := v}
  | .witness => {s.paths with witness := v}
  | .setup => {s.paths with setup := v}

def anchor (a : Input) (s : State) : Bank → Words
  | .memory => a.init.memory
  | .witness => a.init.witness
  | .setup => a.init.setup
  | .later => s.priorCap

def planPath (a : Input) (s : State) (r : Round) (k : Bank) : Route :=
  let i := (s.todo.head?.map DenseWhir.Query.tree).getD Whir.endIndex
  let j := (s.todo.tail.head?.map DenseWhir.Query.tree).getD Whir.endIndex
  route r (anchor a s k) i j (s.saved k)

def Op.siblings (a : Input) (s : State) : Op → Nat
  | .auth r k => (planPath a s r k).count
  | _ => 0

def Op.size (a : Input) (s : State) (o : Op) := o.fixed a.spec + 8*o.siblings a s

def cubicStep (s : State) (pos used : Nat) (xs : Words) : Option State := do
  let x::xs' := s.point | none
  let q := if pos = 0 then Gkr.Request.mk (horner (s.claims.take used) s.base) Ext.one else s.req
  guard (Gkr.roundOK q xs)
  let u := Gkr.step Blake.hashes s.seed x xs
  return {s with seed := u.1, point := xs', fresh := s.fresh ++ [u.2.1], req := u.2.2}

def proof (s : State) (bits : Nat) (xs : Words) : Option Seed := do
  let d := Gkr.proofSeed Blake.hashes s.seed xs
  guard (Whir.work bits d)
  return d

def folding (s : State) (bits : Nat) (xs : Words) : Option State := do
  let z::zs := s.point | none
  let d ← proof s bits xs
  let alpha := Whir.afterPow d
  return {s with seed := d, point := zs, alphas := s.alphas ++ [alpha],
                 claim := horner (Ext.group 3 s.pending) alpha,
                 scale := mul s.scale (Gkr.equalityFactor z alpha),
                 terms := s.terms.map (DenseWhir.advance alpha)}

def drawQueries (s : State) (r : Round) (xs : Words) : Option State := do
  let d ← proof s r.queryBits xs
  let draw := Gkr.draw Blake.hashes d r.blocks
  let qs := DenseWhir.ordered r draw.1
  let u := {s with seed := draw.2, todo := qs, prev := none, paths := {}, data := []}
  if r.oodBits = 0 then return u
  let next := Blake.hashes.hash (List.ofFn draw.2)
  let delta := Ext.get ((List.ofFn next).map reduceRaw) 0
  return {u with seed := next, terms := ⟨s.outside,delta⟩ :: s.terms,
                 weights := ((Whir.powers delta (r.queries+2)).drop 2).toArray,
                 claim := add s.claim (mul (Ext.get s.pending 0) delta)}

def foldBase (gamma : List Elem) (alpha : Elem) (i : Nat) (xs : Words) : Elem :=
  let lane := fun (j : Nat) =>
    dot gamma ((List.range gamma.length).map fun k => Whir.embed (atWord xs (2*k+j)))
  let a := lane 0
  let b := lane 1
  let ratio := mul alpha (Whir.ofNat (Whir.powBase Whir.generatorInv (2*i)))
  mul (add (add a b) (mul (sub a b) ratio)) Whir.half

def saveData (s : State) (r : Round) (k : Bank) (xs : Words) : Option State := do
  let q::_ := s.todo | none
  guard (!multi r || checkDuplicate q.tree s.prev (s.saved k).held (Whir.leafHash xs))
  return {s with pending := xs}

def authenticate (a : Input) (s : State) (r : Round) (k : Bank) (xs : Words) :
    Option State := do
  let q::qs := s.todo | none
  let saved ← (planPath a s r k).apply (Whir.leafHash s.pending) xs
  let u := {s with paths := s.save saved k, data := s.data ++ s.pending}
  match k with
  | .memory | .witness => return u
  | .setup | .later =>
    let folded := if r.folds = 1 then
        foldBase s.gamma (s.alphas.headD zero) q.index u.data
      else dot (Ext.group (2^r.folds) u.data) (DenseWhir.tensor s.alphas)
    let t := DenseWhir.power r q.index
    let v := {u with prev := some q.tree, todo := qs, data := []}
    if r.oodBits = 0 then
      return {v with agreements := s.agreements ++ [(t,folded)]}
    let weight ← s.weights[q.input]?
    return {v with terms := ⟨t,weight⟩ :: s.terms,
                   claim := add s.claim (mul folded weight)}

def advance (a : Input) (s : State) (o : Op) (xs : Words) : Option State := do
  match o with
  | .cubic _ j n => cubicStep s j n xs
  | .compress i =>
    guard (reduceOK a.spec i s.base s.req xs)
    return reset (reducedLayer s.seed s.fresh xs)
  | .regular m =>
    guard (mainOK a m s.base s.req xs)
    return {s with pending := xs}
  | .extra m =>
    let vals := s.pending ++ xs
    let seed := Blake.hashes.chain s.seed vals
    let cs := m.layout.map (Ext.get vals)
    guard (cachedOK a m s.fresh cs)
    return reset ⟨seed,s.fresh,cs,Ext.get ((List.ofFn seed).map reduceRaw) 0⟩
  | .batch =>
    let d ← proof s 11 xs
    guard (Gkr.lookupOK a.evals)
    let gamma := Whir.powers (Whir.afterPow d) a.spec.cols
    return {s with seed := d, gamma, claim := dot (s.claims.take a.spec.cols) gamma}
  | .quadratic =>
    guard (equal s.claim (DenseWhir.endpoints xs))
    return {s with seed := Blake.hashes.chain s.seed xs, pending := xs}
  | .foldWork n => folding s n xs
  | .cap =>
    return {s with seed := Blake.hashes.chain s.seed xs, priorCap := s.newCap, newCap := xs}
  | .oodWork n =>
    let d ← proof s n xs
    return {s with seed := d, outside := Whir.afterPow d}
  | .value =>
    return {s with seed := Blake.hashes.chain s.seed xs, pending := xs}
  | .monomials =>
    return {s with seed := Blake.hashes.chain s.seed xs, priorCap := s.newCap,
                   coeffs := Ext.group 2 xs}
  | .queries r => drawQueries s r xs
  | .data r k => saveData s r k xs
  | .auth r k =>
    let t ← authenticate a s r k xs
    return if t.todo.isEmpty then {t with alphas := []} else t

/-! The block semantics has no Plan, Walk or input-length hint. Each
constructor records exactly one instruction at its position in the
schedule. Repeated equal payloads occupy distinct list positions. -/

structure Part where
  op : Op
  siblings : Nat
  payload : Words

def tape (ps : List Part) := ps.flatMap Part.payload
def pathsRead (ps : List Part) := (ps.map Part.siblings).sum
def allowed (b : Bool) (xs : Words) : Prop := b = true → xs.all canonical = true

inductive Reads (a : Input) : List Op → State → List Part → Prop
  | nil {s : State} (last : s.finish = true) : Reads a [] s []
  | cons {o : Op} {os : List Op} {s t : State} {xs : Words} {ps : List Part}
      (width : xs.length = o.size a s) (fields : allowed o.fields xs)
      (update : advance a s o xs = some t) (rest : Reads a os t ps) :
      Reads a (o::os) s (⟨o,o.siblings a s,xs⟩::ps)

variable {a : Input} {os : List Op} {s : State} {ps : List Part}
  {es : List Event} {src : Words}

theorem ordered (h : Reads a os s ps) :
    ps.map Part.op = os ∧ (tape ps).length = cost a.spec os + 8*pathsRead ps := by
  induction h with
  | nil => simp [tape,cost,pathsRead]
  | @cons o os s t xs ps len _ _ _ ih =>
    constructor
    · exact congrArg (List.cons o) ih.1
    · change (xs ++ tape ps).length = _
      rw [List.length_append,len,ih.2]
      simp only [Op.size,cost,pathsRead,List.map_cons,List.sum_cons]
      omega

theorem part_shape (h : Reads a os s ps) (x : Part) (hx : x ∈ ps) :
    x.payload.length = x.op.fixed a.spec + 8*x.siblings ∧
    allowed x.op.fields x.payload ∧
    ∃ st, x.siblings = x.op.siblings a st := by
  induction h with
  | nil => simp at hx
  | @cons o os s t xs ps width fields _ _ ih =>
    rcases List.mem_cons.mp hx with rfl | later
    · exact ⟨width,fields,s,rfl⟩
    · exact ih later

theorem auth_shape (h : Reads a os s ps) (x : Part) (hx : x ∈ ps)
    {r : Round} {k : Bank} (auth : x.op = .auth r k) :
    x.payload.length = 8*x.siblings ∧ x.siblings ≤ depth r ∧
    (multi r = false → x.siblings = depth r) := by
  obtain ⟨len,_,st,eq⟩ := part_shape h x hx
  rw [auth,Op.fixed,Nat.zero_add] at len
  rw [auth,Op.siblings,planPath] at eq
  refine ⟨len,?_⟩
  rw [eq]
  exact route_count _ _ _ _ _

/-- An arbitrary cut in the instruction list determines a cut in the
actual tape, with its own accumulated number of sibling digests. -/
theorem cut (left right : List Op) (h : Reads a (left ++ right) s ps) :
    ∃ us vs t, ps = us ++ vs ∧ us.map Part.op = left ∧
      (tape us).length = cost a.spec left + 8*pathsRead us ∧
      tape ps = tape us ++ tape vs ∧ Reads a right t vs := by
  induction left generalizing s ps with
  | nil => exact ⟨[],ps,s,rfl,rfl,by simp [cost,tape,pathsRead],rfl,h⟩
  | cons o left ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ _ t xs qs len _ _ rest =>
      obtain ⟨us,vs,u,eq,ord,sz,splitTape,tail⟩ := ih rest
      refine ⟨⟨o,o.siblings a s,xs⟩::us,vs,u,?_,?_,?_,?_,tail⟩
      · rw [eq,List.cons_append]
      · exact congrArg (List.cons o) ord
      · change (xs ++ tape us).length = _
        rw [List.length_append,len,sz]
        simp only [Op.size,cost,pathsRead,List.map_cons,List.sum_cons]
        omega
      · change xs ++ tape qs = (xs ++ tape us) ++ tape vs
        rw [splitTape,List.append_assoc]

def gather (b : Bool) (n : Nat) (k : Words → NC4.Sidecar.Plan Unit) : NC4.Sidecar.Plan Unit :=
  if b then readFields n k else readN n k

def resume (opt : Option State) (k : State → NC4.Sidecar.Plan Unit) : NC4.Sidecar.Plan Unit :=
  match opt with
  | none => .reject
  | some t => k t

def execute (a : Input) : List Op → State → NC4.Sidecar.Plan Unit
  | [], s => requireOK s.finish (.done ())
  | o::os, s =>
    gather o.fields (o.size a s) fun xs =>
    resume (advance a s o xs) fun t => execute a os t

theorem gather_iff {b : Bool} {n : Nat} {k : Words → NC4.Sidecar.Plan Unit} :
    Walk cache (gather b n k) es () ↔
    ∃ xs tail, xs.length = n ∧ allowed b xs ∧ es = xs.map Event.explicit ++ tail ∧
      Walk cache (k xs) tail () := by
  cases b
  · simp [gather,allowed,read_iff]
  · simp [gather,allowed,fields_iff]

theorem resume_iff {opt : Option State} {k : State → NC4.Sidecar.Plan Unit} :
    Walk cache (resume opt k) es () ↔ ∃ t, opt = some t ∧ Walk cache (k t) es () := by
  cases opt with
  | none =>
    constructor
    · intro h
      cases h
    · rintro ⟨_,bad,_⟩
      contradiction
  | some t => simp [resume]

theorem execute_iff :
    Walk cache (execute a os s) es () ↔
    ∃ ps, Reads a os s ps ∧ es = (tape ps).map Event.explicit := by
  induction os generalizing s es with
  | nil =>
    rw [execute]
    constructor
    · intro w
      obtain ⟨ok,done⟩ := RetainedEpilogue.splitGuard w
      cases done
      exact ⟨[],.nil ok,rfl⟩
    · rintro ⟨_,h,rfl⟩
      cases h with
      | nil ok =>
        rw [requireOK,ite_eq_left ok]
        exact .done ()
  | cons o os ih =>
    rw [execute,gather_iff]
    constructor
    · rintro ⟨xs,tail,len,valid,rfl,w⟩
      obtain ⟨t,pass,next⟩ := resume_iff.mp w
      obtain ⟨ds,history,rfl⟩ := (ih (s := t) (es := tail)).mp next
      refine ⟨_,.cons len valid pass history,?_⟩
      change _ = (xs ++ tape ds).map Event.explicit
      rw [List.map_append]
    · rintro ⟨_,h,rfl⟩
      cases h with
      | @cons _ _ _ t xs ds len valid pass rest =>
        refine ⟨xs,(tape ds).map Event.explicit,len,valid,?_,resume_iff.mpr ⟨t,pass,?_⟩⟩
        · change (xs ++ tape ds).map Event.explicit = _
          rw [List.map_append]
        · exact (ih (s := t) (es := (tape ds).map Event.explicit)).mpr ⟨ds,rest,rfl⟩

def Accept (a : Input) (os : List Op) (s : State) (src : Words) : Prop :=
  ∃ ps suffix, Reads a os s ps ∧ src = tape ps ++ suffix

theorem accept_cons {o : Op} :
    Accept a (o::os) s src ↔
    o.size a s ≤ src.length ∧ allowed o.fields (src.take (o.size a s)) ∧
    ∃ t, advance a s o (src.take (o.size a s)) = some t ∧
      Accept a os t (src.drop (o.size a s)) := by
  constructor
  · rintro ⟨_,suffix,h,rfl⟩
    cases h with
    | @cons _ _ _ t xs ds len valid pass rest =>
      change o.size a s ≤ ((xs ++ tape ds) ++ suffix).length ∧
        allowed o.fields (((xs ++ tape ds) ++ suffix).take (o.size a s)) ∧
        ∃ v, advance a s o (((xs ++ tape ds) ++ suffix).take (o.size a s)) = some v ∧
          Accept a os v (((xs ++ tape ds) ++ suffix).drop (o.size a s))
      rw [List.append_assoc,List.take_left' len,List.drop_left' len,List.length_append,len]
      exact ⟨Nat.le_add_right _ _,valid,t,pass,ds,suffix,rest,rfl⟩
  · rintro ⟨enough,valid,t,pass,ds,suffix,rest,eq⟩
    have len : (src.take (o.size a s)).length = o.size a s := by
      rw [List.length_take,min_eq_left enough]
    refine ⟨_,suffix,.cons len valid pass rest,?_⟩
    change src = (src.take (o.size a s) ++ tape ds) ++ suffix
    rw [List.append_assoc,← eq,List.take_append_drop]

/-- First failing block. Reaching a later failure requires every
earlier transition on the original input, including its field checks. -/
inductive Halt (a : Input) : List Op → State → Words → Prop
  | terminal {s : State} {src : Words} (bad : s.finish ≠ true) : Halt a [] s src
  | short {o : Op} {os : List Op} {s : State} {src : Words}
      (valid : allowed o.fields (src.take (o.size a s)))
      (bad : src.length < o.size a s) : Halt a (o::os) s src
  | field {o : Op} {os : List Op} {s : State} {src : Words}
      (bad : ¬ allowed o.fields (src.take (o.size a s))) : Halt a (o::os) s src
  | failed {o : Op} {os : List Op} {s : State} {src : Words}
      (enough : o.size a s ≤ src.length)
      (valid : allowed o.fields (src.take (o.size a s)))
      (bad : advance a s o (src.take (o.size a s)) = none) : Halt a (o::os) s src
  | later {o : Op} {os : List Op} {s t : State} {src : Words}
      (enough : o.size a s ≤ src.length)
      (valid : allowed o.fields (src.take (o.size a s)))
      (pass : advance a s o (src.take (o.size a s)) = some t)
      (rest : Halt a os t (src.drop (o.size a s))) : Halt a (o::os) s src

theorem first_bad_field {flag : Bool} {xs : Words} (bad : ¬ allowed flag xs) :
    flag = true ∧ ∃ (before : Words) (w : Word) (after : Words), xs = before ++ (w :: after) ∧
      before.all canonical = true ∧ canonical w = false := by
  cases flag with
  | false => exact (bad (fun h => by contradiction)).elim
  | true =>
    refine ⟨rfl,?_⟩
    have fail : xs.all canonical ≠ true := fun ok => bad (fun _ => ok)
    clear bad
    induction xs with
    | nil => exact (fail rfl).elim
    | cons w ws ih =>
      cases eq : canonical w with
      | false => exact ⟨[],w,ws,rfl,rfl,eq⟩
      | true =>
        have tail : ws.all canonical ≠ true := by
          intro ok
          apply fail
          simp [eq,ok]
        obtain ⟨us,v,vs,split,valid,no⟩ := ih tail
        exact ⟨w::us,v,vs,by rw [split,List.cons_append],by simp [eq,valid],no⟩

theorem halt_iff : Halt a os s src ↔ ¬ Accept a os s src := by
  constructor
  · intro h
    induction h with
    | terminal bad =>
      rintro ⟨_,_,r,_⟩
      cases r with
      | nil ok => exact bad ok
    | short _ bad => exact fun yes => Nat.not_le.mpr bad (accept_cons.mp yes).1
    | field bad => exact fun yes => bad (accept_cons.mp yes).2.1
    | failed _ _ bad =>
      intro yes
      obtain ⟨_,_,t,pass,_⟩ := accept_cons.mp yes
      rw [bad] at pass
      contradiction
    | later _ _ pass _ ih =>
      intro yes
      obtain ⟨_,_,u,eq,rest⟩ := accept_cons.mp yes
      cases Option.some.inj (eq.symm.trans pass)
      exact ih rest
  · induction os generalizing s src with
    | nil =>
      intro no
      exact .terminal (fun h => no ⟨[],src,.nil h,rfl⟩)
    | cons o os ih =>
      intro no
      by_cases valid : allowed o.fields (src.take (o.size a s))
      · by_cases le : o.size a s ≤ src.length
        · cases eq : advance a s o (src.take (o.size a s)) with
          | none => exact .failed le valid eq
          | some t =>
            exact .later le valid eq (ih fun yes => no (accept_cons.mpr ⟨le,valid,t,eq,yes⟩))
        · exact .short valid (Nat.lt_of_not_ge le)
      · exact .field valid

theorem execute_run (r : NC4.Sidecar.Receipt Unit) :
    NC4.Sidecar.run cache true (execute a os s) src = some r ↔
    ∃ ps, Reads a os s ps ∧ r.events = (tape ps).map Event.explicit ∧
      src = tape ps ++ r.rest := by
  rcases r with ⟨u,ev,suffix⟩
  cases u
  rw [NC4.Sidecar.run_iff,← NC4.Sidecar.stream_eq]
  change Walk cache (execute a os s) ev () ∧ src = stream true ev ++ suffix ↔
    ∃ ps, Reads a os s ps ∧ ev = (tape ps).map Event.explicit ∧ src = tape ps ++ suffix
  rw [execute_iff]
  constructor
  · rintro ⟨⟨ds,h,rfl⟩,eq⟩
    rw [explicit_stream] at eq
    exact ⟨ds,h,rfl,eq⟩
  · rintro ⟨ds,h,rfl,eq⟩
    exact ⟨⟨ds,h,rfl⟩,by rw [explicit_stream,eq]⟩

theorem execute_none : NC4.Sidecar.run cache true (execute a os s) src = none ↔ Halt a os s src := by
  rw [halt_iff]
  constructor
  · rintro no ⟨ds,suffix,h,eq⟩
    have yes := (execute_run (a := a) (os := os) (s := s) (src := src)
      ⟨(),(tape ds).map Event.explicit,suffix⟩).mpr ⟨ds,h,rfl,eq⟩
    rw [no] at yes
    contradiction
  · intro no
    cases eq : NC4.Sidecar.run cache true (execute a os s) src with
    | none => rfl
    | some r =>
      obtain ⟨ds,h,_,e⟩ := (execute_run r).mp eq
      exact (no ⟨ds,r.rest,h,e⟩).elim

/-! The four machine arms. The other kinds never use this field of
ReducedReader.Code. The separate I/T and delegation arms are unchanged. -/

def reader (f : Family) (e : Words) (b : Batch) :=
  execute (incoming f e b) (program f.spec) (start e b)

def continuation : Kind → Words → Batch → NC4.Sidecar.Plan Unit
  | .add_sub_lui_auipc_mop => reader .alu
  | .jump_branch_slt => reader .jump
  | .shift_binop => reader .shift
  | .mem_word_only => reader .mem
  | _ => fun _ _ => .reject

abbrev Logs := Nat → Option Standalone
def code (logs : Logs) : Code := ⟨continuation,logs⟩

def History (f : Family) (e : Words) (b : Batch) (ds : List Part) :=
  Reads (incoming f e b) (program f.spec) (start e b) ds

theorem selected (logs : Logs) (f : Family) :
    (code logs).continuation f.kind = reader f := by
  cases f <;> rfl

variable {f : Family} {e h expected : Words} {b : Batch} {logs : Logs}

theorem continuation_iff :
    Walk cache ((code logs).continuation f.kind e b) es () ↔
    ∃ ds, History f e b ds ∧ es = (tape ds).map Event.explicit := by
  rw [selected]
  exact execute_iff

theorem continuation_none :
    NC4.Sidecar.run cache true ((code logs).continuation f.kind e b) src = none ↔
    Halt (incoming f e b) (program f.spec) (start e b) src := by
  rw [selected]
  exact execute_none

theorem exact_history (ok : History f e b ps) :
    ps.map Part.op = program f.spec ∧
    (ps.map Part.op).filterMap Op.bits = WorkStops.CPU.Widths.ff09 f.kind ∧
    1154 + (tape ps).length = f.fixedWords + 8*pathsRead ps := by
  obtain ⟨ord,len⟩ := ordered ok
  change (tape ps).length = cost f.spec (program f.spec) + 8*pathsRead ps at len
  rw [ord,len,← Nat.add_assoc,(offsets f).2]
  exact ⟨rfl,(widths f).1,rfl⟩

def Op.noPath : Op → Bool
  | .auth .. => false
  | _ => true

theorem gkr_no_path (f : Family) : (gkrOps f.spec).all Op.noPath = true := by
  cases f <;> decide +kernel

theorem zero_paths {ds : List Part}
    (h : ∀ x ∈ ds, x.siblings = 0) : pathsRead ds = 0 := by
  induction ds with
  | nil => rfl
  | cons x ds ih =>
    have ht := ih (fun y hy => h y (List.mem_cons.mpr (.inr hy)))
    rw [pathsRead,List.map_cons,List.sum_cons,h x List.mem_cons_self]
    exact (Nat.zero_add _).trans ht

theorem gkr_cut (ok : History f e b ps) :
    ∃ front rest t, ps = front ++ rest ∧ front.map Part.op = gkrOps f.spec ∧
      1154 + (tape front).length = f.whirOffset ∧
      tape ps = tape front ++ tape rest ∧
      Reads (incoming f e b) whirOps t rest := by
  obtain ⟨us,vs,t,eq,ord,len,splitTape,tail⟩ :=
    cut (gkrOps f.spec) whirOps (a := incoming f e b) (s := start e b) (ps := ps) ok
  have n : pathsRead us = 0 := by
    apply zero_paths
    intro x hx
    have mem : x.op ∈ gkrOps f.spec := by rw [← ord]; exact List.mem_map.mpr ⟨x,hx,rfl⟩
    have no := List.all_eq_true.mp (gkr_no_path f) _ mem
    have atX : x ∈ ps := by rw [eq]; exact List.mem_append.mpr (.inl hx)
    obtain ⟨_,_,st,ns⟩ := part_shape ok x atX
    rw [ns]
    cases hOp : x.op <;> first | rfl | simp [hOp,Op.noPath] at no
  refine ⟨us,vs,t,eq,ord,?_,splitTape,tail⟩
  rw [len,n,Nat.mul_zero,Nat.add_zero]
  exact (offsets f).1

theorem front_length {k : Kind} (p : Front h k expected b) : b.reads.length = 1154 := by
  simp only [Batch.reads,Initial.reads,p.noTops,List.nil_append,List.length_append,
    p.width,p.memory,p.witness,p.nonce,p.length]

/-- Rebuild the complete machine from the field and transition facts.
In particular the final lookup and registered setup checks cannot be
moved into a caller-supplied continuation. -/
theorem machine_complete (logs : Logs)
    (p : Front h f.kind expected b) (ok : History f (externalWords h) b ps) :
    Walk cache (ReducedReader.machine (code logs) h f.kind expected)
      ((b.reads ++ tape ps).map Event.explicit) (factors [] b.init.memory b.evals) := by
  rcases b with ⟨⟨tops,u,m,w⟩,n,xs⟩
  have no : tops = [] := p.noTops
  subst tops
  let batch : Batch := ⟨⟨[],u,m,w⟩,n,xs⟩
  have body : Walk cache ((code logs).continuation f.kind (externalWords h) batch)
      ((tape ps).map Event.explicit) () :=
    continuation_iff.mpr ⟨ps,ok,rfl⟩
  have valid : (Gkr.lookupOK xs && u == expected) = true := by
    rw [Bool.and_eq_true,beq_iff_eq]
    exact ⟨p.lookups,p.identity⟩
  let post : Unit → NC4.Sidecar.Plan Piece := fun _ =>
    requireOK (Gkr.lookupOK xs && u == expected) (.done (factors [] m xs))
  have close : Walk cache (post ()) [] (factors [] m xs) := by
    dsimp only [post]
    rw [requireOK,ite_eq_left valid]
    exact .done _
  have tail := Whir.bind_join (k := post) body close
  rw [List.append_nil] at tail
  unfold ReducedReader.machine
  simp only [Batch.reads,Initial.reads,List.map_append,List.nil_append,List.append_assoc]
  refine read_iff.mpr ⟨u,_,p.width,rfl,read_iff.mpr ⟨m,_,p.memory,rfl,
    read_iff.mpr ⟨w,_,p.witness,rfl,read_iff.mpr ⟨n,_,p.nonce,rfl,?_⟩⟩⟩⟩
  have pow : Whir.work (Ledger.table .ff09 f.kind).work
      ((Batch.mk ⟨[],u,m,w⟩ n []).powSeed Blake.hashes h) = true := p.work
  rw [requireOK,ite_eq_left pow]
  exact fields_iff.mpr ⟨xs,_,p.length,p.fields,rfl,tail⟩

theorem machine_iff {p : Piece} :
    Walk cache (ReducedReader.machine (code logs) h f.kind expected) es p ↔
    ∃ batch ds, Front h f.kind expected batch ∧ History f (externalWords h) batch ds ∧
      es = (batch.reads ++ tape ds).map Event.explicit ∧
      p = factors [] batch.init.memory batch.evals := by
  constructor
  · intro w
    obtain ⟨x,tail,front,eq,body,out⟩ := machine_walk w
    obtain ⟨ds,ok,rfl⟩ := continuation_iff.mp body
    exact ⟨x,ds,front,ok,by rw [eq,List.map_append],out⟩
  · rintro ⟨batch,ds,front,ok,rfl,rfl⟩
    exact machine_complete logs front ok

theorem machine_none :
    NC4.Sidecar.run cache true (ReducedReader.machine (code logs) h f.kind expected) src = none ↔
    ¬ ∃ batch ds suffix, Front h f.kind expected batch ∧
      History f (externalWords h) batch ds ∧ src = (batch.reads ++ tape ds) ++ suffix := by
  constructor
  · rintro no ⟨batch,ds,suffix,front,ok,rfl⟩
    have yes := run_complete (machine_complete logs front ok) true suffix
    rw [explicit_stream,no] at yes
    contradiction
  · intro no
    cases eq : NC4.Sidecar.run cache true (ReducedReader.machine (code logs) h f.kind expected) src with
    | none => rfl
    | some r =>
      obtain ⟨w,source⟩ := NC4.Sidecar.run_sound eq
      obtain ⟨x,ds,front,ok,ev,_⟩ := machine_iff.mp w
      rw [← NC4.Sidecar.stream_eq,ev,explicit_stream] at source
      exact (no ⟨x,ds,r.rest,front,ok,source⟩).elim

/-- A deterministic inverse for the dense prefix. On a short tape
this expression still returns slices, but it cannot certify a Front. -/
def unpack (ws : Words) : Batch × Words :=
  let afterSetup := ws.drop 128
  let afterMemory := afterSetup.drop 128
  let afterWitness := afterMemory.drop 128
  let afterNonce := afterWitness.drop 2
  (⟨⟨[],ws.take 128,afterSetup.take 128,afterMemory.take 128⟩,
     afterWitness.take 2,afterNonce.take 768⟩,afterNonce.drop 768)

theorem unpack_front {k : Kind} (p : Front h k expected b) (suffix : Words) :
    unpack (b.reads ++ suffix) = (b,suffix) := by
  rcases b with ⟨⟨ts,u,m,w⟩,n,xs⟩
  have no : ts = [] := p.noTops
  subst ts
  have lu : u.length = 128 := p.width
  have lm : m.length = 128 := p.memory
  have lw : w.length = 128 := p.witness
  have ln : n.length = 2 := p.nonce
  have lx : xs.length = 768 := p.length
  simp only [unpack,Batch.reads,Initial.reads,List.nil_append,List.append_assoc,
    List.take_left' lu,List.drop_left' lu,List.take_left' lm,List.drop_left' lm,
    List.take_left' lw,List.drop_left' lw,List.take_left' ln,List.drop_left' ln,
    List.take_left' lx,List.drop_left' lx]

/-- A failed residual computation rules out *every* accepting split
of the full input. The premise requires no prior successful Front. -/
theorem tail_reject {rest : Words} (split : unpack src = (b,rest))
    (stop : Halt (incoming f (externalWords h) b) (program f.spec)
      (start (externalWords h) b) rest) :
    NC4.Sidecar.run cache true (ReducedReader.machine (code logs) h f.kind expected) src = none := by
  apply machine_none.mpr
  rintro ⟨batch,ds,suffix,front,ok,rfl⟩
  rw [List.append_assoc,unpack_front front,Prod.mk.injEq] at split
  obtain ⟨rfl,rfl⟩ := split
  exact (halt_iff.mp stop) ⟨ds,suffix,ok,rfl⟩

theorem tail_reject_count {i n : Nat} {before : Piece} {rest : Words}
    (split : unpack src = (b,rest))
    (stop : Halt (incoming f (externalWords h) b) (program f.spec)
      (start (externalWords h) b) rest) :
    many (fun _ _ => ReducedReader.machine (code logs) h f.kind expected) (n+1) i before src = none := by
  apply failed_step
  exact tail_reject split stop

/-- A proper prefix of any successful input fails even when it ends
inside a variable-size authentication path. -/
theorem truncated {A : Type} {p : NC4.Sidecar.Plan A} {x : A} {pre more : Words}
    (w : Walk cache p es x) (split : stream true es = pre ++ more) (ne : more ≠ []) :
    NC4.Sidecar.run cache true p pre = none := by
  cases eq : NC4.Sidecar.run cache true p pre with
  | none => rfl
  | some r =>
    obtain ⟨earlier,srcEq⟩ := NC4.Sidecar.run_sound eq
    rw [← NC4.Sidecar.stream_eq] at srcEq
    have left := run_complete earlier true (r.rest ++ more)
    have right := run_complete w true []
    rw [List.append_nil,split,srcEq,List.append_assoc,left] at right
    have bad : r.rest ++ more = [] := congrArg NC4.Sidecar.Receipt.rest (Option.some.inj right)
    cases more with
    | nil => exact (ne rfl).elim
    | cons w ws =>
      have impossible := congrArg List.length bad
      rw [List.length_append,List.length_cons,List.length_nil] at impossible
      omega

theorem failed_count {i n : Nat} {before : Piece}
    (bad : ¬ ∃ batch ds suffix, Front h f.kind expected batch ∧
      History f (externalWords h) batch ds ∧ src = (batch.reads ++ tape ds) ++ suffix) :
    many (fun _ _ => ReducedReader.machine (code logs) h f.kind expected) (n+1) i before src = none :=
  failed_step ((machine_none (logs := logs)).mpr bad)

/-! Existing parse and audit interfaces. Each concrete history is
attached to the indexed call, its actual header and its registered slot. -/

def Family.calls (body : Body) : Family → Calls
  | .alu => body.add
  | .jump => body.jump
  | .shift => body.shift
  | .mem => body.mem

def AllMachines (logs : Logs) (g : Frame) (q : Readout) : Prop :=
  ∀ (f : Family) (i : Nat) (x : Call Piece), (f.calls q.body)[i]? = some x →
    x.index = i ∧
    (∀ suffix, NC4.Sidecar.run cache true (ReducedReader.machine (code logs) (header g q.ext) f.kind
      (registered f.slot.val)) (stream true x.events ++ suffix) = some ⟨x.after,x.events,suffix⟩) ∧
    ∃ batch ds, Front (header g q.ext) f.kind (registered f.slot.val) batch ∧
      History f q.ext batch ds ∧ x.after = factors [] batch.init.memory batch.evals ∧
      x.events = (batch.reads ++ tape ds).map Event.explicit ∧
      (stream true x.events).take 1154 = batch.reads ∧
      (stream true x.events).drop 1154 = tape ds ∧
      (stream true x.events).length = f.fixedWords + 8*pathsRead ds ∧
      ∃ front rest t, ds = front ++ rest ∧
        (stream true x.events).take f.whirOffset = batch.reads ++ tape front ∧
        (stream true x.events).drop f.whirOffset = tape rest ∧
        Reads (incoming f q.ext batch) whirOps t rest

theorem all_machines {g : Frame} {q : Readout} (p : Parsed (code logs) g src q) :
    AllMachines logs g q := by
  intro fam i x atI
  have paths : Walks (fun _ _ => ReducedReader.machine (code logs) (header g q.ext) fam.kind
      (cap g fam.slot.val)) (fam.calls q.body) := by
    cases fam with
    | alu => exact p.loops.add
    | jump => exact p.loops.jump
    | shift => exact p.loops.shift
    | mem => exact p.loops.mem
  obtain ⟨z,path⟩ := paths
  obtain ⟨idx,w⟩ := call_index path atI
  rw [Nat.zero_add] at idx
  change Walk cache (ReducedReader.machine (code logs) (header g q.ext) fam.kind
    (cap g fam.slot.val)) x.events x.after at w
  rw [(registered_caps p.registeredPC fam.slot).1] at w
  obtain ⟨batch,ds,front,ok,ev,out⟩ := (machine_iff (f := fam)).mp w
  rw [header_external p.caps p.bank p.width] at ok
  have len := front_length front
  have eq : stream true x.events = batch.reads ++ tape ds := by rw [ev,explicit_stream]
  obtain ⟨us,vs,t,parts,_,size,words,rest⟩ := gkr_cut ok
  have off : (batch.reads ++ tape us).length = fam.whirOffset := by
    rw [List.length_append,len,size]
  have fullEq : stream true x.events = (batch.reads ++ tape us) ++ tape vs := by
    rw [eq,words,List.append_assoc]
  refine ⟨idx,run_complete w true,batch,ds,front,ok,out,ev,?_,?_,?_,us,vs,t,parts,?_,?_,rest⟩
  · rw [eq,List.take_left' len]
  · rw [eq,List.drop_left' len]
  · rw [eq,List.length_append,len]
    exact (exact_history ok).2.2
  · rw [fullEq,List.take_left' off]
  · rw [fullEq,List.drop_left' off]

theorem parse_machines {g : Frame} {q : Readout}
    (ok : ReducedReader.parse (code logs) g src = some q) :
    src = framed g q ∧ AllMachines logs g q ∧ Caps q.body ∧
    NC1.scan 4095 0 (q.cuts.bins.map Prod.snd) = some q.body.size := by
  have p := parse_iff.mp ok
  exact ⟨p.source,all_machines p,actual_caps p,exact_scan p⟩

theorem parse_none {g : Frame} :
    ReducedReader.parse (code logs) g src = none ↔ ¬ ∃ q, Parsed (code logs) g src q := by
  constructor
  · rintro no ⟨q,p⟩
    have yes := parse_iff.mpr p
    rw [no] at yes
    contradiction
  · intro no
    cases eq : ReducedReader.parse (code logs) g src with
    | none => rfl
    | some q => exact (no ⟨q,parse_iff.mp eq⟩).elim

theorem checked {parent child : Frame} {q : Readout} (rom : Loaded parent)
    (pass : check (code logs) parent child = some q) :
    Evidence (code logs) parent child q ∧ AllMachines logs child q ∧
    parent.call.input.tape = NC4.Sparse.bytesOf (framed child q) ∧
    OpeningTrace.reducedEnd (replaceCuts parent q) child = some parent.out := by
  have ev := ReducedReader.sound rom pass
  exact ⟨ev,all_machines ev.split,ev.bytes,ev.endEq⟩

/-- The counted read is only one input to the opening result. Keep
grounding, actual issue and the image hypothesis visible at this edge.
There is no sampling, filtering of trials or change to a budget here. -/
theorem audited_machines {C B : Type} {valid : Digest → Prop} {t : Trial Nat}
    {orig : Book} {q : Readout} {j : Inputs C B} {xs : List DispatchExit.Entry}
    (good : OpeningMass.Ground (ReleaseReadback.model valid)
      (OpeningTrace.install (book (code logs) orig j t.record.answer.wire.unified q) t))
    (origin : ∀ i, i ≤ t.record.answer.wire.unified+1 →
      orig.issued i (orig.frame i).call (orig.frame i).entry)
    (rom : ∀ i, i ≤ t.record.answer.wire.unified → Loaded (orig.frame i))
    (read : audit (code logs) orig j xs t = some q) :
    let r := t.record.answer.wire.unified
    let obs := book (code logs) orig j r q
    let u := OpeningTrace.install obs t
    (∀ i, i ≤ r+1 → OpeningTrace.Here obs i ∧ j.atCall i (orig.frame i).call) ∧
    Evidence (code logs) (orig.frame r) (orig.frame (r+1)) q ∧
    AllMachines logs (orig.frame (r+1)) q ∧
    Below (checks (ReleaseReadback.model valid) u) u.projected u.root (r+2) (r+2) ∧
    (∀ i : Fin 10, i.val < r+2 →
      OpeningMass.Pass (ReleaseReadback.model valid) u (OpeningMass.readback u) i) ∧
    ∃ N k, RetainedEpilogue.coreProfile u.record.answer r N ∧
      NC1.decode (u.projected.receipt (r+2)).wire = some (NC1.start,k) ∧
      0 < k ∧ r+3 ≤ 10 ∧ N ≤ 4095 ∧
      N = k + (components (layers u.projected (r+2) u.root)).length := by
  obtain ⟨here,ev,rest⟩ := ReducedReader.audited (valid := valid) (t := t) (a := orig)
    (v := code logs) (q := q) (j := j) (xs := xs) good origin rom read
  exact ⟨here,ev,all_machines ev.split,rest⟩

#print axioms tables
#print axioms same_draw
#print axioms gate_count
#print axioms ascend_count
#print axioms route_count
#print axioms duplicate
#print axioms round_sizes
#print axioms widths
#print axioms offsets
#print axioms every_query
#print axioms ordered
#print axioms part_shape
#print axioms auth_shape
#print axioms cut
#print axioms gather_iff
#print axioms resume_iff
#print axioms execute_iff
#print axioms accept_cons
#print axioms first_bad_field
#print axioms halt_iff
#print axioms execute_run
#print axioms execute_none
#print axioms selected
#print axioms continuation_iff
#print axioms continuation_none
#print axioms exact_history
#print axioms gkr_no_path
#print axioms zero_paths
#print axioms gkr_cut
#print axioms front_length
#print axioms machine_complete
#print axioms machine_iff
#print axioms machine_none
#print axioms unpack_front
#print axioms tail_reject
#print axioms tail_reject_count
#print axioms truncated
#print axioms failed_count
#print axioms all_machines
#print axioms parse_machines
#print axioms parse_none
#print axioms checked
#print axioms audited_machines

end Ledger.NativeAdaptiveOracle.Blocks.Concrete.ReducedReader.Continuation
