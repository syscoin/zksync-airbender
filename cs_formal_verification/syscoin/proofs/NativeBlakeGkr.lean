import NativeBlakeSource
import NativeWhirValues

/-! SYSCOIN. Read projection of the emitted Blake delegation. Shared
GKR.rounds handles dynamic normalization, tail recovery and the zero-
weight case. Final polynomial and cache relations are value-only guards. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace RetainedEpilogue.Unified.Delegation
open NC4.Sidecar (Word Words Event Plan Walk stream)
open NC4.Sidecar.Setup (Cache)
open Ext
open Gkr (Layer Request Segment EndRounds Config Output Checks)
variable {A : Type}

def starts (h : Hashes) (header : Words) (k : Batch → Plan A) : Plan A :=
  readN capWords fun setup =>
  readN capWords fun memory =>
  readN capWords fun witness =>
  let p : Initial := ⟨[],setup,memory,witness⟩
  readN 2 fun nonce =>
  requireOK (Whir.work dimensions.lookupBits ((Batch.mk p nonce []).powSeed h header)) <|
  readFields evalWords fun xs => k ⟨p,nonce,xs⟩

def base (h : Hashes) (seed : Seed) (evals : Words) : Layer :=
  let blocks := Gkr.draw h seed 4
  let raw := (blocks.1.take 30).map reduceRaw
  let point := group 4 raw
  let eq := eqs point
  let claims := (List.range 6).map fun i => dot (group 16 (evals.drop (96*i))) eq
  ⟨blocks.2,point,claims,get raw 4⟩

def reducedCheck (i : Nat) (r : Elem) (q : Request) (ws : Words) :=
  let lanes := if i = 8 then [2,3,4,5,0,1] else List.range 6
  let a := fun j => get ws (2*lanes[j]?.getD 0)
  let b := fun j => get ws (2*lanes[j]?.getD 0 + 1)
  let claims := (List.range 6).map fun j =>
    if j = 2 ∨ j = 4 then add (mul (a j) (b (j+1))) (mul (b j) (a (j+1)))
    else mul (a j) (b j)
  equal (mul (horner claims r) q.weight) q.claim

def reduceLayer (h : Hashes) (m : EndRounds) (ws : Words) : Layer :=
  let ch := Gkr.draw h (h.chain m.seed ws) 2
  let raw := (ch.1.take 12).map reduceRaw
  let last := get raw 0
  let eq := eqs [last]
  let claims := (List.range 6).map fun j => dot (group 2 (ws.drop (12*j))) eq
  ⟨ch.2,last :: m.point,claims,get raw 1⟩

def mainLayer (h : Hashes) (c : Config) (m : EndRounds) (ws : Words) : Layer :=
  let seed := h.chain m.seed ws
  let batch := get ((List.ofFn seed).map reduceRaw) 0
  let unplaced := group (c.regular+c.extra) ws
  let claims := if c.idx = 0 then
      let a := unplaced.toArray
      placement.map (fun i => a[i]?.getD zero)
    else unplaced
  ⟨seed,m.point,claims,batch⟩

structure Level where
  degree : Nat
  config : Config
  reducing : Bool

def levels : List Level :=
  reductions.map (fun (i,k) => ⟨k,⟨i,12,0,6,6⟩,true⟩) ++
    mains.map (fun c => ⟨dimensions.traceLog,c,false⟩)

def stage (h : Hashes) (g : Checks) (z : Level) (s : Layer) (k : Segment → Plan A) :=
  let c := z.config
  requireOK (s.point.length == z.degree && s.claims.length == c.inputs) <|
  Gkr.rounds h s.point s.seed s.request fun m =>
  readFields (c.regular*6) fun xs =>
  requireOK (if z.reducing then reducedCheck c.idx s.base m.req xs else g.finalStep c.idx s m xs) <|
  readFields (c.extra*6) fun ys =>
  let next := if z.reducing then reduceLayer h m xs else mainLayer h c m (xs ++ ys)
  requireOK (z.reducing || g.cached c.idx next) <|
  k ⟨next,m.calls⟩

def stages (h : Hashes) (g : Checks) : List Level → Layer → (Segment → Plan A) → Plan A
  | [],s,k => k ⟨s,[]⟩
  | c::cs,s,k => stage h g c s fun head =>
    stages h g cs head.layer fun tail => k ⟨tail.layer,head.calls ++ tail.calls⟩

def interpolate (r a b : Elem) := add a (mul (sub b a) r)

/-- Each committed set is packed independently. Padding is local to one
set, so a final odd memory claim cannot consume a witness column. -/
def merge (a : Array Elem) (x y : Elem) (off len : Nat) :=
  (List.range ((len+3)/4)).map fun i =>
    let atCol := fun j => if j < len then a[off+j]?.getD zero else zero
    interpolate y (interpolate x (atCol (4*i)) (atCol (4*i+1)))
      (interpolate x (atCol (4*i+2)) (atCol (4*i+3)))

def pack (s : Layer) (x y : Elem) :=
  let a := s.claims.toArray
  merge a x y 0 225 ++ merge a x y 225 538 ++ merge a x y 763 6

theorem packed_size (s : Layer) (x y : Elem) : (pack s x y).length = 194 := by
  simp only [pack,merge,List.length_append,List.length_map,List.length_range]

def close (h : Hashes) (evals : Words) (m : Segment) (k : Output → Plan A) :=
  let coords := Gkr.draw h (h.hash (List.ofFn m.layer.seed)) 2
  let raw := (coords.1.take 12).map reduceRaw
  let x := get raw 0
  let y := get raw 1
  let claims := pack m.layer x y
  let point := m.layer.point ++ [x,y]
  readN 2 fun nonce =>
  let seed := Gkr.proofSeed h coords.2 nonce
  requireOK (Whir.work dimensions.batchingBits seed) <|
  requireOK ([32,64].all (Gkr.identityOK evals)) <|
  k ⟨seed,point,claims,Whir.afterPow seed,Gkr.rangeProduct evals 0,
    Gkr.rangeProduct evals 16,one,one,m.calls⟩

abbrev Gates := Words → Initial → Words → Checks

def gkr (h : Hashes) (g : Gates) (header : Words) (k : Initial → Output → Plan A) :=
  starts h header fun b =>
  let checks := g (externalWords header) b.init (b.challenges h header)
  stages h checks levels (base h (b.nextSeed h header) b.evals) fun m =>
    close h b.evals m (k b.init)

#print axioms packed_size
end RetainedEpilogue.Unified.Delegation
