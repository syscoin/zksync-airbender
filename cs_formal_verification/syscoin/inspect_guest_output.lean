import GuestBridge

/-!
SYSCOIN. Registered 5757 synthetic batches. Fields, prior CPU register
values and typed receipt expectations are separate test inputs. These are
the SHA256 identifiers of data-only.zip, riscv/summary.json and the NC4
acceptance manifest, respectively.
75605b8dae04b4acb6c05483b342abf2926e3dd1b64d9ee141c6d2e0a85a03b2
7eda3fd1795c7d4245daf05f52320fb3a22bb636cabc93de2efdfc3c2e715479
8b4ed048088b7aeb581256f760fe132e906822433dc2feb7b12bf1f32055eed5

The driver uses a synthetic RAM fixture at the exact exit tail. It does
not connect these states to the first three instructions run at PC zero.
-/
set_option autoImplicit false
open V33 V33.Guest V33.Guest.Exit NativeChain NativeChain.Boundary

private def h (n : BitVec 256) : Hash := fun i => (be 32 n.toNat)[i.val]'(by simp)

private def job1 : Job where
  batch := {
    prior := h 0xd373df44666f2f014bb091ff669144ead67500b5d29ad19952543d8b0ef94eff
    next := h 0x8083eb85f85f2ebcc35339f6a977d2461bea173cf52d2f7601362e2f825bb0bb
    firstTime := 1797229291
    lastTime := 1797229291
    da := h 0xf169d6bfca2d28bbb7e4ee14ec87cabd3e3f5ae90e56c4dfd9372dbf0f70c4f7
    countL1 := 0
    countL2 := 1
    priority := h 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470
    logs := h 0xbd9c5ad646f081b498d92c84bd72f647ccc2a5a5e3ca51b29ddba49b4d6220fa
    upgrade := h 0x26316c94801a5ddc03628b460ffa40d02422e58fda01d69212a847d7e516ffff
    interop := h 0 }
  statement := be 32 0xdf1402804bc83509b549868930d020e63e0f672e25bc66e1bd472b4d85979703
  cpu := [0x800214df, 0x0935c84b, 0x898649b5, 0xe620d030,
          0x2e670f3e, 0xe166bc25, 0x4d2b47bd, 0x03979785] ++ List.replicate 8 0
  receipt := be 33 0x027c1a8fc77c6e94bbf8c01dd92115fa61fb5253727c9882971b0cd46c1085b276

private def job2 : Job where
  batch := {
    prior := h 0x8083eb85f85f2ebcc35339f6a977d2461bea173cf52d2f7601362e2f825bb0bb
    next := h 0x8abc40d74fbc5a80909fd64bf9f2e7e02432a9ac6ca65b5fc4a8aa162838c953
    firstTime := 1797229311
    lastTime := 1797229311
    da := h 0x2f690c429d254336272da51d1a5135091281b211029d4bc6436c1292f3f3d609
    countL1 := 2
    countL2 := 2
    priority := h 0x50b9e28d13e535354fb4c61fc7ba0662539ccf7015c7e341c4acb6f7477f220c
    logs := h 0x0fb291a9e89e09940383c3ec42ab34fca67f668aadd8f8b65f926e9b1037997c
    upgrade := h 0
    interop := h 0 }
  statement := be 32 0xd3f04734a696b361c7bb2ed7408c5973ed815e34c1b6b2f1863516bc03295bfe
  cpu := [0x3447f0d3, 0x61b396a6, 0xd72ebbc7, 0x73598c40,
          0x345e81ed, 0xf1b2b6c1, 0xbc163586, 0xfe5b2903] ++ List.replicate 8 0
  receipt := be 33 0x02e1046eaa1f0a26985c8175ead2641dbf3c06f2eb553dccd1d69dcbff4fe7d71f

private def expect (ok : Bool) (description : String) : IO Unit := do
  unless ok do throw (IO.userError description)

private def fixture (image : ByteArray) (v : Buf) : RV.State where
  pc := enter
  regFile := fun i => if i == 5 then 0x400000 else if i == 6 then 0x400040 else 0xdeadbeef
  rom := Group4.Guest.rom image
  mem := fun a => if a.toNat < 0x400000 then 0 else v[a.toNat-0x400000]?.getD 0
  input := [123,456]

private def runOne (image : ByteArray) (j : Job) : IO Unit := do
  let s := fixture image (j.statement ++ List.replicate 48 0)
  let some t := run 31 s | throw (IO.userError "Exit tail did not complete")
  expect (checkOutput j t && t.input == s.input) "Statement, CPU words, receipt, PC or tape"
  let visible := fun (u : RV.State) => (List.range 32).map fun i => u.getReg (BitVec.ofNat 5 i)
  let a := visible t
  expect ((a.take 10 ++ a.drop 26).all (· == 0)) "Clear and counter ABI"
  let some u := run 2 t | throw (IO.userError "Success loop failed")
  expect (u.pc == halt && visible u == a && u.input == t.input) "Loop changed output"
  expect (!(checkOutput j { t with pc := enter })) "Wrong PC"
  expect (!(checkOutput {j with statement := j.statement.reverse} t)) "Reversed statement"
  expect (!(checkOutput {j with cpu := j.cpu.set 0 0} t)) "Different CPU result"
  let badKey := typed (keccak (j.statement ++ List.ofFn key))
  expect (!(checkOutput {j with receipt := badKey} t)) "Reversed receipt inputs"
  let changed := { j.batch with lastTime := j.batch.lastTime + 1 }
  expect (!(checkOutput {j with batch := changed} t)) "Different timestamp"
  let bad := { s with regFile := fun r => if r == 5 then 0x400001 else s.regFile r }
  expect ((run 31 bad).isNone) "Unaligned buffer loaded"
  let dirty := fixture image (j.statement ++ [1] ++ List.replicate 47 0)
  let some w := run 31 dirty | throw (IO.userError "Padding control did not run")
  expect (!(checkOutput j w)) "Nonzero padding"

private def keccakTests : List (Nat × Nat) := [
  (0, 0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470),
  (1, 0xbc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a),
  (135, 0x29e3704feeca7fb9ba229f0fa04d9b36449cf3ad6e1d85d9cfff3a10df9abc3e),
  (136, 0x3a5912a7c5faa06ee4fe906253e339467a9ce87d533c65be3c15cb231cdb25f9),
  (137, 0xbee7fbb405cb0d91a8775e338c4a5e4b5d6b2d051f687fa942043cffdc73bd28),
  (272, 0xa8005c7a3125b6c3629b4181eca54d18721e41fef639718d205beb00b366ed7d)]

def main (args : List String) : IO Unit := do
  let [path, dest] := args | throw (IO.userError "Expected app.bin and scratch directory")
  IO.FS.writeFile (dest ++ "/guest.rust") (Source.rust Source.layout)
  IO.FS.writeFile (dest ++ "/guest.era") (Source.era Source.layout)
  for (size, k) in keccakTests do
    expect (List.ofFn (keccak (List.replicate size 0)) == be 32 k) s!"Keccak length {size}"
  let image ← IO.FS.readBinFile path
  expect (atPC (Group4.Guest.rom image) enter 32 == code) "Unexpected exit sequence"
  let some early := run 3 (boot image []) | throw (IO.userError "Boot failed")
  expect (early.pc == 12 && !successPC early) "Boot target"
  expect (List.ofFn job1.batch.next == List.ofFn job2.batch.prior) "Batch continuity"
  for j in [job1,job2] do runOne image j
  IO.println "PASS 6 Keccak vectors, 3 boot instructions, 2 synthetic exit tails and 14 controls"
