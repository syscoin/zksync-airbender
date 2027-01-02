import NativeWorkAppDenseWhir

/-!
The two virtual columns of the standalone circuit have no committed
leaves. Their claimed evaluations are determined by the least-significant
coordinate first interpolation used for the physical columns. The window
top is a separate constant in the RAM gate.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000
namespace Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAddress
open RetainedEpilogue RetainedEpilogue.Unified
open NativeSampler.Layer
open NC4.Sidecar (Word Words)
open Syscoin.BabyBear6.E39610A6
open Host.Tower (cast_limb model_mul)
open Reduction (model_add model_one inner dot)
attribute [local instance] pPrime quadFact cubicFact
noncomputable section

theorem numeral (n : Nat) : Host.Tower.decode (Whir.ofNat n) = (n : L) := by
  have h : (Ext.R : F) = Native.R := (cast_limb (2^32)).trans (by rfl)
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2 Whir.ofNat Whir.embed
  rw [Ext.packed_raw]
  simp [Host.Tower.norm,Host.Tower.interp,Native.triple_eq,Native.pair_eq,Ext.limb_val,
    cast_limb,h,Native.radix_ne_zero]

def bitCol (j x : Nat) : L := ↑(x / 2^j % 2)

private theorem modStep (x m : Nat) :
    x % (m*2) = x % m + (x/m % 2)*m := by
  have h : x % m + (x/m % 2)*m + (m*2)*(x/(m*2)) = x := by
    rw [← Nat.div_div_eq_div_mul, Nat.add_assoc,
      Nat.mul_comm (x/m % 2) m, Nat.mul_assoc m 2,
      ← Nat.mul_add, Nat.mod_add_div, Nat.mod_add_div]
  exact Nat.add_right_cancel ((Nat.mod_add_div x (m*2)).trans h.symm)

theorem window (x s k n : Nat) :
    (((x / 2^s % 2^n) * 2^k : Nat) : L) =
      ((List.range n).map fun i => bitCol (s+i) x * ((2^(k+i) : Nat) : L)).sum := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton,← ih,
      pow_succ,modStep,bitCol,Nat.add_comm k n]
    simp only [Nat.div_div_eq_div_mul,pow_add,
      Nat.add_mul,Nat.mul_assoc,Nat.cast_add,Nat.cast_mul]

theorem constant (p : List L) (z : L) : interp (fun _ => z) p = z := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [interp,ih]; ring

theorem select_bit (p : List L) (j : Nat) (h : j < p.length) :
    interp (fun bs => bitCol j (Weighted.index bs)) p = p[j]?.getD 0 := by
  induction p generalizing j with
  | nil => simp at h
  | cons a p ih =>
    cases j with
    | zero =>
      have z (bs : List Bool) : bitCol 0 (Weighted.index (false :: bs)) = 0 := by
        simp [bitCol,Weighted.index]
      have o (bs : List Bool) : bitCol 0 (Weighted.index (true :: bs)) = 1 := by
        simp only [bitCol,Weighted.index,pow_zero,Nat.div_one,Bool.toNat_true,
          show (2*Weighted.index bs + 1)%2 = 1 by omega,Nat.cast_one]
      rw [interp]
      simp only [z,o,constant,mul_zero,mul_one,zero_add]
      rfl
    | succ j =>
      have peel (b : Bool) (bs : List Bool) :
          bitCol (j+1) (Weighted.index (b::bs)) = bitCol j (Weighted.index bs) := by
        unfold bitCol
        rw [Weighted.index,pow_succ',← Nat.div_div_eq_div_mul,
          show (2*Weighted.index bs + b.toNat)/2 = Weighted.index bs by cases b <;> simp; omega]
      rw [interp]
      simp only [peel,ih j (Nat.lt_of_succ_lt_succ h),List.getElem?_cons_succ]
      ring

theorem linear (f g : List Bool → L) (c : L) (p : List L) :
    interp (fun bs => f bs + g bs * c) p = interp f p + interp g p * c := by
  induction p generalizing f g with
  | nil => rfl
  | cons a p ih =>
    rw [interp,interp,interp]
    rw [ih (fun bs => f (false::bs)) (fun bs => g (false::bs)),
      ih (fun bs => f (true::bs)) (fun bs => g (true::bs))]
    ring

theorem window_value (s k n : Nat) (p : List L) (h : s+n ≤ p.length) :
    interp (fun bs => (((Weighted.index bs / 2^s % 2^n) * 2^k : Nat) : L)) p =
      ((List.range n).map fun i => p[s+i]?.getD 0 * ((2^(k+i) : Nat) : L)).sum := by
  simp only [window]
  induction n with
  | zero => simp [constant]
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    rw [linear (fun bs => ((List.range n).map fun i =>
      bitCol (s+i) (Weighted.index bs) * ((2^(k+i) : Nat) : L)).sum)
      (fun bs => bitCol (s+n) (Weighted.index bs)),ih (by omega),select_bit p (s+n) (by omega)]

theorem linear_dot (point : List Ext.Elem) (k : Nat) :
    Host.Tower.decode (Ext.dot point
      ((List.range point.length).map (fun i => Whir.ofNat (2^(k+i))))) =
    ((List.range point.length).map fun i =>
      (point.map Host.Tower.decode)[i]?.getD 0 * ((2^(k+i) : Nat) : L)).sum := by
  rw [inner,Reduction.dot]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp only [List.length_map,List.length_range] at hi
    simp [List.getElem_zip,numeral,hi]

theorem interp_congr {p : List L} {f g : List Bool → L}
    (same : ∀ bs : List Bool, bs.length = p.length → f bs = g bs) :
    interp f p = interp g p := by
  induction p generalizing f g with
  | nil => exact same [] rfl
  | cons x p ih =>
    rw [interp,interp]
    exact congrArg₂ (· + ·)
      (congrArg ((1-x) * ·) (ih fun bs h => same (false::bs) (by simp [h])))
      (congrArg (x * ·) (ih fun bs h => same (true::bs) (by simp [h])))

def low (bs : List Bool) : L := ↑(4 * Weighted.index bs % 65536)
def high (bs : List Bool) : L := ↑(Weighted.index bs / 16384)

theorem low_value (p : List L) (h : p.length = 24) :
    interp low p = ((List.range 14).map fun i =>
      p[i]?.getD 0 * ((2^(2+i) : Nat) : L)).sum := by
  have eq (x : Nat) : 4*x % 65536 = x%2^14*2^2 := by omega
  rw [show low = (fun bs => (↑(4 * Weighted.index bs % 65536) : L)) from rfl]
  simpa only [eq,pow_zero,Nat.div_one,Nat.zero_add] using
    window_value 0 2 14 p (by omega)

theorem high_value (p : List L) (h : p.length = 24) :
    interp high p = ((List.range 10).map fun i =>
      p[14+i]?.getD 0 * ((2^i : Nat) : L)).sum := by
  have aux := window_value 14 0 10 p (by omega)
  simp only [pow_zero,Nat.mul_one,Nat.zero_add] at aux
  rw [← aux]
  apply interp_congr
  intro bs n
  have lt := Weighted.bound bs
  rw [n,h] at lt
  unfold high
  congr 1
  omega

private theorem same_value {x y : Ext.Elem} (h : x.raw = y.raw) :
    Host.Tower.decode x = Host.Tower.decode y := by
  unfold Host.Tower.decode Ext.fst2 Ext.snd2 Ext.trd2
  rw [h]

/-- Checked evaluations agree at arbitrary extension-field coordinates.
Neither address column needs a committed leaf or a distinct top. -/
theorem virtual_columns {point : List Ext.Elem} {xs : Words}
    (ok : DenseWhir.virtual point xs = true) :
    point.length = 24 ∧
    Host.Tower.decode (Ext.get xs 32) = interp low (point.map Host.Tower.decode) ∧
    Host.Tower.decode (Ext.get xs 33) = interp high (point.map Host.Tower.decode) := by
  simp only [DenseWhir.virtual,Bool.and_eq_true,beq_iff_eq,Ext.equal,List.ofFn_inj] at ok
  obtain ⟨⟨len,lo⟩,hi⟩ := ok
  have h : (point.map Host.Tower.decode).length = 24 := by rw [List.length_map,len]
  refine ⟨len,?_,?_⟩
  · rw [same_value lo,linear_dot,low_value _ h,List.length_take,len,Nat.min_eq_left (by decide)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i mem
    have lt := List.mem_range.mp mem
    rw [List.map_take,List.getElem?_take_of_lt lt]
  · rw [same_value hi,linear_dot,high_value _ h,List.length_drop,len]
    simp only [List.map_drop,List.getElem?_drop,Nat.zero_add,show 24 - 14 = 10 from rfl]

def physical (d : Masks.Jobs) (c : Nat) (bs : List Bool) : L :=
  Native.liftWord (MemoryCells.raw ((d 6).read c (Weighted.index bs)).toNat).val

def Opens (d : Masks.Jobs) (point : List Ext.Elem) (xs : Words) (c : Nat) :=
  Host.Tower.decode (Ext.get xs c) = interp (physical d c) (point.map Host.Tower.decode)

private theorem add_scaled (f g : List Bool → L) (c : L) (p : List L) :
    interp (fun bs => f bs + c * g bs) p = interp f p + c * interp g p := by
  simpa only [mul_comm c] using linear f g c p

private theorem add_constant (f : List Bool → L) (c : L) (p : List L) :
    interp (fun bs => f bs + c) p = interp f p + c := by
  simpa only [mul_one,constant] using linear f (fun _ => c) 1 p

def coord (e : Words) (i : Nat) : L := Host.Tower.decode (Ext.get e i)
def upper (tops : Words) (k : Nat) (bs : List Bool) : L :=
  high bs + ↑((tops[k]?.getD 0) <<< 10).toNat

def address (tops e : Words) (k : Nat) (bs : List Bool) : L :=
  coord e 6 + 1 + coord e 0 * low bs + coord e 1 * upper tops k bs

theorem base_value {point : List Ext.Elem} {xs tops : Words}
    (ok : DenseWhir.virtual point xs = true) (top : Masks.TopOK tops = true)
    (e : Words) (k : Fin 8) :
    Host.Tower.decode (DenseWhir.ram tops e xs k.val false) =
      interp (address tops e k.val) (point.map Host.Tower.decode) := by
  obtain ⟨_,lo,hi⟩ := virtual_columns ok
  have ht : (atWord tops k.val).toNat * 1024 = ((tops[k.val]?.getD 0) <<< 10).toNat := by
    simp only [Masks.TopOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at top
    have lt : k.val < tops.length := top.1.symm ▸ k.isLt
    rw [Nat.mul_comm]
    refine (MemoryCells.address_exact 0 (tops[k.val]?.getD 0) ?_).1.symm
    rw [MemoryCells.window_layout.2.2.2.2.2,List.getElem?_eq_getElem lt,Option.getD_some]
    exact top.2 _ (List.getElem_mem lt)
  have two : Ext.group 2 e = [Ext.get e 0,Ext.get e 1] := rfl
  simp only [DenseWhir.ram,Bool.false_eq_true,↓reduceIte,model_add,model_one,inner,two,
    List.map_cons,List.map_nil,Reduction.dot,List.zip_cons_cons,List.zip_nil_left,
    List.sum_cons,List.sum_nil,add_zero,lo,hi,numeral,ht]
  change _ = interp (fun bs => coord e 6 + 1 + coord e 0 * low bs +
    coord e 1 * (high bs + ↑((tops[k.val]?.getD 0) <<< 10).toNat)) _
  rw [add_scaled (fun bs => coord e 6 + 1 + coord e 0 * low bs)
    (fun bs => high bs + ↑((tops[k.val]?.getD 0) <<< 10).toNat),
    add_scaled (fun _ => coord e 6 + 1) low,constant,add_constant]
  unfold coord
  ring

private theorem data_dot (e xs : Words) (k : Nat) :
    Host.Tower.decode (Ext.dot (Ext.group 4 (e.drop 12))
      ([2,3,0,1].map fun j => Ext.get xs (4*k+j))) =
    coord e 2 * coord xs (4*k+2) + coord e 3 * coord xs (4*k+3) +
    coord e 4 * coord xs (4*k+0) + coord e 5 * coord xs (4*k+1) := by
  have bank (j : Nat) : Ext.get (e.drop 12) j = Ext.get e (2+j) := by
    unfold Ext.get
    apply congrArg Ext.packed
    funext i
    simp only [atWord,List.getElem?_drop]
    congr 2
    omega
  have four : Ext.group 4 (e.drop 12) = [Ext.get e 2,Ext.get e 3,Ext.get e 4,Ext.get e 5] := by
    change [Ext.get (e.drop 12) 0,Ext.get (e.drop 12) 1,Ext.get (e.drop 12) 2,
      Ext.get (e.drop 12) 3] = _
    rw [bank,bank,bank,bank]
  simp only [four,inner,Reduction.dot,List.map_cons,List.map_nil,
    List.zip_cons_cons,List.zip_nil_left,List.sum_cons,List.sum_nil,add_zero,coord,add_assoc]

/-- The initial RAM factor depends solely on the two virtual values
and a top word. The teardown additionally needs four physical columns
in the order 2, 3, 0, 1 within its window. -/
theorem ram_value {point : List Ext.Elem} {xs tops : Words}
    (ok : DenseWhir.virtual point xs = true) (top : Masks.TopOK tops = true)
    (e : Words) (d : Masks.Jobs) (k : Fin 8) (teardown : Bool)
    (columns : teardown = true → ∀ j : Fin 4, Opens d point xs (4*k.val+j.val)) :
    Host.Tower.decode (DenseWhir.ram tops e xs k.val teardown) =
      interp (fun bs => Products.inlineWord d tops e (Weighted.index bs) k.val (!teardown))
        (point.map Host.Tower.decode) := by
  cases teardown with
  | false => exact base_value ok top e k
  | true =>
    let z := point.map Host.Tower.decode
    let m := fun j => physical d (4*k.val+j)
    let a := address tops e k.val
    let b := fun bs => a bs + coord e 2 * m 2 bs
    let c := fun bs => b bs + coord e 3 * m 3 bs
    let f := fun bs => c bs + coord e 4 * m 0 bs
    change Host.Tower.decode (Ext.add (DenseWhir.ram tops e xs k.val false)
      (Ext.dot (Ext.group 4 (e.drop 12)) ([2,3,0,1].map fun j => Ext.get xs (4*k.val+j)))) =
      interp (fun bs => f bs + coord e 5 * m 1 bs) z
    rw [model_add,base_value ok top,data_dot,add_scaled f (m 1)]
    unfold f
    rw [add_scaled c (m 0)]
    unfold c
    rw [add_scaled b (m 3)]
    unfold b
    rw [add_scaled a (m 2)]
    have hit (j : Nat) (h : j < 4) : coord xs (4*k.val+j) = interp (m j) z :=
      columns rfl ⟨j,h⟩
    rw [hit 2 (by decide),hit 3 (by decide),hit 0 (by decide),hit 1 (by decide)]
    simp only [a,z,add_assoc]

def reference (d : Masks.Jobs) (tops e : Words) (point : List Ext.Elem) : List L :=
  let gate := fun k t =>
    interp (fun bs => Products.inlineWord d tops e (Weighted.index bs) k (!t))
      (point.map Host.Tower.decode)
  (List.range 4).flatMap fun j =>
    [false,true].map fun t => gate (2*j) t * gate (2*j+1) t

theorem eight {point : List Ext.Elem} {xs tops : Words}
    (ok : DenseWhir.virtual point xs = true) (top : Masks.TopOK tops = true)
    (e : Words) (d : Masks.Jobs) (columns : ∀ i : Fin 32, Opens d point xs i.val) :
    (DenseWhir.gates 8 tops e xs).map Host.Tower.decode = reference d tops e point := by
  simp only [DenseWhir.gates,show ¬(8 : Nat) = 2 by decide,show ¬(8 : Nat) = 4 by decide,
    ↓reduceIte,List.map_flatMap,reference]
  apply List.flatMap_congr
  intro j hj
  have bound := List.mem_range.mp hj
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,model_mul]
  have atIndex (i : Nat) (h : i < 8) :=
    ram_value ok top e d ⟨i,h⟩ t (fun _ k => columns ⟨4*i+k.val,by omega⟩)
  exact congrArg₂ (· * ·) (atIndex (2*j) (by omega)) (atIndex (2*j+1) (by omega))

def combine (xs : List L) (a : L) : L := xs.foldr (fun x y => x + y*a) 0

theorem model_horner (xs : List Ext.Elem) (a : Ext.Elem) :
    Host.Tower.decode (Ext.horner xs a) =
      combine (xs.map Host.Tower.decode) (Host.Tower.decode a) := by
  induction xs with
  | nil => exact Reduction.model_zero
  | cons x xs ih =>
    change Host.Tower.decode (Ext.add x (Ext.mul (Ext.horner xs a) a)) = _
    rw [model_add,model_mul,ih]
    rfl

open Blocks.Concrete
attribute [local irreducible] Blake.hashes Statement.hash

def last := DenseGkr.Kind.standard 8 34
def earlier := (List.range 20).map (fun j => DenseGkr.Kind.product (4+j)) ++
  [.standard 2 4,.standard 4 8]

theorem checked_last {tops e : Words} {a b : DenseGkr.State}
    (ok : DenseWhir.checkedLayer tops e a last = some b) :
    ∃ m, DenseGkr.consume Blake.hashes a.layer.point a.layer.seed a.layer.request a.rest = some m ∧
      let xs := m.rest.tape.take 204
      DenseGkr.fields xs 204 = true ∧ b.layer.point = m.point ∧
      b.layer.claims = Ext.group 34 xs ∧ DenseWhir.virtual m.point xs = true ∧
      (Ext.mul (Ext.horner (DenseWhir.gates 8 tops e xs) a.layer.base) m.req.weight).raw =
        m.req.claim.raw := by
  obtain ⟨good,run⟩ := DenseWhir.layer_checked ok
  simp only [DenseGkr.runLayer,Bind.bind,Option.bind_eq_some_iff,pure,guard] at run
  obtain ⟨_,_,m,walk,_,f,layer,tr,r,_,eq⟩ := run
  split at f <;> try contradiction
  rename_i valid
  change some _ = some layer at tr
  cases tr
  cases eq
  refine ⟨m,walk,valid,rfl,rfl,?_⟩
  simp only [last,DenseWhir.standard,walk,Id.run,pure,
    bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Ext.equal,beq_iff_eq,List.ofFn_inj] at good
  exact ⟨good.2,good.1⟩

/-- A disagreement at this last standard layer has to appear in the
physical columns. This alternative does not assume those openings. -/
theorem terminal_columns {tops e : Words} {a b : DenseGkr.State}
    (ok : DenseWhir.checkedLayer tops e a last = some b)
    (top : Masks.TopOK tops = true) (d : Masks.Jobs) :
    ∃ m, DenseGkr.consume Blake.hashes a.layer.point a.layer.seed a.layer.request a.rest = some m ∧
      let xs := m.rest.tape.take 204
      DenseGkr.fields xs 204 = true ∧ b.layer.point = m.point ∧
      b.layer.claims = Ext.group 34 xs ∧ DenseWhir.virtual m.point xs = true ∧
      ((∃ i : Fin 32, ¬ Opens d m.point xs i.val) ∨
        Host.Tower.decode m.req.claim =
          combine (reference d tops e m.point) (Host.Tower.decode a.layer.base) *
            Host.Tower.decode m.req.weight) := by
  obtain ⟨m,walk,fields,point,claims,v,eq⟩ := checked_last ok
  refine ⟨m,walk,fields,point,claims,v,?_⟩
  by_cases opened : ∀ i : Fin 32, Opens d m.point (m.rest.tape.take 204) i.val
  · right
    rw [← same_value eq,model_mul,model_horner,eight v top e d opened]
  · exact .inl (not_forall.mp opened)

theorem from_replay {v : View} {e ref tape calls reads actions : Words} {u : DenseWhir.Fold}
    (ok : DenseWhir.replay v e ref tape calls reads actions = some u) :
    ∃ a s b f lo hi,
      DenseGkr.begin? v e ref ⟨0,tape,calls,0,reads,actions⟩ = some a ∧
      earlier.foldlM (DenseWhir.checkedLayer v.tops e) a = some s ∧
      DenseWhir.checkedLayer v.tops e s last = some b ∧
      tape[136]? = some lo ∧ tape[137]? = some hi ∧
      DenseWhir.begin? v e lo hi b = some f ∧
      f.z = b.layer.point ∧ f.claim = Ext.dot (b.layer.claims.take 32) f.gamma ∧
      DenseWhir.schedule.foldlM DenseWhir.round f = some u := by
  have pl : DenseGkr.plan = earlier ++ [last] := rfl
  simp only [DenseWhir.replay,DenseWhir.front,pl,List.foldlM_append,
    Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨b,⟨a,entry,s,steps,final⟩,lo,l,hi,h,f,begin',tail⟩ := ok
  refine ⟨a,s,b,f,lo,hi,entry,steps,?_,l,h,begin',?_,?_,tail⟩
  · simp only [List.foldlM_cons,List.foldlM_nil,Bind.bind,pure,Option.bind_eq_some_iff] at final
    obtain ⟨_,h,eq⟩ := final
    exact h.trans eq
  all_goals
    simp only [DenseWhir.begin?,Bind.bind,Option.bind_eq_some_iff,pure] at begin'
    obtain ⟨_,_,⟨_,_⟩,_,result⟩ := begin'
    cases result
    rfl

#print axioms numeral
#print axioms window
#print axioms constant
#print axioms select_bit
#print axioms linear
#print axioms window_value
#print axioms linear_dot
#print axioms interp_congr
#print axioms low_value
#print axioms high_value
#print axioms virtual_columns
#print axioms base_value
#print axioms ram_value
#print axioms eight
#print axioms model_horner
#print axioms checked_last
#print axioms terminal_columns
#print axioms from_replay
end
end Ledger.NativeAdaptiveOracle.WorkStops.Emission.CommitmentBook.App.DenseAddress
