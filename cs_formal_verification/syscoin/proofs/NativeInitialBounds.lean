import NativeInitialProducts

/-! SYSCOIN. Header positions and raw-vs-numeric conversion are independent
of the composition of earlier or later verifier calls. The field arithmetic
here uses the existing Ext6 model. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace RetainedEpilogue.Unified.Statement
open NC4.Sidecar (Word Words)
open NC4.Sidecar.Coef (valid)
open Ext
variable {hdr : Words}

theorem split_word (w : Word) :
    (halves w).1 < 65536 ∧ (halves w).2 < 65536 ∧
    (halves w).1 + 65536 * (halves w).2 = w.toNat := by
  have hw := w.isLt
  unfold halves
  dsimp only
  omega

theorem conversion (w : Word) :
    ((timestampLimb w) 0).toNat = (w.toNat * R) % prime ∧
    (∀ j : Fin 6, j.val ≠ 0 → (timestampLimb w) j = 0) := by
  rw [timestampLimb,numeral,packed_raw]
  refine ⟨?_,fun j nz => by simp only [nz,↓reduceIte]⟩
  change (limb ((reduceRaw w).toNat * R)).toNat = _
  rw [limb_val,(reduce_raw w).1,Nat.mod_mul_mod]

theorem montgomery (n : Nat) :
    ((n % prime) * ((R * R) % prime) * Rinv) % prime = (n * R) % prime := by
  have h : (R * R % prime) * Rinv % prime = R := by decide +kernel
  rw [Nat.mul_assoc,←Nat.mul_mod_mod, h,Nat.mod_mul_mod]

theorem header_cells (len : hdr.length = 271) (i : Fin 32) :
    128 + 3*i.val + 2 < 224 ∧ 226 < hdr.length ∧
    hdr[128+3*i.val]? = some (register hdr i.val).word ∧
    hdr[128+3*i.val+1]? = some (register hdr i.val).low ∧
    hdr[128+3*i.val+2]? = some (register hdr i.val).high ∧
    hdr[224]? = some (finalPC hdr).word ∧ hdr[225]? = some (finalPC hdr).low ∧
    hdr[226]? = some (finalPC hdr).high := by
  have ok (n : Nat) (lt : n < hdr.length) : hdr[n]? = some (atWord hdr n) := by
    rw [atWord,List.getElem?_eq_getElem lt]
    rfl
  exact ⟨by omega,by omega,ok _ (by omega),ok _ (by omega),ok _ (by omega),
    ok _ (by omega),ok _ (by omega),ok _ (by omega)⟩

theorem external_len (len : hdr.length = 271) : (externalWords hdr).length = 42 := by
  rw [externalWords,List.length_take,List.length_drop,len]
  rfl

theorem header_challenge_at (len : hdr.length = 271) (ok : validHead hdr = true)
    (i : Fin 7) (j : Fin 6) :
    hdr[227 + (6*i.val+j.val)]? = some ((get (externalWords hdr) i.val) j) ∧
    ((get (externalWords hdr) i.val) j).toNat < prime := by
  let a := 6*i.val+j.val
  have lt : a < 42 := by unfold a;omega
  have rd : (externalWords hdr)[a]? = hdr[227+a]? := by
    rw [externalWords,List.getElem?_take_of_lt (show a < externWords from lt),List.getElem?_drop]
  have bound : a < (externalWords hdr).length := by rw [external_len len];exact lt
  have canon : ∀ w ∈ externalWords hdr, w.toNat < prime := by
    simp only [validHead,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact ok.1.2
  unfold Ext.get
  rw [packed_raw]
  change hdr[227+a]? = some (atWord (externalWords hdr) a) ∧ _
  rw [←rd]
  change (externalWords hdr)[a]? = some (atWord (externalWords hdr) a) ∧
    (atWord (externalWords hdr) a).toNat < prime
  rw [atWord,List.getElem?_eq_getElem bound]
  exact ⟨rfl,canon _ (List.getElem_mem bound)⟩

theorem product_valid (h : Words) :
    valid (initialProducts h).1 ∧ valid (initialProducts h).2 := by
  rw [(read_write h).1,(read_write h).2]
  exact ⟨mul_valid _ _,mul_valid _ _⟩

#print axioms split_word
#print axioms conversion
#print axioms montgomery
#print axioms header_cells
#print axioms external_len
#print axioms header_challenge_at
#print axioms product_valid
end RetainedEpilogue.Unified.Statement
