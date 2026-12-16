import NativeSimple

/-! SYSCOIN. A straight-line evaluator for one-output constraint gates.
The emission codec checks the entire instruction text after dropping
whitespace and statement-block delimiters. The two explicit registers
mirror Rust's val and inner. Closing an inner block always contributes
its product to val before another inner block begins. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace RetainedEpilogue.Unified.Gkr.Poly
open NC4.Sidecar (Words)
open RetainedEpilogue.Unified.Ext

inductive Instr where
  | load (i : Nat)
  | neg
  | scale (c : Nat)
  | plus (i : Nat)
  | minus (i : Nat)
  | scaled (i c : Nat)
  | finish (i : Nat)
  | add (i : Nat)
  | sub (i : Nat)
  | term (i c : Nat)
  deriving Lean.ToExpr, DecidableEq, Repr

structure Polynomial where
  constant : Nat
  code : List Instr
  deriving Lean.ToExpr, DecidableEq, Repr

def renderField (n : Nat) := "BabyBearField::from_reduced_raw_repr(" ++ toString n ++ "u32)"
def renderIndex (i : Nat) := "evals.get_unchecked(" ++ toString i ++ "usize)[j]"

def render : Instr → String
  | .load i => "letmutinner=" ++ renderIndex i
  | .neg => "field_ops::negate(&mutinner)"
  | .scale c => "field_ops::mul_assign_by_base(&mutinner,&" ++ renderField c ++ ",)"
  | .plus i => "field_ops::add_assign(&mutinner,&" ++ renderIndex i ++ ")"
  | .minus i => "field_ops::sub_assign(&mutinner,&" ++ renderIndex i ++ ")"
  | .scaled i c => "field_ops::add_assign_product_with_base(&mutinner,&" ++
      renderIndex i ++ ",&" ++ renderField c ++ ",)"
  | .finish i => "field_ops::add_assign_product(&mutval,&inner,&" ++ renderIndex i ++ ",)"
  | .add i => "field_ops::add_assign(&mutval,&" ++ renderIndex i ++ ")"
  | .sub i => "field_ops::sub_assign(&mutval,&" ++ renderIndex i ++ ")"
  | .term i c => "field_ops::add_assign_product_with_base(&mutval,&" ++
      renderIndex i ++ ",&" ++ renderField c ++ ",)"

def parseInstr (s : String) : Option Instr :=
  let ns := Simple.numerals (s.replace "u32" "")
  let options : List Instr := match ns with
    | [] => [.neg]
    | [i] => [.load i,.scale i,.plus i,.minus i,.finish i,.add i,.sub i]
    | [i,c] => [.scaled i c,.term i c]
    | _ => []
  options.find? (fun op => render op == s)

theorem matched {s : String} {i : Instr} (ok : parseInstr s = some i) : render i = s :=
  by
    unfold parseInstr at ok
    dsimp only at ok
    have h := List.find?_some ok
    exact beq_iff_eq.mp h

def follows : Bool → List Instr → Bool
  | live,[] => !live
  | live,i::is =>
    match i with
    | .load _ => !live && follows true is
    | .neg | .scale _ | .plus _ | .minus _ | .scaled _ _ => live && follows true is
    | .finish _ => live && follows false is
    | .add _ | .sub _ | .term _ _ => !live && follows false is

def clean (block : String) :=
  String.ofList (block.toList.filter (fun c => !c.isWhitespace && c != '{' && c != '}'))

def parse (block : String) : Option Polynomial := do
  let [body,""] := (clean block).splitOn
    "val;letmuth=val;field_ops::add_assign_product(&muth,&acc[j],&batch_base);acc[j]=h;" | none
  let opening::tail := body.splitOn ";" | none
  let [0,1,6,k] := Simple.numerals (opening.replace "u32" "") | none
  guard (opening == "forjin0..1letval=letmutval=BabyBearExt6::from_base(" ++ renderField k ++ ")")
  let ""::backwards := tail.reverse | none
  let code ← backwards.reverse.mapM parseInstr
  guard (follows false code)
  return ⟨k,code⟩

def raw (n : Nat) : Elem := packed fun i => if i.val = 0 then limb n else 0

def step (xs : Words) (s : Elem × Elem) : Instr → Elem × Elem
  | .load i => (s.1,get xs i)
  | .neg => (s.1,sub zero s.2)
  | .scale c => (s.1,mul s.2 (raw c))
  | .plus i => (s.1,add s.2 (get xs i))
  | .minus i => (s.1,sub s.2 (get xs i))
  | .scaled i c => (s.1,add s.2 (mul (get xs i) (raw c)))
  | .finish i => (add s.1 (mul s.2 (get xs i)),zero)
  | .add i => (add s.1 (get xs i),zero)
  | .sub i => (sub s.1 (get xs i),zero)
  | .term i c => (add s.1 (mul (get xs i) (raw c)),zero)

def instrFits (n : Nat) : Instr → Bool
  | .load i | .plus i | .minus i | .finish i | .add i | .sub i => decide (i < n)
  | .neg => true
  | .scale c => decide (c < prime)
  | .scaled i c | .term i c => decide (i < n ∧ c < prime)

def fits (n : Nat) (p : Polynomial) :=
  decide (p.constant < prime) && p.code.all (instrFits n) && follows false p.code

def eval (p : Polynomial) (xs : Words) :=
  (p.code.foldl (step xs) (raw p.constant,zero)).1

theorem raw_valid (n : Nat) : NC4.Sidecar.Coef.valid (raw n) := by
  rw [raw,packed_raw]
  intro i
  dsimp only
  split
  · exact limb_lt _
  · exact Nat.zero_lt_succ _

theorem valid (p : Polynomial) (xs : Words) : NC4.Sidecar.Coef.valid (eval p xs) := by
  suffices ∀ (code : List Instr) (s : Elem × Elem), NC4.Sidecar.Coef.valid s.1 →
      NC4.Sidecar.Coef.valid (code.foldl (step xs) s).1 from this p.code _ (raw_valid _)
  intro code
  induction code with
  | nil => exact fun _ h => h
  | cons i rest ih =>
    intro s h
    rw [List.foldl_cons]
    apply ih
    cases i with
    | load _ | neg | scale _ | plus _ | minus _ | scaled _ _ => exact h
    | finish _ | add _ | term _ _ => exact add_valid _ _
    | sub _ => exact sub_valid _ _

#print axioms matched
#print axioms raw_valid
#print axioms valid
end RetainedEpilogue.Unified.Gkr.Poly
