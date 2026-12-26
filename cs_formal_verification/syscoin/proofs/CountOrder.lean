import CountLogic

/-!
SYSCOIN. Turn the instruction windows into the same bit-vector
postcondition for any starting register file, memory and CSR input.
All address checks are kept. No pointer separation is needed here
because the two segments end before the first store.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
namespace V33.Counter.Image.Program
open RV Block
open Guest.Exit (readAt)

def source : Program → Reg | .unified => 23 | .bridge => 28
def offset : Program → Word | .unified => 80 | .bridge => 1136
def stack : Program → Word | .unified => 72 | .bridge => 88
def low : Program → Word | .unified => 204 | .bridge => 152
def high : Program → Word | .unified => 1700 | .bridge => 680

def ready (s : State) (base : Reg) (k : Word) :=
  let u := s.getReg base + k
  decide (aligned u 4 ∧ readable u 4)

def registers (p : Program) (s : State) : Frame :=
  let atWord := readAt s p.source
  ⟨atWord p.offset, atWord (p.offset+4), atWord (p.offset+8), atWord (p.offset+12)⟩

def total (p : Program) (s : State) := readAt s 2 p.low + readAt s 2 p.high

def loads (p : Program) (s : State) :=
  let src := ready s p.source
  let stk := ready s 2
  let top := p.stack
  src (p.offset + 12) && src p.offset && stk top && stk (top-4) && stk (top-8) &&
    stk (top-12) && stk (top-16) && stk (top-20) && stk (top-24) && stk (top-28) &&
    src (p.offset+4) && src (p.offset+8) && stk p.low && stk p.high

def checks (p : Program) (s : State) :=
  let x := p.registers s
  let n := population x.word
  let t := x.unrolled + n
  let u := (t + 1) + x.unified
  let src := ready s p.source
  let stk := ready s 2
  let top := p.stack
  src (p.offset + 12) && (!(15 : Word).ult x.word &&
    (!((((0xc0cf : Word) >>> (x.word.setWidth 5).toNat) &&& 1) == 0) &&
    (src p.offset && (stk top && (stk (top-4) && (stk (top-8) && (stk (top-12) &&
    (stk (top-16) && (stk (top-20) && (stk (top-24) && (stk (top-28) &&
    (!(9 - n).ult x.unrolled && (src (p.offset+4) &&
    (!(9 - t).ult x.unified && (src (p.offset+8) &&
    (!(10 - u).ult x.compression && (stk p.low && (stk p.high &&
    (!(p.total s).ult (u + x.compression) && true)))))))))))))))))))


theorem combine (p : Program) (s : State) :
    checks p s = (p.loads s && enough (p.registers s) (p.total s)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checks, tests, loads, enough, Bool.and_eq_true, and_true, and_assoc]
  constructor
  · rintro ⟨a,t₁,t₂,b,c,d,e,f,g,h,i,j,t₃,k,t₄,l,t₅,m,n,t₆⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,t₁,t₂,t₃,t₄,t₅,t₆⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,t₁,t₂,t₃,t₄,t₅,t₆⟩
    exact ⟨a,t₁,t₂,b,c,d,e,f,g,h,i,j,t₃,k,t₄,l,t₅,m,n,t₆⟩

private theorem accessible (s : State) (r : Reg) (off : Word)
    (base : aligned (s.getReg r) 4) (k : aligned off 4) :
    ready s r off = true := by
  simp only [ready,decide_eq_true_eq]
  unfold aligned at *
  unfold readable RAM_END
  rw [BitVec.toNat_add]
  omega

theorem all_loads (p : Program) (s : State)
    (src : aligned (s.getReg p.source) 4) (sp : aligned (s.getReg 2) 4) :
    p.loads s = true := by
  simp only [loads,Bool.and_eq_true]
  repeat' apply And.intro
  all_goals first | apply accessible s _ _ src | apply accessible s _ _ sp
  all_goals cases p <;> decide +kernel

#print axioms combine
#print axioms all_loads
end V33.Counter.Image.Program
