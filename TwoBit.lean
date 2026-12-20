import Phase
import Mathlib.Tactic.FinCases
/-! Two active bits a,c. A state is indexed by (i,c,j) and a.
The inactive parts i and j are binary words of length m. -/
noncomputable section
namespace EqualityPhase.Two
open Complex
open scoped Real
abbrev Word (m : ℕ) := Fin m → Bit
abbrev Key (m : ℕ) := Word m × Bit × Word m
abbrev Pair := Bit → ℂ
abbrev State (m : ℕ) := Key m → Pair
abbrev Gate (m : ℕ) := State m → State m
abbrev Side (m : ℕ) := Bit → Word m → ℤ
variable {m : ℕ}
def step (k : ℤ) := phase ((k:ℝ)/4)
@[simp] lemma s0 : step 0 = 1 := by simp [step]
@[simp] lemma s4 : step 4 = -1 := by norm_num [step]
lemma step_add (k l : ℤ) : step (k+l) = step k * step l := by
  simp only [step,Int.cast_add,add_div,phase_add]
@[simp] lemma s2 : step 2 = I := by
  unfold step phase
  rw [show π * ((↑(2:ℤ):ℝ)/4) = π/2 by push_cast; ring]
  rw [Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]
@[simp] lemma sn2 : step (-2) = -I := by
  have h := step_add (-2) 4
  norm_num at h
  linear_combination h
lemma tp : step 1 * step 1 = I := by rw [← step_add]; exact s2
lemma tm : step (-1) * step (-1) = -I := by rw [← step_add]; exact sn2
lemma ti : step 1 * step (-1) = 1 := by rw [← step_add]; exact s0

def h : ℂ := ↑(Real.sqrt 2 / 2)
lemma hsq : h*h = 1/2 := by
  unfold h
  rw [← Complex.ofReal_mul]
  have he : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [he]; norm_num

def H (v : Pair) : Pair := fun a =>
  if a = 0 then h*(v 0 + v 1) else h*(v 0 - v 1)
def HA : Gate m := fun ψ z => H (ψ z)
def HC : Gate m := fun ψ z a => H (fun d => ψ (z.1,d,z.2.2) a) z.2.1
def prod (f g : Side m) : Gate m :=
  fun ψ z a => step (f a z.1 * g z.2.1 z.2.2) * ψ z a

/-- Exact total instruction count. Both Hadamards and phase products cost one.
The integer factors implement (f/4)g on the quarter grid. -/
inductive Builds (m : ℕ) : ℕ → Gate m → Prop
| ha : Builds m 1 HA
| hc : Builds m 1 HC
| prod (f g : Side m) : Builds m 1 (Two.prod f g)
| seq {r s : ℕ} {U V : Gate m} (u : Builds m r U) (v : Builds m s V) :
    Builds m (r+s) (U ∘ V)

def Z (u : ℂ) (v : Pair) : Pair := fun a => if a = 0 then u*v 0 else -u*v 1
def X (u : ℂ) (v : Pair) : Pair := fun a => if a = 0 then u*v 1 else u*v 0
def T (k : ℤ) (v : Pair) : Pair := fun a => if a = 0 then v 0 else step k * v 1
def Y (u : ℂ) (v : Pair) : Pair := fun a =>
  if a = 0 then u*(step (-1)*v 1) else step 1*(u*v 0)

lemma HH (v : Pair) : H (H v) = v := by
  funext a
  fin_cases a <;> simp [H]
  · linear_combination (2*v 0) * hsq
  · linear_combination (2*v 1) * hsq

lemma HZH (u : ℂ) (v : Pair) : H (Z u (H v)) = X u v := by
  funext a
  fin_cases a <;> simp [H,Z,X]
  · linear_combination (2*u*v 1) * hsq
  · linear_combination (2*u*v 0) * hsq

lemma TT (v : Pair) : T 1 (T (-1) v) = v := by
  funext a
  fin_cases a <;> simp [T, ← mul_assoc,ti]
lemma TXT (u : ℂ) (v : Pair) : T 1 (X u (T (-1) v)) = Y u v := by
  funext a
  fin_cases a <;> simp [T,X,Y]

lemma XX (v : Pair) : X I (X (-I) v) = v := by
  funext a
  fin_cases a <;> simp [X,← mul_assoc]
lemma ZZ (v : Pair) : Z I (Z (-I) v) = v := by
  funext a
  fin_cases a <;> simp [Z,← mul_assoc]
lemma YY (v : Pair) : Y I (Y (-I) v) = v := by
  funext a
  fin_cases a <;> simp [Y]
  · linear_combination -(step (-1)*step 1*v 0) * Complex.I_sq + v 0 * ti
  · linear_combination -(step (-1)*step 1*v 1) * Complex.I_sq + v 1 * ti

lemma xy (v : Pair) : X I (Y I (X (-I) (Y (-I) v))) = Z I v := by
  funext a
  fin_cases a <;> simp only [X,Y,Z,Fin.zero_eta,Fin.isValue,one_ne_zero,show (⟨1, by decide⟩ : Bit) ≠ 0 by decide,↓reduceIte]
  · linear_combination (I^2-1) * (step 1)^2 * v 0 * Complex.I_sq + v 0 * tp
  · linear_combination (I^2-1) * (step (-1))^2 * v 1 * Complex.I_sq + v 1 * tm

lemma yx (v : Pair) : Y I (X I (Y (-I) (X (-I) v))) = Z (-I) v := by
  funext a
  fin_cases a <;> simp only [X,Y,Z,Fin.zero_eta,Fin.isValue,one_ne_zero,show (⟨1, by decide⟩ : Bit) ≠ 0 by decide,↓reduceIte]
  · linear_combination (I^2-1) * (step (-1))^2 * v 0 * Complex.I_sq + v 0 * tm
  · linear_combination (I^2-1) * (step 1)^2 * v 1 * Complex.I_sq + v 1 * tp

lemma zx (v : Pair) : Z I (X I (Z (-I) (X (-I) v))) = -v := by
  funext a
  fin_cases a <;> simp [X,Z,← mul_assoc]
end EqualityPhase.Two
