import ModularRank
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.UnitaryGroup
/-! Phase II. Phases are measured in units of π. -/
noncomputable section
namespace EqualityPhase
open Matrix
open scoped Real
abbrev Bit := Fin 2
abbrev Block := Matrix Bit Bit ℂ
def phase (x : ℝ) : ℂ := Complex.exp (↑(π * x) * Complex.I)
@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]
@[simp] lemma phase_one : phase 1 = -1 := by simp [phase, Complex.exp_pi_mul_I]
@[simp] lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma wrap (x : ℝ) (h : 0 < (phase x).re) : ∃ k : ℤ, |x - 2*k| < 1/2 := by
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
  unfold phase at ha
  rw [Complex.arg_exp_mul_I] at ha
  let hp := mul_pos two_pos Real.pi_pos
  let k := toIocDiv hp (-π) (π*x)
  refine ⟨k, ?_⟩
  have he := toIocMod_add_toIocDiv_zsmul hp (-π) (π*x)
  rw [zsmul_eq_mul] at he
  have ht : π * (x - 2*k) = toIocMod hp (-π) (π*x) := by
    unfold k
    linarith
  apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, ht, abs_of_pos Real.pi_pos]
  linarith

def diag (f : Bit → ℝ) : Block := Matrix.diagonal fun a => phase (f a)
lemma diag_unit (f : Bit → ℝ) : diag f ∈ Matrix.unitaryGroup Bit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  by_cases h : i = j
  · subst j
    simp [diag, Complex.conj_mul']
  · simp [diag, h]

lemma diag_det (f : Bit → ℝ) : (diag f).det = phase (f 0 + f 1) := by
  simp [diag, Matrix.det_diagonal, Bit, Fin.prod_univ_two, phase_add]

lemma unit_phase {U : Block} (hu : U ∈ Matrix.unitaryGroup Bit ℂ) :
    ∃ t, U.det = phase t := by
  have hh : U.det * star U.det = 1 := (Matrix.det_of_mem_unitary hu).2
  have hn := congrArg norm hh
  simp only [norm_mul, norm_star, norm_one] at hn
  have h1 : ‖U.det‖ = 1 := by nlinarith [norm_nonneg U.det]
  refine ⟨U.det.arg / π, ?_⟩
  unfold phase
  rw [mul_div_cancel₀ _ Real.pi_ne_zero]
  simpa [h1] using (Complex.norm_mul_exp_arg_mul_I U.det).symm

lemma col_unit {W : Block} (hu : W ∈ Matrix.unitaryGroup Bit ℂ) (j : Bit) :
    Complex.normSq (W 0 j) + Complex.normSq (W 1 j) = 1 := by
  have h := congrArg (fun A : Block => (A j j).re) hu.1
  simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Bit, Fin.sum_univ_two,
    Complex.mul_re] at h
  simpa [Complex.normSq_apply, sub_neg_eq_add] using h

def radius := 2 * Real.sin (π/8)
lemma radius_sq : radius^2 = 2 - Real.sqrt 2 := by
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold radius
  rw [Real.sin_pi_div_eight, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact Real.sq_sqrt (by nlinarith)

/-- Two column tests already force a positive determinant real part. -/
theorem det_positive (W : Block) (hu : W ∈ Matrix.unitaryGroup Bit ℂ)
    (hc : ∀ j : Bit, ∑ i, Complex.normSq ((W - 1) i j) < radius^2) :
    0 < W.det.re := by
  have c0 := hc 0
  have c1 := hc 1
  simp [Bit, Fin.sum_univ_two, Complex.normSq_sub, radius_sq] at c0 c1
  have h0 := col_unit hu 0
  have h1 := col_unit hu 1
  have a : Real.sqrt 2 / 2 < (W 0 0).re := by linarith
  have d : Real.sqrt 2 / 2 < (W 1 1).re := by linarith
  have hpos : 0 < Real.sqrt 2 / 2 := by positivity
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have had := mul_lt_mul_of_pos_right a (hpos.trans d)
  have hd := mul_lt_mul_of_pos_left d hpos
  have ha2 := mul_self_lt_mul_self hpos.le a
  have hd2 := mul_self_lt_mul_self hpos.le d
  simp only [Complex.normSq_apply] at h0 h1
  rw [Matrix.det_fin_two, Complex.sub_re, Complex.mul_re, Complex.mul_re]
  linarith [sq_nonneg ((W 0 0).im - (W 1 1).im), sq_nonneg ((W 0 1).re - (W 1 0).re),
    sq_nonneg ((W 0 1).im + (W 1 0).im)]
end EqualityPhase
