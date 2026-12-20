import Separation

/-! Uniform diagonal error control in the full variational norm of Phase II. -/
noncomputable section
namespace EqualityPhase
open Matrix
open scoped Real

def chord (w : ℝ) := 2 * Real.sin (π*w/2)

lemma chord_pos {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) : 0 ≤ chord w := by
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  nlinarith [Real.pi_pos]

lemma chord_identity (x y : ℝ) :
    Complex.normSq (phase x - phase y) = (chord |x-y|)^2 := by
  have h : phase x - phase y = (phase (x-y) - 1) * phase y := by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
  rw [h, map_mul, show Complex.normSq (phase y) = 1 by
    rw [Complex.normSq_eq_norm_sq, phase_norm, one_pow], mul_one, Complex.normSq_sub,
    show Complex.normSq (phase (x-y)) = 1 by
      rw [Complex.normSq_eq_norm_sq, phase_norm, one_pow]]
  simp only [map_one, mul_one, phase, Complex.exp_ofReal_mul_I_re]
  have ht := Real.cos_two_mul (π*|x-y|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    show π * |x-y| = |π*(x-y)| by rw [abs_mul,abs_of_pos Real.pi_pos], Real.cos_abs] at ht
  rw [abs_mul,abs_of_pos Real.pi_pos] at ht
  unfold chord
  rw [mul_pow, Real.sin_sq]
  linarith

lemma chord_bound {x y w : ℝ} (ha : |x-y| ≤ w) (hu : w ≤ 1) :
    Complex.normSq (phase x - phase y) ≤ (chord w)^2 := by
  rw [chord_identity]
  apply pow_le_pow_left₀ (chord_pos (abs_nonneg _) (ha.trans hu)) _ 2
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply Real.sin_le_sin_of_le_of_le_pi_div_two
  · exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  · nlinarith [Real.pi_pos]
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha Real.pi_pos.le)
      (by norm_num)

/-- θ is fixed before quantifying over all input states. -/
lemma diagonal_error {D : ℕ} (X : Label D → Bit → ℝ) (θ w : ℝ)
    (hu : w ≤ 1)
    (ha : ∀ z a, |X z a - (θ + if a = z.2.1 ∧ z.1 = z.2.2 then 1 else 0)| ≤ w)
    (ψ : Label D → Bit → ℂ) (hp : energy ψ = 1) :
    energy (fun z => (diag (X z) - target θ z) *ᵥ ψ z) ≤ (chord w)^2 := by
  calc
    _ ≤ (chord w)^2 * energy ψ := by
      unfold energy
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      dsimp only
      rw [Matrix.sub_mulVec, Pi.sub_apply, target, diag, diag,
        Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, ← sub_mul, map_mul]
      exact mul_le_mul_of_nonneg_right (chord_bound (ha z a) hu) (Complex.normSq_nonneg _)
    _ = _ := by rw [hp,mul_one]

end EqualityPhase
