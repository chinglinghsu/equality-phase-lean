import Separation
noncomputable section
namespace EqualityPhase
open Matrix
open scoped Real

lemma exact_period (x y : ℝ) (he : phase x = phase y) :
    ∃ k : ℤ, x - y = 2*k := by
  have h : phase (x-y) = 1 := by
    rw [sub_eq_add_neg,phase_add,he,← phase_add,add_neg_cancel,phase_zero]
  have ha := congrArg Complex.arg h
  unfold phase at ha
  rw [Complex.arg_exp_mul_I,Complex.arg_one] at ha
  let hp := mul_pos two_pos Real.pi_pos
  refine ⟨toIocDiv hp (-π) (π*(x-y)), ?_⟩
  have ht := toIocMod_add_toIocDiv_zsmul hp (-π) (π*(x-y))
  rw [zsmul_eq_mul,ha] at ht
  apply mul_left_cancel₀ Real.pi_pos.ne'
  linarith

theorem exact_lower {D b R : ℕ} {U : Op D} (hc : Circuit D b R U)
    (hex : Close U 0) : D ≤ R+1 := by
  obtain ⟨_,θ,h⟩ := hex
  have hu (z : Label D) : U z = target θ z := by
    ext i j
    have hs := basis_test θ 0 h z j
    rw [Fin.sum_univ_two] at hs
    have hn := Complex.normSq_nonneg ((U z - target θ z) 0 j)
    have hm := Complex.normSq_nonneg ((U z - target θ z) 1 j)
    apply sub_eq_zero.mp
    apply Complex.normSq_eq_zero.mp
    change Complex.normSq ((U z - target θ z) i j) = 0
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with rfl|rfl <;> linarith
  obtain ⟨κ,F,G,hfg⟩ := hc.factor
  let S := (Matrix.of fun i l => F l i) * (Matrix.of fun l j => G l j)
  have hr : S.rank ≤ R := by
    unfold S
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  have hw (i j : Fin D) : ∃ k : ℤ,
      S i j + (κ-2*θ) = (if i = j then 1 else 0) + 2*(k : ℝ) := by
    have he := (hfg i j).1
    rw [hu,target_det] at he
    obtain ⟨k,hk⟩ := exact_period _ _ he.symm
    refine ⟨k,?_⟩
    simp only [S,Matrix.mul_apply,Matrix.of_apply]
    linarith
  choose k hk using hw
  let A : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j =>
    (if i = j then 1 else 0) + 2*k i j
  have hid : (Int.castRingHom (ZMod 2)).mapMatrix A = 1 := by
    ext i j
    change (↑(A i j) : ZMod 2) = _
    have hz : (2 : ZMod 2) = 0 := by decide
    by_cases h : i = j <;> simp [A,h,hz, Matrix.one_apply]
  have hrank := ModularRank.binomial_rank S (κ-2*θ) 1
  have he : (Matrix.of fun i j => (descPochhammer ℝ 1).eval (S i j + (κ-2*θ)) /
      ((1:ℕ).factorial : ℝ)) = (Int.castRingHom ℝ).mapMatrix A := by
    ext i j
    simp [A,hk,apply_ite Int.cast]
  rw [he, ModularRank.full_rank A hid, Nat.choose_one_right] at hrank
  omega
end EqualityPhase
