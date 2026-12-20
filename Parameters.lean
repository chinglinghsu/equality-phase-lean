import Upper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! Explicit parameters and a finite cost bound in bits. -/
noncomputable section
namespace EqualityPhase
open scoped Real

def dimension (ε : ℝ) (L : ℕ) := 1 + ⌊2*ε*L/π⌋₊

lemma choose_dimension {ε : ℝ} {L : ℕ} (hε : 0 < ε) (hu : 2*ε < π) (hl : 0 < L) :
    1 ≤ dimension ε L ∧ dimension ε L ≤ L ∧
    2*ε*L/π < dimension ε L ∧ centered (dimension ε L) L ≤ ε := by
  let x := 2*ε*L/π
  have hx : 0 ≤ x := by unfold x; positivity
  have xl : x < L := (div_lt_iff₀ Real.pi_pos).mpr (by
    simpa [mul_comm] using mul_lt_mul_of_pos_right hu (show (0:ℝ) < L by positivity))
  have hf := (Nat.floor_lt hx).mpr xl
  unfold dimension
  refine ⟨by omega, by change 1 + ⌊x⌋₊ ≤ L; omega, ?_, ?_⟩
  · push_cast
    simpa [add_comm] using Nat.lt_floor_add_one x
  · unfold centered
    push_cast
    rw [add_comm (1:ℝ), add_sub_cancel_right]
    have h := (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le hx)
    apply le_trans (mul_le_mul_of_nonneg_left (Real.sin_le (by positivity)) (by norm_num))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    unfold x at h
    linarith

def fieldBits (n t K : ℕ) := max t ⌈(n:ℝ) / K⌉₊

/-- L = 2^t. The number of products is exactly 2^m, with m bounded in bits. -/
theorem precision_cost (n b t : ℕ) (ε : ℝ) (hn : 1 ≤ n) (ht : t ≤ b)
    (hε : 0 < ε) (hu : 2*ε < π) :
    ∃ (m : ℕ) (U : Op (2^(n-1))),
      DiagonalOnly (2^(n-1)) b (2^m) U ∧ Close U ε ∧
      (m:ℝ) ≤ 1 + 2*t + π*n/(2*ε*2^t) := by
  let L := 2^t
  have hl : 0 < L := by unfold L; positivity
  let K := dimension ε L
  obtain ⟨hk,hkl,hx,herr⟩ := choose_dimension hε hu hl
  have hk' : (0:ℝ) < K := by exact_mod_cast (show 0 < K from hk)
  let r := fieldBits n t K
  have htr : t ≤ r := le_max_left _ _
  have hnr : (n:ℝ)/K ≤ r := (Nat.le_ceil _).trans (by exact_mod_cast
    (show ⌈(n:ℝ)/K⌉₊ ≤ r from le_max_right _ _))
  have hnk : n ≤ r*K := by exact_mod_cast (div_le_iff₀ hk').mp hnr
  have hr : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega, zero_mul] at hnk
    omega
  have cap : 2^n ≤ (2^r)^K := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hnk
  have hq : IsPrimePow (2^r : ℕ) :=
    (isPrimePow_nat_iff _).mpr ⟨2,r,Nat.prime_two,hr,rfl⟩
  obtain ⟨U,hU,_,hc,_⟩ := proposition1 n b (2^r) K L hn hq cap hk hkl
    (Nat.pow_le_pow_right (by decide) htr) (pow_dvd_pow 2 ht)
  refine ⟨t+r,U,by rw [pow_add]; exact hU, ?_, ?_⟩
  · obtain ⟨h0,θ,hθ⟩ := hc
    exact ⟨hε.le,θ,fun ψ hψ => (hθ ψ hψ).trans (pow_le_pow_left₀ h0 herr 2)⟩
  · have hb : (r:ℝ) ≤ t + ((n:ℝ)/K + 1) := by
      have hnn : 0 ≤ (n:ℝ)/K := by positivity
      unfold r fieldBits
      rw [Nat.cast_max]
      have ht0 : (0:ℝ) ≤ t := by positivity
      exact max_le (by linarith) (by linarith [Nat.ceil_lt_add_one hnn])
    have hcost : (n:ℝ)/K ≤ π*n/(2*ε*2^t) := by
      change 2*ε*(L:ℝ)/π < (K:ℝ) at hx
      unfold L at hx
      push_cast at hx
      rw [div_le_div_iff₀ hk' (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left ((div_lt_iff₀ Real.pi_pos).mp hx).le
        (Nat.cast_nonneg (α := ℝ) n)]
    push_cast
    linarith

theorem example8 :
    ∃ U : Op 128, DiagonalOnly 128 4 272 U ∧ Close U (2 * Real.sin (π/64)) ∧
      Fixed U (2 * Real.sin (π/32)) := by
  have hq : IsPrimePow 17 := (isPrimePow_nat_iff _).mpr ⟨17,1,by decide,by decide,rfl⟩
  obtain ⟨U,hU,_,hc,hf⟩ := proposition1 8 4 17 2 16 (by decide) hq
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨U,hU,?_,?_⟩
  · norm_num [centered] at hc
    exact hc
  · simpa only [show fixedError 2 16 = 2 * Real.sin (π/32) by unfold fixedError; norm_num] using hf

end EqualityPhase
#print axioms EqualityPhase.precision_cost
#print axioms EqualityPhase.example8
