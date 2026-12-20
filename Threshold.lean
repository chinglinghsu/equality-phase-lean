import Costs
import Bridge
/-! Explicit constants and eventual quantifiers for the asymptotic claims. -/
noncomputable section
namespace EqualityPhase
open scoped Real

lemma lg16 {n : ℕ} (hn : 16 ≤ n) : 4 ≤ lg n := by
  have h := lg_mono (by norm_num : (0:ℝ) < 2^4)
    (show (2:ℝ)^4 ≤ n by norm_num; exact_mod_cast hn)
  rw [lg_pow] at h
  norm_num at h
  exact h

/-- Uniform over all integer precisions in the subcritical range. -/
theorem uniform_cost (A : Model) {ε : ℝ} (hp : 0 < ε) (he : ε < radius)
    (n b : ℕ) (hn : 16 ≤ n) (hq : (2:ℝ)^b ≤ n / lg n) :
    (1/2 : ℝ) * (n / (2:ℝ)^b) ≤ lg (cost A n b ε) ∧
    lg (cost A n b ε) ≤ (3 + π/ε) * (n / (2:ℝ)^b) := by
  have h4 := lg16 hn
  have ht : lg n ≤ n / (2:ℝ)^b := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ (by linarith : 0 < lg n)).mp hq
  constructor
  · linarith [(cost_lower A b (by omega : 2 ≤ n) hp he).2]
  · have hh := cost_upper A b (by omega : 2 ≤ n) hp he
    rw [show π/(2*ε) = π/ε/2 by ring] at hh
    have h0 : (2:ℝ) ≤ n / (2:ℝ)^b := by linarith
    linarith [mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ π/ε)]

def PolynomialCost (A : Model) (b : ℕ → ℕ) (ε : ℝ) :=
  ∃ p N : ℕ, ∀ n ≥ N, cost A n (b n) ε ≤ n^p

def EnoughPrecision (b : ℕ → ℕ) :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * ((n:ℝ) / lg n) ≤ 2^(b n)

theorem threshold (A : Model) (b : ℕ → ℕ) {ε : ℝ} (hp : 0 < ε) (he : ε < radius) :
    PolynomialCost A b ε ↔ EnoughPrecision b := by
  constructor
  · rintro ⟨p,N,h⟩
    refine ⟨1/((p:ℝ)+2), by positivity, max 16 N, ?_⟩
    intro n hn
    have h4 := lg16 (show 16 ≤ n by omega)
    have hlg : 0 < lg n := by linarith
    obtain ⟨h0,hl⟩ := cost_lower A (b n) (by omega : 2 ≤ n) hp he
    have hu := lg_mono (by exact_mod_cast h0 : (0:ℝ) < cost A n (b n) ε)
      (show (cost A n (b n) ε : ℝ) ≤ (n:ℝ)^p by exact_mod_cast h n (by omega))
    rw [lg, Real.logb_pow] at hu
    have hq : (n:ℝ) / 2^(b n) ≤ ((p:ℝ)+2) * lg n := by
      unfold lg at *
      linarith
    rw [div_le_iff₀ (by positivity)] at hq
    rw [div_mul_div_comm,one_mul, div_le_iff₀ (by positivity)]
    linarith
  · rintro ⟨c,hc,N,h⟩
    let C := 3 + π/(2*ε)*(1/c + 2)
    refine ⟨⌈C⌉₊,max 16 N,?_⟩
    intro n hn
    have h4 := lg16 (show 16 ≤ n by omega)
    have hlg : 0 < lg n := by linarith
    have h2 : 2 ≤ n := by omega
    have h0 := (cost_lower A (b n) h2 hp he).1
    have hu := cost_upper A (b n) h2 hp he
    have hs := h n (by omega)
    rw [← mul_div_assoc,div_le_iff₀ hlg] at hs
    have hx : (n:ℝ)/2^(b n) ≤ (1/c)*lg n := by
      rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
        le_div_iff₀ hc]
      linarith
    have hu' : lg (cost A n (b n) ε) ≤ C * lg n := by
      have ht : (n:ℝ)/2^(b n)+2 ≤ (1/c + 2)*lg n := by linarith
      unfold C
      linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ π/(2*ε))]
    have hfin := hu'.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) hlg.le)
    unfold lg at hfin
    rw [← Real.logb_pow] at hfin
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hr := (Real.logb_le_logb (by norm_num : (1:ℝ)<2)
      (by exact_mod_cast h0 : (0:ℝ)< cost A n (b n) ε) (by positivity : (0:ℝ)< (n:ℝ)^⌈C⌉₊)).mp hfin
    exact_mod_cast hr

end EqualityPhase
#print axioms EqualityPhase.threshold
#print axioms EqualityPhase.uniform_cost
