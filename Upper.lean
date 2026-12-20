import Chord
import Products

/-! Proposition 1. The same circuit works for both phase conventions. -/
noncomputable section
namespace EqualityPhase
open Matrix
open scoped Real

variable {D b L K q : ℕ}

def centered (K L : ℕ) := 2 * Real.sin (π * ((K:ℝ)-1) / (4*L))
def fixedError (K L : ℕ) := 2 * Real.sin (π * ((K:ℝ)-1) / (2*L))

def Fixed (U : Op D) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ ψ : Label D → Bit → ℂ, energy ψ = 1 →
    energy (fun z => (U z - target 0 z) *ᵥ ψ z) ≤ ε^2

theorem code_errors {F : Type} [DecidableEq F] (C : Input D → Fin L → F)
    (hk : 1 ≤ K) (hkl : K ≤ L)
    (c : ∀ x y, x ≠ y → agreeCount C x y ≤ K-1) :
    Close (fun z => diag (exponent C z)) (centered K L) ∧
    Fixed (fun z => diag (exponent C z)) (fixedError K L) := by
  have hl : 0 < L := by omega
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  let w := ((K:ℝ)-1) / L
  have h0 : 0 ≤ w := div_nonneg (by linarith) hl'.le
  have h1 : w ≤ 1 := by
    have h : (K:ℝ) ≤ L := by exact_mod_cast hkl
    exact (div_le_iff₀ hl').mpr (by linarith)
  have he (z : Label D) (a : Bit) :
      0 ≤ exponent C z a - (if a = z.2.1 ∧ z.1 = z.2.2 then 1 else 0) ∧
      exponent C z a - (if a = z.2.1 ∧ z.1 = z.2.2 then 1 else 0) ≤ w := by
    obtain ⟨i,u,j⟩ := z
    by_cases ha : (a,i) = (u,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
      simpa [exponent, div_self hl'.ne'] using h0
    · have hh := c (a,i) (u,j) ha
      have hcast : (agreeCount C (a,i) (u,j) : ℝ) ≤ (K:ℝ)-1 := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hk]
        exact_mod_cast hh
      have hne := mt (Prod.mk.injEq a i u j).mpr ha
      simp only [exponent,hne, ↓reduceIte, sub_zero]
      exact ⟨by positivity, div_le_div_of_nonneg_right hcast hl'.le⟩
  have hc : centered K L = chord (w/2) := by
    unfold centered chord w
    congr 2
    ring
  have hf : fixedError K L = chord w := by
    unfold fixedError chord w
    congr 2
    ring
  rw [hc,hf]
  constructor
  · refine ⟨chord_pos (by linarith) (by linarith), w/2,
      diagonal_error _ _ _ (by linarith) ?_⟩
    intro z a
    rw [abs_le]
    constructor <;> linarith [he z a]
  · refine ⟨chord_pos h0 h1, diagonal_error _ 0 _ h1 ?_⟩
    intro z a
    rw [zero_add, abs_of_nonneg (he z a).1]
    exact (he z a).2

theorem rs_field (F : Type) [Field F] [Fintype F]
    (capacity : 2*D ≤ Fintype.card F ^ K)
    (hk : 1 ≤ K) (hkl : K ≤ L) (points : L ≤ Fintype.card F) (hd : L ∣ 2^b) :
    ∃ U : Op D, DiagonalOnly D b (L * Fintype.card F) U ∧
      Close U (centered K L) ∧ Fixed U (fixedError K L) := by
  classical
  obtain ⟨C,hC⟩ := agreement_code (I := Input D) F
    (by simpa [Input,Bit] using capacity : Fintype.card (Input D) ≤ Fintype.card F ^ K) points
  exact ⟨_, agreement_circuit C (by omega) hd, code_errors C hk hkl hC⟩

/-- The n-bit statement. Dividing 2^b already forces L to be dyadic. -/
theorem proposition1 (n b q K L : ℕ) (hn : 1 ≤ n) (hq : IsPrimePow q)
    (capacity : 2^n ≤ q^K) (hk : 1 ≤ K) (hkl : K ≤ L) (points : L ≤ q)
    (hd : L ∣ 2^b) :
    ∃ U : Op (2^(n-1)), DiagonalOnly (2^(n-1)) b (L*q) U ∧
      Circuit (2^(n-1)) b (L*q) U ∧ Close U (centered K L) ∧ Fixed U (fixedError K L) := by
  classical
  obtain ⟨p,r,hp,hr,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  letI : Fact p.Prime := ⟨hp⟩
  letI := Fintype.ofFinite (GaloisField p r)
  have hf : Fintype.card (GaloisField p r) = p^r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p r hr.ne']
  have hD : 2 * 2^(n-1) = 2^n := by rw [← pow_succ',Nat.sub_add_cancel hn]
  obtain ⟨U,hU,hc⟩ := rs_field (D := 2^(n-1)) (GaloisField p r)
    (by rwa [hf,hD]) hk hkl (by rwa [hf]) hd
  rw [hf] at hU
  exact ⟨U,hU,hU.circuit,hc⟩

end EqualityPhase
#print axioms EqualityPhase.proposition1
