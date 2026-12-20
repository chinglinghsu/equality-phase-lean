import Circuit

/-! Theorem 2 in the invariant-block coordinates of the manuscript. -/
noncomputable section
namespace EqualityPhase
open Matrix
open scoped Real

variable {D b R : ℕ} {U : Op D}

/-- Squared Euclidean norm on the full two-register state space. -/
def energy (ψ : Label D → Bit → ℂ) : ℝ :=
  ∑ z, ∑ a, Complex.normSq (ψ z a)

/-- Variational definition of an operator error bound up to a common phase.
The same θ applies to every block and every normalized superposition. -/
def Close (U : Op D) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∃ θ : ℝ, ∀ ψ : Label D → Bit → ℂ, energy ψ = 1 →
    energy (fun z => (U z - target θ z) *ᵥ ψ z) ≤ ε^2

lemma basis_test (θ ε : ℝ)
    (h : ∀ ψ : Label D → Bit → ℂ, energy ψ = 1 →
      energy (fun z => (U z - target θ z) *ᵥ ψ z) ≤ ε^2)
    (z : Label D) (j : Bit) :
    (∑ i, Complex.normSq ((U z - target θ z) i j)) ≤ ε^2 := by
  let ψ : Label D → Bit → ℂ := fun w => if w = z then Pi.single j 1 else 0
  have hp : energy ψ = 1 := by
    unfold energy
    rw [Finset.sum_eq_single z]
    · simp [ψ, Pi.single_apply, apply_ite Complex.normSq]
    · intro w _ hw
      simp [ψ,hw]
    · simp
  have he := h ψ hp
  unfold energy at he
  rw [Finset.sum_eq_single z] at he
  · simpa [ψ, Matrix.mulVec_single_one, Matrix.col] using he
  · intro w _ hw
    simp [ψ,hw]
  · simp

lemma cancel_diag (f : Bit → ℝ) (A : Block) (i j : Bit) :
    Complex.normSq ((diag (-f) * A - 1) i j) =
      Complex.normSq ((A - diag f) i j) := by
  have hm : diag (-f) * diag f = 1 := by
    ext u v
    rw [diag, Matrix.diagonal_mul]
    by_cases h : u = v
    · subst v
      simp [diag, ← phase_add]
    · simp [diag,h]
  rw [← hm, ← Matrix.mul_sub, diag, Matrix.diagonal_mul,
      map_mul, Complex.normSq_eq_norm_sq, phase_norm, one_pow, one_mul]

lemma slice_wrap (θ ε : ℝ) (hc : Circuit D b R U)
    (h : ∀ ψ : Label D → Bit → ℂ, energy ψ = 1 →
      energy (fun z => (U z - target θ z) *ᵥ ψ z) ≤ ε^2)
    (he : ε^2 < radius^2) (i j : Fin D) (x : ℝ)
    (hx : (U (i,0,j)).det = phase x) :
    ∃ k : ℤ, |x - (2*θ + if i = j then 1 else 0) - 2*k| < 1/2 := by
  let z : Label D := (i,0,j)
  let f : Bit → ℝ := fun a => θ + if a = z.2.1 ∧ z.1 = z.2.2 then 1 else 0
  let W := diag (-f) * U z
  have hw : W ∈ Matrix.unitaryGroup Bit ℂ := mul_mem (diag_unit _) (hc.unit z)
  have hp : 0 < W.det.re := by
    apply det_positive W hw
    intro a
    simp only [W, cancel_diag]
    exact (basis_test θ ε h z a).trans_lt he
  have ht : f 0 + f 1 = 2*θ + if i = j then 1 else 0 := by
    simp [f,z]
    ring
  apply wrap
  unfold W at hp
  rw [Matrix.det_mul, diag_det, Pi.neg_apply, Pi.neg_apply,
      ← neg_add, ht, show (U z).det = phase x from hx, ← phase_add,
      neg_add_eq_sub] at hp
  exact hp

/-- For any residual dimension, even with arbitrary data-independent one-bit gates. -/
theorem lower_bound (hc : Circuit D b R U) {ε : ℝ}
    (hclose : Close U ε) (he : ε < radius) :
    D ≤ (R + 2^b).choose (2^b) := by
  obtain ⟨hn,θ,h⟩ := hclose
  have he2 : ε^2 < radius^2 := by nlinarith
  obtain ⟨κ,F,G,hfg⟩ := hc.factor
  choose m hm using fun i j => (hfg i j).2
  let M : Matrix (Fin D) (Fin D) ℤ := Matrix.of m
  have hArc : ModularRank.Arc M b (2*θ - κ) := by
    intro i j
    obtain ⟨k,hk⟩ := slice_wrap θ ε hc h he2 i j _ (hfg i j).1
    refine ⟨k, ?_⟩
    rw [show M i j = m i j from rfl, hm]
    have hq : (0:ℝ) < 2^b := by positivity
    rw [abs_lt] at hk ⊢
    constructor
    · linarith [mul_lt_mul_of_pos_left hk.1 hq]
    · linarith [mul_lt_mul_of_pos_left hk.2 hq]
  let A := Matrix.of fun i l => (2:ℝ)^b * F l i
  let B := Matrix.of fun l j => G l j
  have hab : (Int.castRingHom ℝ).mapMatrix M = A * B := by
    ext i j
    change (m i j : ℝ) = _
    rw [hm, Finset.mul_sum, Matrix.mul_apply]
    simp only [A,B,Matrix.of_apply,mul_assoc]
  apply ModularRank.arc_rank M R b _ _ hArc
  rw [hab]
  exact (Matrix.rank_mul_le_left A B).trans A.rank_le_width

/-- Theorem 2. Each register consists of a distinguished bit and n−1 remaining bits.
All factors, θ and the local gates are unrestricted apart from Circuit and Close. -/
theorem theorem2 (n b R : ℕ) (U : Op (2^(n-1)))
    (hc : Circuit (2^(n-1)) b R U)
    (h : ∃ ε : ℝ, Close U ε ∧ ε < 2 * Real.sin (π / 8)) :
    2^(n-1) ≤ (R + 2^b).choose (2^b) := by
  obtain ⟨ε,he,hlt⟩ := h
  exact lower_bound hc he hlt

end EqualityPhase
#print axioms EqualityPhase.Circuit.factor
#print axioms EqualityPhase.det_positive
#print axioms EqualityPhase.slice_wrap
#print axioms EqualityPhase.theorem2
