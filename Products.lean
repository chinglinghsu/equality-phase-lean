import Circuit
import Agreement
/-! Constructing a circuit with zero active positions. -/
noncomputable section
namespace EqualityPhase
open Matrix
variable {D b R K L : ℕ}

/-- Only the empty and product rules are permitted here. -/
inductive DiagonalOnly (D b : ℕ) : ℕ → Op D → Prop
| empty : DiagonalOnly D b 0 (fun _ => 1)
| product {r U} (prev : DiagonalOnly D b r U) (f g : Factor D) (hg : Grid b f g) :
    DiagonalOnly D b (r+1)
      (fun z => diag (fun a => f a z.1 * g z.2.1 z.2.2) * U z)

lemma DiagonalOnly.circuit {U : Op D} (h : DiagonalOnly D b R U) :
    Circuit D b R U := by
  induction h with
  | empty => exact Circuit.empty
  | product _ f g hg ih => exact Circuit.product ih f g hg

theorem sum_products {I : Type} (s : Finset I) (f g : I → Factor D)
    (hg : ∀ t, Grid b (f t) (g t)) :
    DiagonalOnly D b s.card (fun z => diag fun a =>
      ∑ t ∈ s, f t a z.1 * g t z.2.1 z.2.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert (DiagonalOnly.empty (D := D) (b := b)) using 1
    funext z
    ext i j
    simp [diag, Matrix.diagonal_apply, Matrix.one_apply]
  | @insert t s ht ih =>
    rw [Finset.card_insert_of_notMem ht]
    convert DiagonalOnly.product ih (f t) (g t) (hg t) using 1
    funext z
    ext i j
    simp only [diag, Matrix.diagonal_mul, Finset.sum_insert ht]
    by_cases hij : i = j
    · subst j
      simp [phase_add]
    · simp [hij]

abbrev Input (D : ℕ) := Bit × Fin D
variable {F : Type} [DecidableEq F]

def exponent (C : Input D → Fin L → F) (z : Label D) (a : Bit) : ℝ :=
  (agreeCount C (a,z.1) z.2 : ℝ) / L

theorem agreement_circuit [Fintype F] (C : Input D → Fin L → F)
    (hl : 0 < L) (hd : L ∣ 2^b) :
    DiagonalOnly D b (L * Fintype.card F) (fun z => diag (exponent C z)) := by
  let f : Fin L × F → Factor D :=
    fun t a i => if C (a,i) t.1 = t.2 then 1 / (L:ℝ) else 0
  let g : Fin L × F → Factor D :=
    fun t a i => if C (a,i) t.1 = t.2 then 1 else 0
  have hg : ∀ t, Grid b (f t) (g t) := by
    intro t a i c j
    obtain ⟨r,hr⟩ := hd
    by_cases ha : C (a,i) t.1 = t.2 <;> by_cases hc : C (c,j) t.1 = t.2
    · refine ⟨r, ?_⟩
      have h : (2:ℝ)^b = L * (r:ℝ) := by exact_mod_cast hr
      simp [f,g,ha,hc,h]
      field_simp
    all_goals exact ⟨0, by simp [f,g,ha,hc]⟩
  have hs := sum_products Finset.univ f g hg
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hs
  convert hs using 1
  funext z
  congr 1
  funext a
  rw [Fintype.sum_prod_type]
  unfold exponent agreeCount
  rw [← Finset.sum_boole, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp [f,g,ite_mul,eq_comm]
end EqualityPhase
