import Separation
/-! Construct a legal exact equality oracle at every size by one indicator
product per register value. This also checks that the hypotheses can hold. -/
noncomputable section
namespace EqualityPhase
open Matrix
variable {D : ℕ}

def indicator (p : Bit × Fin D) : Factor D :=
  fun a i => if (a,i) = p then 1 else 0

lemma grid_indicator (p : Bit × Fin D) (b : ℕ) :
    Grid b (indicator p) (indicator p) := by
  intro a i c j
  by_cases h : (a,i) = p <;> by_cases k : (c,j) = p
  · exact ⟨2^b, by simp [indicator,h,k]⟩
  all_goals exact ⟨0, by simp [indicator,h,k]⟩

def partialTarget (S : Finset (Bit × Fin D)) : Op D :=
  fun z => diag fun a =>
    if (a,z.1) ∈ S ∧ (a,z.1) = (z.2.1,z.2.2) then 1 else 0

theorem partial_exact (S : Finset (Bit × Fin D)) (b : ℕ) :
    Circuit D b S.card (partialTarget S) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : partialTarget (∅ : Finset (Bit × Fin D)) = fun _ => 1 := by
      funext z
      ext i j
      simp [partialTarget, diag, Matrix.diagonal_apply, Matrix.one_apply]
    rw [he, Finset.card_empty]
    exact Circuit.empty
  | @insert p S hp ih =>
    rw [Finset.card_insert_of_notMem hp]
    have hh := Circuit.product ih _ _ (grid_indicator p b)
    convert hh using 1
    funext z
    ext a c
    unfold partialTarget diag
    rw [Matrix.diagonal_mul]
    by_cases hac : a = c
    · subst c
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← phase_add]
      congr 1
      by_cases ha : (a,z.1) = p
      · by_cases hz : (z.2.1,z.2.2) = p
        · simp [indicator, ha, hz, hp]
        · simp [indicator, ha, hz, hp, Ne.symm hz]
      · simp [indicator, ha]
    · simp [hac]

theorem exact_example (D b : ℕ) :
    Circuit D b (2*D) (target 0) ∧ Close (D := D) (target 0) 0 := by
  constructor
  · have h := partial_exact (D := D) Finset.univ b
    have he : partialTarget (D := D) Finset.univ = target 0 := by
      funext z
      obtain ⟨i,c,j⟩ := z
      simp [partialTarget, target, Prod.mk.injEq]
    rw [he] at h
    simpa [Bit] using h
  · refine ⟨le_rfl,0,?_⟩
    intro ψ _
    simp [energy]

end EqualityPhase
#print axioms EqualityPhase.exact_example
#print axioms EqualityPhase.theorem2
