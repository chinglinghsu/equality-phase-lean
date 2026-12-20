import Exact
/-! Relabel the inactive words by the finite indices used in Phase II.
All amplitude identities quantify over arbitrary complex states. -/
noncomputable section
namespace EqualityPhase.Two
open Matrix
variable {m : ℕ}
def index (m : ℕ) : Word m ≃ Fin (2^m) :=
  Fintype.equivFinOfCardEq (by simp [Word,Bit])

def label (z : Key m) : Label (2^m) := (index m z.1,z.2.1,index m z.2.2)

def asFactor (f : Side m) (d : ℝ) : Factor (2^m) :=
  fun a i => (f a ((index m).symm i) : ℝ) / d

lemma product_grid (f g : Side m) : Grid 2 (asFactor f 4) (asFactor g 1) := by
  intro a i c j
  refine ⟨f a ((index m).symm i) * g c ((index m).symm j), ?_⟩
  unfold asFactor
  rw [Int.cast_mul]
  ring

lemma product_action (f g : Side m) (ψ : State m) (z : Key m) :
    prod f g ψ z = diag (fun a => asFactor f 4 a (label z).1 *
      asFactor g 1 (label z).2.1 (label z).2.2) *ᵥ ψ z := by
  funext a
  unfold diag
  rw [Matrix.mulVec_diagonal]
  simp only [asFactor,label,Equiv.symm_apply_apply,prod,step,Int.cast_mul]
  congr 2
  ring

lemma target_action (ψ : State m) (z : Key m) :
    oracle ψ z = target 0 (label z) *ᵥ ψ z := by
  funext a
  unfold target diag
  rw [Matrix.mulVec_diagonal]
  by_cases he : a = z.2.1 ∧ z.1 = z.2.2 <;> simp [oracle,label,he]

/-- Both H positions are input bits. The cost counts every H and product
instruction, and the action agrees exactly with the original target at phase 0. -/
theorem two_active (n : ℕ) (hn : 1 ≤ n) :
    ∃ (r : ℕ) (U : Gate (n-1)), r ≤ 9*n^2 ∧ Builds (n-1) r U ∧
      ∀ (ψ : State (n-1)) (z : Key (n-1)), U ψ z = target 0 (label z) *ᵥ ψ z := by
  obtain ⟨r,hr,hu⟩ := exact_cost (n-1)
  rw [Nat.sub_add_cancel hn] at hr
  exact ⟨r,oracle,hr,hu,target_action⟩

end EqualityPhase.Two
#print axioms EqualityPhase.Two.product_grid
#print axioms EqualityPhase.Two.product_action
#print axioms EqualityPhase.Two.two_active
