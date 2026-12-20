import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Basic

/-! A finite length Reed–Solomon agreement bound on an arbitrary input alphabet. -/
noncomputable section
namespace EqualityPhase
open Polynomial

variable {I F : Type} {K L : ℕ}

def agreeCount [DecidableEq F] (C : I → Fin L → F) (x y : I) :=
  (Finset.univ.filter fun t => C x t = C y t).card

@[simp] lemma agreeCount_self [DecidableEq F] (C : I → Fin L → F) (x : I) :
    agreeCount C x x = L := by simp [agreeCount]

theorem agreement_code [Fintype I] (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (capacity : Fintype.card I ≤ Fintype.card F ^ K)
    (points : L ≤ Fintype.card F) :
    ∃ C : I → Fin L → F, ∀ x y, x ≠ y → agreeCount C x y ≤ K - 1 := by
  obtain ⟨enc⟩ : Nonempty (I ↪ (Fin K → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using capacity)
  obtain ⟨pts⟩ : Nonempty (Fin L ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using points)
  let P : I → degreeLT F K := fun x => (degreeLTEquiv F K).symm (enc x)
  have hinj : Function.Injective P := (degreeLTEquiv F K).symm.injective.comp enc.injective
  refine ⟨fun x t => (P x).val.eval (pts t), ?_⟩
  intro x y hxy
  let A := (P x).val - (P y).val
  have hne : A ≠ 0 := sub_ne_zero.mpr fun h => hxy (hinj (Subtype.ext h))
  have hdeg : A.degree < K := mem_degreeLT.mp (Submodule.sub_mem _ (P x).property (P y).property)
  have hroot : A.roots.card < K := by
    exact_mod_cast (card_roots hne).trans_lt hdeg
  unfold agreeCount
  refine le_trans (Finset.card_le_card_of_injOn (t := A.roots.toFinset) pts ?_
    pts.injective.injOn) (A.roots.toFinset_card_le.trans (by omega))
  intro t ht
  have hh := (Finset.mem_filter.mp ht).2
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
  exact (eval_sub _ _ _).trans (sub_eq_zero.mpr hh)

end EqualityPhase
#print axioms EqualityPhase.agreement_code
