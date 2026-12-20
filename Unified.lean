import Counted
import Sharp

noncomputable section
namespace EqualityPhase.Two
open Matrix
variable {m : ℕ}

def unlabel (z : Label (2^m)) : Key m :=
  ((index m).symm z.1,z.2.1,(index m).symm z.2.2)

@[simp] lemma label_inverse (z : Label (2^m)) : label (unlabel (m:=m) z) = z := by
  simp [label,unlabel]
@[simp] lemma inverse_label (z : Key m) : unlabel (label z) = z := by
  simp [label,unlabel]

/-- Apply the whole state map before taking any output coordinate. This permits
mixing of different c labels and uses one phase for all superpositions. -/
def Accurate (U : Gate m) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∃ θ : ℝ, ∀ ψ : Label (2^m) → Pair, energy ψ = 1 →
    energy (fun z => U (fun w => ψ (label w)) (unlabel z) - target θ z *ᵥ ψ z) ≤ ε^2

lemma accurate_lift (A : Op (2^m)) (ε : ℝ) :
    Accurate (liftBlock A) ε ↔ Close A ε := by
  simp only [Accurate, Close, liftBlock, label_inverse, Matrix.sub_mulVec]

lemma oracle_accurate : Accurate (m := m) oracle 0 := by
  refine ⟨le_rfl,0,?_⟩
  intro ψ _
  simp [target_action, energy]

theorem noHC_bound {r a : ℕ} {U : Gate m} {ε : ℝ}
    (hu : Runs m r a 0 U) (h : Accurate U ε) (he : ε < radius) :
    2^m ≤ (r+4).choose 4 := by
  obtain ⟨A,hA,rfl⟩ := hu.noHC rfl
  exact lower_bound hA.circuit ((accurate_lift A ε).mp h) he

theorem counted_exact (n : ℕ) (hn : 1 ≤ n) :
    ∃ r a c, Runs (n-1) r a c oracle ∧ 4*(r+a+c) ≤ 27*n^2 := by
  obtain ⟨s,hs,hb⟩ := sharp_cost (n-1)
  obtain ⟨r,a,c,hcost,hU⟩ := hb.counted
  rw [Nat.sub_add_cancel hn] at hs
  exact ⟨r,a,c,hU,by rwa [hcost]⟩

lemma exp_dominates (n : ℕ) (hn : 64 ≤ n) :
    (8*n^2)^4 < 2^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 64*(n+1) ≤ 65*n := by omega
    have ht := Nat.pow_le_pow_left h 8
    rw [mul_pow,mul_pow] at ht
    have hh : (8*(n+1)^2)^4 ≤ 2 * (8*n^2)^4 := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
      norm_num at ht ⊢
      linarith [Nat.zero_le (n^8)]
    have he : n+1-1 = n-1+1 := by omega
    rw [he,pow_succ' 2 (n-1)]
    exact lt_of_le_of_lt hh (Nat.mul_lt_mul_of_pos_left ih (by decide))

/-- A strict separation for the same state semantics and quarter grid.
Even the total gate budget of the exact witness is below the product count
of every qualifying circuit using only the first Hadamard position. -/
theorem separation (n : ℕ) (hn : 64 ≤ n) :
    ∃ r a c, Runs (n-1) r a c oracle ∧ Accurate (m := n-1) oracle 0 ∧
      4*(r+a+c) ≤ 27*n^2 ∧
      ∀ s d (V : Gate (n-1)) (ε : ℝ), Runs (n-1) s d 0 V →
        Accurate V ε → ε < radius → (2^(n-1) ≤ (s+4).choose 4 ∧ r+a+c < s) := by
  obtain ⟨r,a,c,hU,hcost⟩ := counted_exact n (by omega)
  refine ⟨r,a,c,hU,oracle_accurate,hcost,?_⟩
  intro s d V ε hv hε he
  have hl := noHC_bound hv hε he
  refine ⟨hl,?_⟩
  by_contra! hs
  have ht : s + 1 ≤ 8*n^2 := by nlinarith
  exact (exp_dominates n hn).not_ge
    (hl.trans ((choose_box s 4).trans (Nat.pow_le_pow_left ht 4)))

end EqualityPhase.Two
#print axioms EqualityPhase.Two.separation
