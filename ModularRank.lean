import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring

/-! The modular matrix bound for the equality-phase problem, v0.3, Section 4. -/
open Matrix Module
namespace ModularRank

/-- Lucas reads the bit at position b. -/
theorem digit (m b : ℕ) : m.choose (2^b) % 2 = m / (2^b) % 2 := by
  induction b generalizing m with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := 2) (n := m) (k := 2 * 2^b)
    rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.choose_zero_right, one_mul] at h
    exact Eq.trans h (ih (m / 2))

variable {D : ℕ}
abbrev Col (D : ℕ) := Fin D → ℝ

/-- Products of q generators, indexed by multisets so that order is forgotten. -/
def prodVec {I : Type} (f : I → Col D) (q : ℕ) (s : Sym I q) : Col D :=
  (s.toMultiset.map f).prod

def space {I : Type} (f : I → Col D) (q : ℕ) :=
  Submodule.span ℝ (Set.range (prodVec f q))

lemma mul_mem_space {I : Type} {f : I → Col D} {q : ℕ} {x y : Col D}
    (hx : x ∈ space f q) (hy : y ∈ Submodule.span ℝ (Set.range f)) :
    x * y ∈ space f (q+1) := by
  unfold space at hx
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨s,rfl⟩ := hx
    obtain ⟨i,rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨Sym.cons i s, ?_⟩
    unfold prodVec
    rw [Sym.coe_cons, Multiset.map_cons, Multiset.prod_cons, mul_comm]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact add_mem a b
  | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma falling_mem {I : Type} {f : I → Col D} (x : Col D)
    (hx : x ∈ Submodule.span ℝ (Set.range f))
    (ho : (1 : Col D) ∈ Submodule.span ℝ (Set.range f)) (s : ℝ) (q : ℕ) :
    (fun i => (descPochhammer ℝ q).eval (x i + s)) ∈ space f q := by
  induction q with
  | zero =>
    apply Submodule.subset_span
    refine ⟨⟨0, rfl⟩, ?_⟩
    change ((0 : Multiset I).map f).prod = _
    ext i
    simp
  | succ q ih =>
    have h := mul_mem_space ih (add_mem hx (Submodule.smul_mem _ (s - q) ho))
    convert h using 1
    ext i
    simp [descPochhammer_succ_eval, sub_eq_add_neg, add_assoc]

/-- Bound the rank of the shifted binomial transform, without charging an
extra rank for the shift. Include the constant column as a padding variable. -/
theorem binomial_rank (M : Matrix (Fin D) (Fin D) ℝ) (s : ℝ) (q : ℕ) :
    (Matrix.of fun i j => (descPochhammer ℝ q).eval (M i j + s) /
      (q.factorial : ℝ)).rank ≤ (M.rank + q).choose q := by
  classical
  let W := Submodule.span ℝ (Set.range M.col)
  let B := Module.finBasis ℝ W
  let f : Option (Fin (finrank ℝ W)) → Col D :=
    fun t => t.elim 1 (fun k => (B k).val)
  have ho : (1 : Col D) ∈ Submodule.span ℝ (Set.range f) :=
    Submodule.subset_span ⟨none, rfl⟩
  have hw : W ≤ Submodule.span ℝ (Set.range f) := by
    have hb := congrArg (Submodule.map W.subtype) B.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hb
    refine le_trans hb.ge (Submodule.span_mono ?_)
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨some k, rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono (show _ ≤ space f q from ?_)) ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    have hj : M.col j ∈ W := Submodule.subset_span ⟨j,rfl⟩
    have h := Submodule.smul_mem (space f q) (q.factorial : ℝ)⁻¹
      (falling_mem _ (hw hj) ho s q)
    convert h using 1
    ext i
    simp [Matrix.col, div_eq_inv_mul]
  · refine le_trans (finrank_range_le_card (R := ℝ) (prodVec f q)) ?_
    rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]
    change (finrank ℝ W + 1 + q - 1).choose q ≤ (finrank ℝ W + q).choose q
    exact Nat.choose_le_choose _ (by omega)

/-- An integral matrix reducing to the identity modulo two has full real rank. -/
theorem full_rank (A : Matrix (Fin D) (Fin D) ℤ)
    (h : (Int.castRingHom (ZMod 2)).mapMatrix A = 1) :
    ((Int.castRingHom ℝ).mapMatrix A).rank = D := by
  have hn : A.det ≠ 0 := by
    intro hz
    have hm := (Int.castRingHom (ZMod 2)).map_det A
    rw [h, Matrix.det_one, hz, map_zero] at hm
    exact zero_ne_one hm
  rw [Matrix.rank_of_isUnit, Fintype.card_fin]
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
  change (A.det : ℝ) ≠ 0
  exact_mod_cast hn

/-- The lower half gives parity zero, the upper half parity one. -/
theorem parity (m b : ℕ) :
    m.choose (2^b) % 2 = if m % (2 * 2^b) < 2^b then 0 else 1 := by
  rw [digit, ← Nat.mod_mul_left_div_self]
  split
  · exact Nat.div_eq_of_lt ‹_›
  · have hp : 0 < 2^b := by positivity
    have ht := Nat.mod_lt m (show 0 < 2 * 2^b by omega)
    apply Nat.div_eq_of_lt_le
    · simpa using (show 2^b ≤ m % (2 * 2^b) by omega)
    · simpa [mul_comm] using ht

/-- Residues in the upper semicircle occur precisely on the diagonal. -/
def Separated (M : Matrix (Fin D) (Fin D) ℤ) (s : ℤ) (b : ℕ) : Prop :=
  ∀ i j, (M i j + s) % (2 * 2^b) < 2^b ↔ i ≠ j

lemma nonnegative_bound (M : Matrix (Fin D) (Fin D) ℤ) (s : ℤ) (b : ℕ)
    (h : Separated M s b) (hp : ∀ i j, 0 ≤ M i j + s) :
    D ≤ (((Int.castRingHom ℝ).mapMatrix M).rank + 2^b).choose (2^b) := by
  let m := fun i j => (M i j + s).toNat
  have hm (i j : Fin D) : (m i j : ℤ) = M i j + s := Int.toNat_of_nonneg (hp i j)
  let A : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j => ((m i j).choose (2^b) : ℤ)
  have ha : (Int.castRingHom (ZMod 2)).mapMatrix A = 1 := by
    ext i j
    change (((m i j).choose (2^b) : ℤ) : ZMod 2) = _
    rw [Int.cast_natCast, ← ZMod.natCast_mod, parity, Matrix.one_apply]
    have hc : m i j % (2 * 2^b) < 2^b ↔ i ≠ j := by
      have hh := h i j
      rw [← hm] at hh
      exact_mod_cast hh
    simp only [hc, ne_eq]
    split <;> simp_all
  have he : (Int.castRingHom ℝ).mapMatrix A =
      Matrix.of fun i j => (descPochhammer ℝ (2^b)).eval
        (((Int.castRingHom ℝ).mapMatrix M) i j + (s : ℝ)) / ((2^b).factorial : ℝ) := by
    ext i j
    change (((m i j).choose (2^b) : ℤ) : ℝ) = (descPochhammer ℝ (2^b)).eval
      ((M i j : ℝ) + s) / ((2^b).factorial : ℝ)
    rw [Int.cast_natCast, Nat.cast_choose_eq_descPochhammer_div,
        ← Int.cast_natCast, hm, Int.cast_add]
  have hr := full_rank A ha
  rw [he] at hr
  exact hr.symm.le.trans (binomial_rank _ _ _)

/-- Phase I main result. No sign restriction on the entries or common shift.
Only the rank after casting to the reals is bounded. -/
theorem modular_rank (M : Matrix (Fin D) (Fin D) ℤ) (R b : ℕ) (s : ℤ)
    (hr : ((Int.castRingHom ℝ).mapMatrix M).rank ≤ R) (h : Separated M s b) :
    D ≤ (R + 2^b).choose (2^b) := by
  let N : ℤ := ∑ i, ∑ j, |M i j + s|
  have hl (i j : Fin D) : |M i j + s| ≤ N := by
    apply le_trans (Finset.single_le_sum (f := fun k => |M i k + s|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun l => ∑ k, |M l k + s|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  let L : ℤ := 2 * 2^b
  have hs : Separated M (s + L * N) b := by
    intro i j
    rw [← add_assoc, show L = 2 * 2^b from rfl, Int.add_mul_emod_self_left]
    exact h i j
  have hn (i j : Fin D) : 0 ≤ M i j + (s + L * N) := by
    have hN := (abs_nonneg _).trans (hl i j)
    have hL : 1 ≤ L := by
      have ht : (1 : ℤ) ≤ 2^b := one_le_pow₀ (by decide)
      unfold L
      omega
    have hb := mul_le_mul_of_nonneg_right hL hN
    have hd := (neg_le_abs (M i j + s)).trans (hl i j)
    omega
  exact (nonnegative_bound M _ b hs hn).trans
    (Nat.choose_le_choose _ (Nat.add_le_add_right hr _))

/-- An open interval of integral length q selects at most q consecutive integers.
The same shift works even when the left endpoint is integral. -/
lemma interval_shift (a q : ℤ) (t : ℝ) (h₁ : t < a) (h₂ : (a : ℝ) < t + q) :
    0 ≤ a + (-⌊t⌋ - 1) ∧ a + (-⌊t⌋ - 1) < q := by
  have ha : ⌊t⌋ < a := by exact_mod_cast (Int.floor_le t).trans_lt h₁
  have hb : a < ⌊t⌋ + 1 + q := by
    have hc := h₂.trans (add_lt_add_right (Int.lt_floor_add_one t) (q : ℝ))
    exact_mod_cast hc
  omega

/-- The scalar error hypothesis is the strict half-circle consequence of (1),
after multiplying through by Q. One real offset must serve all entries. -/
def Arc (M : Matrix (Fin D) (Fin D) ℤ) (b : ℕ) (offset : ℝ) : Prop :=
  ∀ i j, ∃ k : ℤ,
    |(M i j : ℝ) - (2:ℝ)^b * (offset + (if i = j then 1 else 0) + 2*k)| <
      (2:ℝ)^b / 2

lemma arc_separated (M : Matrix (Fin D) (Fin D) ℤ) (b : ℕ) (offset : ℝ)
    (h : Arc M b offset) : ∃ s, Separated M s b := by
  let q : ℤ := 2^b
  let t : ℝ := q * offset - q / 2
  let s := -⌊t⌋ - 1
  refine ⟨s, ?_⟩
  intro i j
  obtain ⟨k,hk⟩ := h i j
  have hq : (q : ℝ) = 2^b := by simp [q]
  rw [← hq, abs_lt] at hk
  let d : ℤ := if i = j then q else 0
  let a := M i j - 2*q*k - d
  have ha : t < (a : ℝ) ∧ (a : ℝ) < t + q := by
    unfold a d t
    split <;> rename_i he <;> simp only [he, ↓reduceIte] at hk ⊢ <;>
      push_cast <;> constructor <;> linarith
  have hh : 0 ≤ a + s ∧ a + s < q := interval_shift a q t ha.1 ha.2
  have hm : M i j + s = (a + s + d) + 2*q*k := by unfold a; ring
  change (M i j + s) % (2*q) < q ↔ i ≠ j
  rw [hm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt]
  all_goals unfold d; split <;> omega

/-- End-to-end scalar form, including the offset and arbitrary integer wraps. -/
theorem arc_rank (M : Matrix (Fin D) (Fin D) ℤ) (R b : ℕ) (offset : ℝ)
    (hr : ((Int.castRingHom ℝ).mapMatrix M).rank ≤ R) (h : Arc M b offset) :
    D ≤ (R + 2^b).choose (2^b) := by
  obtain ⟨s,hs⟩ := arc_separated M b offset h
  exact modular_rank M R b s hr hs

/-- A direct interface for sums of real products, with the paper's dimension.
The factors themselves need not take values on any grid. -/
theorem product_bound (n R b : ℕ)
    (f g : Fin R → Fin (2^(n-1)) → ℝ)
    (M : Matrix (Fin (2^(n-1))) (Fin (2^(n-1))) ℤ)
    (grid : ∀ i j, (M i j : ℝ) = (2:ℝ)^b * ∑ l, f l i * g l j)
    (offset : ℝ) (h : Arc M b offset) :
    2^(n-1) ≤ (R + 2^b).choose (2^b) := by
  let U := Matrix.of fun i l => (2:ℝ)^b * f l i
  let V := Matrix.of fun l j => g l j
  have he : (Int.castRingHom ℝ).mapMatrix M = U * V := by
    ext i j
    change (M i j : ℝ) = _
    rw [grid, Finset.mul_sum, Matrix.mul_apply]
    simp only [U, V, Matrix.of_apply, mul_assoc]
  apply arc_rank M R b offset _ h
  rw [he]
  exact (Matrix.rank_mul_le_left U V).trans U.rank_le_width

end ModularRank

#print axioms ModularRank.digit
#print axioms ModularRank.binomial_rank
#print axioms ModularRank.full_rank
#print axioms ModularRank.modular_rank
#print axioms ModularRank.arc_rank
#print axioms ModularRank.product_bound
