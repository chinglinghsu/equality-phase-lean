import Parameters
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Minimum product counts for every model between the two verified gate sets. -/
noncomputable section
namespace EqualityPhase
open Classical
open scoped Real

structure Model where
  accepts : ∀ {D : ℕ}, ℕ → ℕ → Op D → Prop
  includes : ∀ {D b r} {U : Op D}, DiagonalOnly D b r U → accepts b r U
  restricts : ∀ {D b r} {U : Op D}, accepts b r U → Circuit D b r U

def zeroModel : Model := ⟨fun {_} b r U => DiagonalOnly _ b r U, fun h => h,
  fun h => h.circuit⟩
def oneModel : Model := ⟨fun {_} b r U => Circuit _ b r U, fun h => h.circuit,
  fun h => h⟩

def feasible (A : Model) (n b : ℕ) (ε : ℝ) (r : ℕ) :=
  ∃ U : Op (2^(n-1)), A.accepts b r U ∧ Close U ε

def cost (A : Model) (n b : ℕ) (ε : ℝ) : ℕ :=
  if h : ∃ r, feasible A n b ε r then Nat.find h else 0

lemma choose_box (r q : ℕ) : (r+q).choose q ≤ (r+1)^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ← Nat.add_assoc]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos q)
    rw [← Nat.succ_mul_choose_eq]
    calc
      _ ≤ ((r+1)*(q+1)) * (r+1)^q := Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by rw [Nat.succ_eq_add_one]; ring

abbrev lg := Real.logb 2
lemma lg_two : lg 2 = 1 := Real.logb_self_eq_one (by norm_num)
lemma lg_pow (m : ℕ) : lg ((2:ℝ)^m) = m := by
  rw [lg,Real.logb_pow, Real.logb_self_eq_one (by norm_num),mul_one]
lemma lg_mono {x y : ℝ} (h : 0 < x) (hxy : x ≤ y) : lg x ≤ lg y :=
  Real.logb_le_logb_of_le (by norm_num) h hxy

variable {n b : ℕ} {ε : ℝ}
lemma small (he : ε < radius) : 2*ε < π := by
  unfold radius at he
  linarith [Real.pi_pos, Real.sin_le (show 0 ≤ π/8 by positivity)]

lemma attainable (A : Model) (b : ℕ) (hn : 2 ≤ n) (hp : 0 < ε) (he : ε < radius) :
    feasible A n b ε (cost A n b ε) := by
  obtain ⟨m,U,hd,hc,_⟩ := precision_cost n b b ε (by omega) le_rfl hp (small he)
  have h : ∃ r, feasible A n b ε r := ⟨_,U,A.includes hd,hc⟩
  rw [cost,dif_pos h]
  exact Nat.find_spec h

theorem cost_lower (A : Model) (b : ℕ) (hn : 2 ≤ n) (hp : 0 < ε) (he : ε < radius) :
    0 < cost A n b ε ∧ (n:ℝ)/2^b ≤ lg (cost A n b ε) + 2 := by
  let r := cost A n b ε
  obtain ⟨U,hU,hc⟩ := attainable A b hn hp he
  have h : 2^(n-1) ≤ (r+1)^(2^b) :=
    (lower_bound (A.restricts hU) hc he).trans (choose_box _ _)
  have hr : 0 < r := by
    by_contra! hz
    have hh : 1 < (2:ℕ)^(n-1) := one_lt_pow₀ (by decide) (by omega)
    rw [show r = 0 by omega,zero_add,one_pow] at h
    omega
  refine ⟨hr,?_⟩
  have hx := lg_mono (by positivity : (0:ℝ) < 2^(n-1))
    (show (2:ℝ)^(n-1) ≤ (2*(r:ℝ))^(2^b) by
      exact_mod_cast h.trans (Nat.pow_le_pow_left (by omega : r+1 ≤ 2*r) _))
  rw [lg_pow, lg, Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
    Real.logb_self_eq_one (by norm_num),Nat.cast_sub (by omega : 1 ≤ n)] at hx
  push_cast at hx
  change (n:ℝ)/2^b ≤ Real.logb 2 r + 2
  rw [div_le_iff₀ (by positivity)]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b)]

lemma cost_upper (A : Model) (b : ℕ) (hn : 2 ≤ n) (hp : 0 < ε) (he : ε < radius) :
    lg (cost A n b ε) ≤ 1 + 2 * lg n + π/(2*ε) * ((n:ℝ)/2^b + 2) := by
  let t := min b (Nat.log 2 n)
  obtain ⟨m,U,hd,hc,hm⟩ := precision_cost n b t ε (by omega) (min_le_left _ _) hp (small he)
  have h : feasible A n b ε (2^m) := ⟨U,A.includes hd,hc⟩
  have hx : cost A n b ε ≤ 2^m := by
    rw [cost,dif_pos (show ∃ r, feasible A n b ε r from ⟨_,h⟩)]
    exact Nat.find_min' _ h
  have hy := lg_mono (by exact_mod_cast (cost_lower A b hn hp he).1 :
    (0:ℝ) < cost A n b ε) (show (cost A n b ε:ℝ) ≤ 2^m by exact_mod_cast hx)
  rw [lg_pow] at hy
  have ht : (t:ℝ) ≤ lg n := by
    rw [← lg_pow t]
    apply lg_mono (by positivity)
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right b (Nat.log 2 n))).trans
      (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  have hq : (n:ℝ)/2^t ≤ (n:ℝ)/2^b + 2 := by
    unfold t
    rcases le_total b (Nat.log 2 n) with h1|h1
    · rw [min_eq_left h1]; linarith
    rw [min_eq_right h1]
    have hf : (n:ℝ) < 2^(Nat.log 2 n).succ := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ] at hf
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [show π*n/(2*ε*2^t) = π/(2*ε)*((n:ℝ)/2^t) by ring] at hm
  linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ π/(2*ε))]
end EqualityPhase
