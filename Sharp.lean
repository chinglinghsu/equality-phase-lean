import Bridge
import Mathlib.Data.Nat.Log
noncomputable section
namespace EqualityPhase.Two
open Classical
variable {m : ℕ}

/-- The affine envelope on p ≤ n ≤ 2p, written without truncated subtraction.
The root saves eight gates compared with a subtree. -/
def Envelope (P : ℕ → Test m) (n p : ℕ) : Prop :=
  (∃ r, r+4+12*p^2 ≤ 18*p*n ∧ Both r (allTests P n)) ∧
  (2 ≤ n → ∃ r, r+12+12*p^2 ≤ 18*p*n ∧ Builds m r (ctrl (allTests P n) Neg.neg))

lemma join_env (P : ℕ → Test m) (a b p : ℕ)
    (ha : ∃ r, r+4+12*p^2 ≤ 18*p*a ∧ Both r (allTests P a))
    (hb : ∃ s, s+4+12*p^2 ≤ 18*p*b ∧ Both s (allTests (fun i => P (a+i)) b)) :
    Envelope P (a+b) (p*2) := by
  obtain ⟨r,hr,pr⟩ := ha
  obtain ⟨s,hs,ps⟩ := hb
  unfold Envelope
  rw [split_tests]
  exact ⟨⟨_,by nlinarith,combine pr ps⟩, fun _ => ⟨_,by nlinarith,root pr ps⟩⟩

theorem envelope (k n : ℕ) (P : ℕ → Test m)
    (hp : ∀ i, ∃ r, r ≤ 2 ∧ Both r (P i))
    (lo : 2^k ≤ n) (hi : n ≤ 2^k * 2) : Envelope P n (2^k) := by
  induction k generalizing n P with
  | zero =>
    norm_num at lo hi ⊢
    interval_cases n
    · obtain ⟨r,hr,pr⟩ := (tree 1 le_rfl P hp).1
      exact ⟨⟨r,by norm_num; omega,pr⟩,fun h => by omega⟩
    · obtain ⟨r,hr,pr⟩ := (tree 1 le_rfl P hp).1
      obtain ⟨s,hs,ps⟩ := (tree 1 le_rfl (fun i => P (1+i)) (fun i => hp (1+i))).1
      unfold Envelope
      rw [show (2:ℕ) = 1+1 by rfl,split_tests]
      norm_num at hr hs
      exact ⟨⟨_,by norm_num; omega,combine pr ps⟩,fun _ => ⟨_,by norm_num; omega,root pr ps⟩⟩
  | succ k ih =>
    rw [pow_succ] at lo hi ⊢
    let a := n/2
    let b := n-a
    have h : n = a+b := by omega
    rw [h]
    exact join_env P a b _ (ih a P hp (by omega) (by omega)).1
      (ih b _ (fun i => hp (a+i)) (by omega) (by omega)).1

theorem sharp_cost (m : ℕ) :
    ∃ r, 4*r ≤ 27*(m+1)^2 ∧ Builds m r oracle := by
  by_cases h : m = 0
  · subst m
    exact ⟨2,by decide,single⟩
  let k := Nat.log 2 (m+1)
  have hi : m+1 ≤ 2^k*2 := by
    rw [← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  obtain ⟨r,hr,hu⟩ := (envelope k (m+1) (tests m) tests_cost
    (Nat.pow_log_le_self 2 (by omega)) hi).2 (by omega)
  rw [all_eq] at hu
  rw [restore]
  refine ⟨3+(r+3), ?_, flip_build.seq (hu.seq flip_build)⟩
  have hs : 72*2^k*(m+1) ≤ 27*(m+1)^2 + 48*(2^k)^2 := by
    have hsq := sq_nonneg (3*((m:ℤ)+1) - 4*2^k)
    zify
    nlinarith
  nlinarith only [hr,hs]
end EqualityPhase.Two
