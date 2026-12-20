import Leaves
noncomputable section
namespace EqualityPhase.Two
open Classical
variable {m : ℕ}

def allTests (P : ℕ → Test m) (n : ℕ) : Test m := fun z => ∀ i, i < n → P i z

lemma split_tests (P : ℕ → Test m) (a b : ℕ) :
    allTests P (a+b) = fun z => allTests P a z ∧ allTests (fun i => P (a+i)) b z := by
  funext z
  apply propext
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun i hi => h (a+i) (by omega)⟩
  · rintro ⟨ha,hb⟩ i hi
    by_cases h : i < a
    · exact ha i h
    · have t := hb (i-a) (by omega)
      dsimp only at t
      rwa [Nat.add_sub_of_le (by omega : a ≤ i)] at t

/-- Balance without padding. A non-root combination costs twelve additional
instructions, a root costs four. Counts include both inverse subcircuits. -/
theorem tree (n : ℕ) (hn : 1 ≤ n) (P : ℕ → Test m)
    (hp : ∀ i, ∃ r, r ≤ 2 ∧ Both r (P i)) :
    (∃ r, r+7 ≤ 9*n^2 ∧ Both r (allTests P n)) ∧
    (2 ≤ n → ∃ r, r+15 ≤ 9*n^2 ∧ Builds m r (ctrl (allTests P n) Neg.neg)) := by
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      obtain ⟨r,hr,hb⟩ := hp 0
      have he : allTests P 1 = P 0 := by
        funext z
        simp [allTests]
      rw [he]
      exact ⟨⟨r, by omega, hb⟩, fun h => by omega⟩
    let a := n/2
    let b := n-a
    have he : n = a+b := by omega
    obtain ⟨r,hr,pr⟩ := (ih a (by omega) (by omega) P hp).1
    obtain ⟨s,hs,ps⟩ := (ih b (by omega) (by omega) (fun i => P (a+i))
      (fun i => hp (a+i))).1
    have hc : 2*r+2*s+19 ≤ 9*n^2 := by
      have hd : b = a ∨ b = a+1 := by omega
      rcases hd with hd|hd <;> rw [he] <;> rw [hd] at hs ⊢ <;> nlinarith
    rw [he,split_tests]
    rw [he] at hc
    exact ⟨⟨_,by omega,combine pr ps⟩, fun _ => ⟨_,by omega,root pr ps⟩⟩

def tests (m : ℕ) : ℕ → Test m
  | 0 => fun z => z.2.1 = 0
  | i+1 => if h : i < m then fun z => z.1 ⟨i,h⟩ = z.2.2 ⟨i,h⟩ else fun _ => True

lemma tests_cost (i : ℕ) : ∃ r, r ≤ 2 ∧ Both r (tests m i) := by
  cases i with
  | zero => exact ⟨1,by decide,zero_both⟩
  | succ i =>
    rw [tests]
    split
    · rename_i h
      exact ⟨2,le_rfl,leaf_both (fun x => x ⟨i,h⟩) (fun x => x ⟨i,h⟩)⟩
    · refine ⟨2,le_rfl,?_⟩
      simpa using leaf_both (m := m) (fun _ => 0) (fun _ => 0)

lemma all_eq : allTests (tests m) (m+1) = fun z => z.2.1 = 0 ∧ z.1 = z.2.2 := by
  funext z
  apply propext
  constructor
  · intro h
    refine ⟨h 0 (by omega), ?_⟩
    funext i
    simpa [tests, i.isLt] using h (i.val+1) (by omega)
  · rintro ⟨hz,hw⟩ (_|i) hi
    · exact hz
    · simp [tests,show i < m by omega,hw]
end EqualityPhase.Two
