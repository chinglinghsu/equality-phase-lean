import HalfTree
noncomputable section
namespace EqualityPhase.Two.Half
open Complex Classical
variable {m : ℕ}
def allTests (P : ℕ → Pred m) (n : ℕ) : Pred m := fun z w => ∀ i, i < n → P i z w

lemma split_tests (P : ℕ → Pred m) (a b : ℕ) :
    allTests P (a+b) = fun z w => allTests P a z w ∧ allTests (fun i => P (a+i)) b z w := by
  funext z w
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

def Bound (P : ℕ → Pred m) (n p : ℕ) : Prop :=
  ∃ r, 3*r+20+88*p^2 = 132*p*n ∧ Run m r (condOp (allTests P n) A)

theorem balanced (k n : ℕ) (P : ℕ → Pred m)
    (hp : ∀ i, Run m 8 (condOp (P i) A))
    (lo : 2^k ≤ n) (hi : n ≤ 2^k * 2) : Bound P n (2^k) := by
  induction k generalizing n P with
  | zero =>
    norm_num at lo hi ⊢
    interval_cases n
    · have e : allTests P 1 = P 0 := by funext i l; simp [allTests]
      unfold Bound
      rw [e]
      exact ⟨8,by decide,hp 0⟩
    · have e : allTests P 2 = fun i l => P 0 i l ∧ P 1 i l := by
        funext i l
        apply propext
        constructor
        · intro h
          exact ⟨h 0 (by decide),h 1 (by decide)⟩
        · rintro ⟨h,g⟩ i hi
          interval_cases i <;> assumption
      unfold Bound
      rw [e]
      exact ⟨_,by norm_num,join (hp 0) (hp 1)⟩
  | succ k ih =>
    rw [pow_succ] at lo hi ⊢
    let a := n/2
    let b := n-a
    have h : n = a+b := by omega
    obtain ⟨r,hr,pr⟩ := ih a P hp (by omega) (by omega)
    obtain ⟨t,ht,pt⟩ := ih b (fun i => P (a+i)) (fun i => hp (a+i)) (by omega) (by omega)
    unfold Bound
    rw [h,split_tests]
    exact ⟨_,by nlinarith,join pr pt⟩

def coord (m k : ℕ) (i : Word m) : Bit := if h : k < m then i ⟨k,h⟩ else 0
def tests (m k : ℕ) : Pred m := fun i l => coord m k i = coord m k l
lemma equal : allTests (tests m) m = fun i l => i = l := by
  funext i l
  apply propext
  constructor
  · intro h
    funext k
    simpa [tests,coord,k.isLt] using h k.val k.isLt
  · rintro rfl k _
    rfl

lemma finalAction : act (m := m) (fun i l => condOp (fun x y => x = y) B i l ∘ sw ∘
    condOp (fun x y => x = y) B i l ∘ sw) = oracle := by
  funext ψ k a
  obtain ⟨i,c,l⟩ := k
  by_cases e : i = l <;> fin_cases a <;> fin_cases c <;>
    simp [act,condOp,sw,B,e,oracle,← mul_assoc]

lemma base : Executes 0 2 oracle := by
  have h1 := (Run.term (flag 0 2) (flag 0 1)).seq (Run.term (flag 1 2) (flag 1 1))
  convert h1.full using 1
  funext ψ k a
  obtain ⟨i,c,l⟩ := k
  have e : i = l := Subsingleton.elim _ _
  fin_cases a <;> fin_cases c <;> norm_num [oracle,act,pulse,flag,e,show step (2*2) = -1 from s4]

theorem half_cost (m : ℕ) : ∃ r, r ≤ 66*(m+1)^2 ∧ Executes m r oracle := by
  by_cases h : m = 0
  · subst m
    exact ⟨2,by decide,base⟩
  let k := Nat.log 2 m
  have hi : m ≤ 2^k*2 := by
    rw [← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  obtain ⟨r,hr,pr⟩ := balanced k m (tests m) (fun i => runLeaf (coord m i) (coord m i))
    (Nat.pow_log_le_self 2 h) hi
  rw [equal] at pr
  have e := (finish pr).full
  rw [finalAction] at e
  refine ⟨_,?_,e⟩
  have hs : 264*2^k*m ≤ 99*m^2 + 176*(2^k)^2 := by
    have hsq := sq_nonneg (3*(m:ℤ) - 4*2^k)
    zify
    nlinarith
  nlinarith only [hr,hs,Nat.zero_le m]

open Matrix
/-- Appendix A. Every phase instruction satisfies Grid 1. Both H positions
are input positions. The target phase is exact on all complex states. -/
theorem half_exact (n : ℕ) (hn : 1 ≤ n) :
    ∃ (r : ℕ) (U : Gate (n-1)), r ≤ 66*n^2 ∧ Executes (n-1) r U ∧
      ∀ (ψ : State (n-1)) (k : Key (n-1)), U ψ k = target 0 (label k) *ᵥ ψ k := by
  obtain ⟨r,hr,hu⟩ := half_cost (n-1)
  rw [Nat.sub_add_cancel hn] at hr
  exact ⟨r,oracle,hr,hu,target_action⟩
end EqualityPhase.Two.Half
