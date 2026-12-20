import HalfBlocks
import Counted
noncomputable section
namespace EqualityPhase.Two.Half
open Complex Classical
variable {m r t : ℕ}
abbrev Family (m : ℕ) := Word m → Word m → Mat
def act (P : Family m) : Gate m := fun ψ k a =>
  P k.1 k.2.2 (fun b c => ψ (k.1,c,k.2.2) b) a k.2.1
def pulse (f g : Side m) : Family m :=
  fun i l x a c => step (2 * (f a i * g c l)) * x a c
inductive Run (m : ℕ) : ℕ → Family m → Prop
| left : Run m 1 (fun _ _ => ha)
| right : Run m 1 (fun _ _ => hc)
| term (f g : Side m) : Run m 1 (pulse f g)
| seq {r t} {P Q : Family m} (p : Run m r P) (q : Run m t Q) :
    Run m (r+t) (fun i l => P i l ∘ Q i l)

lemma Run.back {P : Family m} (p : Run m r P) :
    ∃ Q, Run m r Q ∧ ∀ i l x, P i l (Q i l x) = x := by
  induction p with
  | left => exact ⟨_,Run.left,fun _ _ x => congrFun hh x⟩
  | right => exact ⟨_,Run.right,fun _ _ x => congrFun hc2 x⟩
  | term f g =>
    refine ⟨_,Run.term (fun a i => -f a i) g,?_⟩
    intro i l x
    funext a c
    simp [pulse,← mul_assoc,← step_add]
  | seq p q ih ik =>
    obtain ⟨P,hP,eP⟩ := ih
    obtain ⟨Q,hQ,eQ⟩ := ik
    exact ⟨_,by rw [Nat.add_comm]; exact hQ.seq hP,by intros; simp [eQ,eP]⟩

lemma Run.reverse {P Q : Family m} (p : Run m r P)
    (h : ∀ i l, Q i l ∘ P i l = id) : Run m r Q := by
  obtain ⟨T,ht,he⟩ := p.back
  have e : Q = T := by
    funext i l x
    simpa [he] using congrFun (h i l) (T i l x)
  exact e.symm ▸ ht

/-- Full-state language, with the same interaction as Runs, now on Grid 1. -/
inductive Executes (m : ℕ) : ℕ → Gate m → Prop
| left : Executes m 1 HA
| right : Executes m 1 HC
| term (f g : Factor (2^m)) (hg : Grid 1 f g) : Executes m 1 (interaction f g)
| seq {r t} {P Q : Gate m} (p : Executes m r P) (q : Executes m t Q) :
    Executes m (r+t) (P ∘ Q)

lemma Run.full {P : Family m} (p : Run m r P) : Executes m r (act P) := by
  induction p with
  | left => exact Executes.left
  | right => exact Executes.right
  | term f g =>
    have hg : Grid 1 (asFactor f 2) (asFactor g 1) := by
      intro a i c l
      refine ⟨f a ((index m).symm i) * g c ((index m).symm l), ?_⟩
      unfold asFactor
      rw [Int.cast_mul]
      ring
    convert Executes.term _ _ hg using 1
    funext ψ k a
    unfold interaction liftBlock diag
    rw [Matrix.mulVec_diagonal]
    simp only [act,pulse,step,asFactor,label,Equiv.symm_apply_apply,Int.cast_mul,Int.cast_ofNat]
    congr 2
    ring
  | seq _ _ ih ik => exact ih.seq ik

lemma runD : Run m 1 (fun _ _ => d) := by
  convert Run.term (m := m) (fun a _ => if a = 0 then 0 else 2)
    (fun c _ => if c = 0 then 0 else 1) using 1
  funext i l x a c
  fin_cases a <;> fin_cases c <;> norm_num [pulse,d,show step (2*2) = -1 from s4]
lemma runS : Run m 1 (fun _ _ => s I) := by
  convert Run.term (m := m) (fun a _ => if a = 0 then 0 else 1) (fun _ _ => 1) using 1
  funext i l x a c
  fin_cases a <;> simp [pulse,s]
lemma runSi : Run m 1 (fun _ _ => s (-I)) := by
  apply runS.reverse
  intro i l
  funext x a c
  fin_cases a <;> simp [s,← mul_assoc]
lemma runZ : Run m 1 (fun _ _ => z) := by
  convert Run.term (m := m) (fun a _ => if a = 0 then 0 else 2) (fun _ _ => 1) using 1
  funext i l x a c
  fin_cases a <;> norm_num [pulse,s,z,show step (2*2) = -1 from s4]
end EqualityPhase.Two.Half
