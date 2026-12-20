import Tree
import Circuit
noncomputable section
namespace EqualityPhase.Two
open Complex Classical
variable {m : ℕ}
def xorBit (a c : Bit) : Bit :=
  if a = 0 then c else if c = 0 then 1 else 0

def flip : Gate m := fun ψ z a => ψ (z.1,xorBit a z.2.1,z.2.2) a

lemma flip_build : Builds m 3 flip := by
  have h1 := Builds.hc.seq ((Builds.prod (m := m)
    (fun a _ => if a = 0 then 0 else 4) (fun c _ => if c = 0 then 0 else 1)).seq Builds.hc)
  convert h1 using 1
  funext ψ z a
  obtain ⟨i,c,j⟩ := z
  fin_cases a <;> fin_cases c <;> simp [flip,xorBit,HC,H,prod]
  · linear_combination (-(2 * ψ (i,0,j) 0)) * hsq
  · linear_combination (-(2 * ψ (i,1,j) 0)) * hsq
  · linear_combination (-(2 * ψ (i,1,j) 1)) * hsq
  · linear_combination (-(2 * ψ (i,0,j) 1)) * hsq

def oracle : Gate m := fun ψ z a =>
  if a = z.2.1 ∧ z.1 = z.2.2 then -ψ z a else ψ z a

lemma restore : (oracle : Gate m) =
    flip ∘ (ctrl (fun z => z.2.1 = 0 ∧ z.1 = z.2.2) Neg.neg ∘ flip) := by
  funext ψ z a
  obtain ⟨i,c,j⟩ := z
  by_cases he : i = j <;> fin_cases a <;> fin_cases c <;>
    simp [oracle,flip,ctrl,xorBit,he]

def flag (d : Bit) (k : ℤ) : Side 0 := fun a _ => if a = d then k else 0

lemma single : Builds 0 2 oracle := by
  have h1 := (Builds.prod (flag 0 4) (flag 0 1)).seq (Builds.prod (flag 1 4) (flag 1 1))
  convert h1 using 1
  funext ψ z a
  obtain ⟨i,c,j⟩ := z
  have he : i = j := Subsingleton.elim _ _
  fin_cases a <;> fin_cases c <;> simp [oracle,prod,flag,he]

/-- m inactive bits per side and one active bit per side. -/
theorem exact_cost (m : ℕ) :
    ∃ r, r ≤ 9*(m+1)^2 ∧ Builds m r oracle := by
  by_cases h : m = 0
  · subst m
    exact ⟨2,by decide,single⟩
  obtain ⟨r,hr,hu⟩ := (tree (m+1) (by omega) (tests m) tests_cost).2 (by omega)
  rw [all_eq] at hu
  rw [restore]
  exact ⟨3+(r+3), by omega, flip_build.seq (hu.seq flip_build)⟩
end EqualityPhase.Two
#print axioms EqualityPhase.Two.exact_cost
