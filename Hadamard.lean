import Threshold

noncomputable section
namespace EqualityPhase
open Matrix Two

/-- The actual normalized Hadamard used by the state-vector construction. -/
def had : Block := !![h,h;h,-h]

lemma had_apply (v : Pair) : had *ᵥ v = H v := by
  funext a
  fin_cases a <;> simp [had, H, Matrix.mulVec, dotProduct, Bit, Fin.sum_univ_two] <;> ring

lemma had_unit : had ∈ Matrix.unitaryGroup Bit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hc : (starRingEnd ℂ) h = h := Complex.conj_ofReal _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [had, Matrix.mul_apply, Bit, Fin.sum_univ_two, hc, hsq] <;> ring

/-- Only Hadamards are allowed at the first active position. -/
inductive HadOnly (D b : ℕ) : ℕ → Op D → Prop
| empty : HadOnly D b 0 (fun _ => 1)
| mix {r U} (prev : HadOnly D b r U) : HadOnly D b r (fun z => had * U z)
| product {r U} (prev : HadOnly D b r U) (f g : Factor D) (hg : Grid b f g) :
    HadOnly D b (r+1)
      (fun z => diag (fun a => f a z.1 * g z.2.1 z.2.2) * U z)

variable {D b r s : ℕ} {U V : Op D}
lemma HadOnly.circuit (u : HadOnly D b r U) : Circuit D b r U := by
  induction u with
  | empty => exact Circuit.empty
  | mix _ ih => exact ih.localGate had had_unit
  | product _ f g hg ih => exact ih.product f g hg

lemma DiagonalOnly.hadOnly (u : DiagonalOnly D b r U) : HadOnly D b r U := by
  induction u with
  | empty => exact HadOnly.empty
  | product _ f g hg ih => exact ih.product f g hg

lemma HadOnly.seq (u : HadOnly D b r U) (v : HadOnly D b s V) :
    HadOnly D b (r+s) (fun z => U z * V z) := by
  induction u with
  | empty => simpa using v
  | mix _ ih => simpa only [Matrix.mul_assoc] using ih.mix
  | product _ f g hg ih =>
    simpa only [Matrix.mul_assoc, Nat.add_right_comm _ 1 s] using ih.product f g hg

def hadamardModel : Model := ⟨fun {_} b r U => HadOnly _ b r U, fun h => h.hadOnly,
  fun h => h.circuit⟩

theorem hadamard_threshold (b : ℕ → ℕ) {ε : ℝ} (hp : 0 < ε) (he : ε < radius) :
    PolynomialCost hadamardModel b ε ↔ EnoughPrecision b :=
  threshold hadamardModel b hp he

theorem hadamard_uniform {ε : ℝ} (hp : 0 < ε) (he : ε < radius)
    (n b : ℕ) (hn : 16 ≤ n) (hq : (2:ℝ)^b ≤ n / lg n) :
    (1/2 : ℝ) * (n / (2:ℝ)^b) ≤ lg (cost hadamardModel n b ε) ∧
    lg (cost hadamardModel n b ε) ≤ (3 + Real.pi/ε) * (n / (2:ℝ)^b) :=
  uniform_cost hadamardModel hp he n b hn hq
end EqualityPhase
