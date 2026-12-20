import Phase
/-! A basis state is (a,i;c,j), stored as the active coordinate a and the
unchanged label (i,c,j). The two registers have the same label type. -/
noncomputable section
namespace EqualityPhase
open Matrix
abbrev Label (D : ℕ) := Fin D × Bit × Fin D
abbrev Op (D : ℕ) := Label D → Block
abbrev Factor (D : ℕ) := Bit → Fin D → ℝ
variable {D b R : ℕ}

/-- Grid condition on the product itself, without reducing the exponent. -/
def Grid (b : ℕ) (f g : Factor D) : Prop :=
  ∀ a i c j, ∃ m : ℤ, (m : ℝ) = (2:ℝ)^b * (f a i * g c j)

/-- Inductive gate semantics. R counts product instructions with multiplicity. -/
inductive Circuit (D b : ℕ) : ℕ → Op D → Prop
| empty : Circuit D b 0 (fun _ => 1)
| localGate {r U} (prev : Circuit D b r U) (A : Block)
    (hu : A ∈ Matrix.unitaryGroup Bit ℂ) : Circuit D b r (fun z => A * U z)
| product {r U} (prev : Circuit D b r U) (f g : Factor D) (hg : Grid b f g) :
    Circuit D b (r+1)
      (fun z => diag (fun a => f a z.1 * g z.2.1 z.2.2) * U z)

variable {U : Op D}

theorem Circuit.unit (h : Circuit D b R U) (z : Label D) :
    U z ∈ Matrix.unitaryGroup Bit ℂ := by
  induction h with
  | empty => exact one_mem _
  | localGate _ _ hu ih => exact mul_mem hu ih
  | product _ _ _ _ ih => exact mul_mem (diag_unit _) ih

/-- Restrict c to zero only after evaluating the full circuit. -/
theorem Circuit.factor (h : Circuit D b R U) :
    ∃ (κ : ℝ) (F G : Fin R → Fin D → ℝ), ∀ i j,
      (U (i,0,j)).det = phase (κ + ∑ l, F l i * G l j) ∧
      ∃ m : ℤ, (m : ℝ) = (2:ℝ)^b * ∑ l, F l i * G l j := by
  induction h with
  | empty =>
    refine ⟨0, 0, 0, fun i j => ⟨by simp, 0, by simp⟩⟩
  | localGate _ A hu ih =>
    obtain ⟨κ,F,G,hfg⟩ := ih
    obtain ⟨t,ht⟩ := unit_phase hu
    refine ⟨t+κ, F, G, ?_⟩
    intro i j
    refine ⟨?_, (hfg i j).2⟩
    rw [Matrix.det_mul, ht, (hfg i j).1, add_assoc, phase_add t]
  | product _ f g hg ih =>
    obtain ⟨κ,F,G,hfg⟩ := ih
    refine ⟨κ, Fin.cons (fun i => f 0 i + f 1 i) F, Fin.cons (g 0) G, ?_⟩
    intro i j
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rw [Matrix.det_mul, diag_det, (hfg i j).1, ← phase_add]
      congr 1
      ring
    · obtain ⟨u,hu⟩ := hg 0 i 0 j
      obtain ⟨v,hv⟩ := hg 1 i 0 j
      obtain ⟨w,hw⟩ := (hfg i j).2
      refine ⟨u+v+w, ?_⟩
      rw [Int.cast_add, Int.cast_add, hu, hv, hw]
      ring

/-- Equality phase including one common comparison phase θ, measured in π units. -/
def target (θ : ℝ) (z : Label D) : Block :=
  diag fun a => θ + if a = z.2.1 ∧ z.1 = z.2.2 then 1 else 0

lemma target_det (θ : ℝ) (i j : Fin D) :
    (target θ (i,0,j)).det = phase (2*θ + if i = j then 1 else 0) := by
  unfold target
  rw [diag_det]
  congr 1
  simp only [one_ne_zero, true_and, false_and, ↓reduceIte]
  ring

end EqualityPhase
