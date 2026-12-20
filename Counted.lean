import Hadamard
noncomputable section
namespace EqualityPhase.Two
open Matrix
variable {m r a c : ℕ} {U : Gate m}

def liftBlock (A : Op (2^m)) : Gate m := fun ψ z => A (label z) *ᵥ ψ z
def interaction (f g : Factor (2^m)) : Gate m :=
  liftBlock (fun z => diag (fun d => f d z.1 * g z.2.1 z.2.2))

/-- Three exact counters in order: grid products, Hadamards on a, Hadamards on c.
The grid is fixed at b = 2. Factors are arbitrary real functions. -/
inductive Runs (m : ℕ) : ℕ → ℕ → ℕ → Gate m → Prop
| skip : Runs m 0 0 0 id
| ha : Runs m 0 1 0 HA
| hc : Runs m 0 0 1 HC
| gate (f g : Factor (2^m)) (hg : Grid 2 f g) : Runs m 1 0 0 (interaction f g)
| seq {r a c s d e} {U V : Gate m} (u : Runs m r a c U) (v : Runs m s d e V) :
    Runs m (r+s) (a+d) (c+e) (U ∘ V)

lemma Builds.counted (h : Builds m r U) :
    ∃ x y z, x + y + z = r ∧ Runs m x y z U := by
  induction h with
  | ha => exact ⟨0,1,0,rfl,Runs.ha⟩
  | hc => exact ⟨0,0,1,rfl,Runs.hc⟩
  | prod f g =>
    refine ⟨1,0,0,rfl,?_⟩
    convert Runs.gate (asFactor f 4) (asFactor g 1) (product_grid f g) using 1
    funext ψ z
    exact product_action f g ψ z
  | seq _ _ ih ik =>
    obtain ⟨x,y,z,h1,hx⟩ := ih
    obtain ⟨u,v,w,h2,hu⟩ := ik
    exact ⟨x+u,y+v,z+w,by omega,hx.seq hu⟩

lemma lift_mul (A B : Op (2^m)) :
    liftBlock (fun z => A z * B z) = liftBlock A ∘ liftBlock B := by
  funext ψ z
  simp [liftBlock, Matrix.mulVec_mulVec]

lemma lift_id : liftBlock (m := m) (fun _ => 1) = id := by
  funext ψ z
  simp [liftBlock]

lemma lift_H : liftBlock (m := m) (fun _ => had) = HA := by
  funext ψ z
  exact had_apply _

lemma Runs.noHC (h : Runs m r a c U) (hz : c = 0) :
    ∃ A : Op (2^m), HadOnly (2^m) 2 r A ∧ U = liftBlock A := by
  induction h with
  | skip => exact ⟨_,HadOnly.empty,lift_id.symm⟩
  | ha =>
    have h1 := HadOnly.empty.mix (D := 2^m) (b := 2)
    simp only [mul_one] at h1
    exact ⟨_,h1,lift_H.symm⟩
  | hc => contradiction
  | gate f g hg =>
    have h1 := HadOnly.empty.product f g hg
    simp only [mul_one] at h1
    exact ⟨_,h1,rfl⟩
  | seq _ _ ih ik =>
    obtain ⟨A,hA,rfl⟩ := ih (by omega)
    obtain ⟨B,hB,rfl⟩ := ik (by omega)
    exact ⟨_,hA.seq hB,(lift_mul A B).symm⟩

lemma compile {A : Op (2^m)} (h : HadOnly (2^m) 2 r A) :
    ∃ a, Runs m r a 0 (liftBlock A) := by
  induction h with
  | empty => rw [lift_id]; exact ⟨0,Runs.skip⟩
  | mix _ ih =>
    obtain ⟨a,hprev⟩ := ih
    refine ⟨1+a,?_⟩
    rw [lift_mul (fun _ => had),lift_H]
    simpa using Runs.ha.seq hprev
  | product _ f g hg ih =>
    obtain ⟨a,hprev⟩ := ih
    refine ⟨a,?_⟩
    rw [lift_mul (fun z => diag (fun d => f d z.1 * g z.2.1 z.2.2))]
    simpa [interaction,Nat.add_comm] using (Runs.gate f g hg).seq hprev
end EqualityPhase.Two
