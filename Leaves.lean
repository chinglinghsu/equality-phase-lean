import Combine
noncomputable section
namespace EqualityPhase.Two
open Complex Classical
variable {m : ℕ}
def sign (k : ℤ) (a : Bit) := if a = 0 then k else -k
def left (k : ℤ) (d : Bit) (f : Word m → Bit) : Side m :=
  fun a i => if f i = d then sign k a else 0
def right (d : Bit) (g : Word m → Bit) : Side m :=
  fun _ j => if g j = d then 1 else 0

lemma split_bit (x y : Bit) (u : ℤ) :
    (if x = 0 then u else 0) * (if y = 0 then (1:ℤ) else 0) +
    (if x = 1 then u else 0) * (if y = 1 then (1:ℤ) else 0) =
    if x = y then u else 0 := by
  fin_cases x <;> fin_cases y <;> simp

lemma asZ (k : ℤ) (hk : k = 2 ∨ k = -2) (a : Bit) (v : Pair) :
    step (sign k a) * v a = Z (step k) v a := by
  rcases hk with rfl|rfl <;> fin_cases a <;> norm_num [sign,Z]

lemma leaf (f g : Word m → Bit) (k : ℤ) (hk : k = 2 ∨ k = -2) :
    Builds m 2 (ctrl (fun z => f z.1 = g z.2.2) (Z (step k))) := by
  have h := (Builds.prod (left k 0 f) (right 0 g)).seq
    (Builds.prod (left k 1 f) (right 1 g))
  convert h using 1
  funext ψ z a
  simp only [Function.comp_apply, prod, left, right, ← mul_assoc, ← step_add, split_bit]
  by_cases he : f z.1 = g z.2.2 <;> simp [ctrl,he,asZ k hk]

lemma leaf_both (f g : Word m → Bit) :
    Both 2 (fun z => f z.1 = g z.2.2) := by
  constructor
  · simpa using leaf f g 2 (Or.inl rfl)
  · simpa using leaf f g (-2) (Or.inr rfl)

lemma zero_leaf (k : ℤ) (hk : k = 2 ∨ k = -2) :
    Builds m 1 (ctrl (fun z => z.2.1 = 0) (Z (step k))) := by
  convert Builds.prod (m := m) (fun a _ => sign k a)
    (fun c _ => if c = 0 then 1 else 0) using 1
  funext ψ z a
  by_cases he : z.2.1 = 0 <;> simp [prod,ctrl,he,asZ k hk]

lemma zero_both : Both (m := m) 1 (fun z => z.2.1 = 0) := by
  constructor
  · simpa using zero_leaf (m := m) 2 (Or.inl rfl)
  · simpa using zero_leaf (m := m) (-2) (Or.inr rfl)
end EqualityPhase.Two
