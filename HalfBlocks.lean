import Sharp
noncomputable section
namespace EqualityPhase.Two.Half
open Complex
abbrev Vec := Bit → Bit → ℂ
abbrev Mat := Vec → Vec
def ha : Mat := fun x a c => H (fun d => x d c) a
def hc : Mat := fun x a c => H (x a) c
def d : Mat := fun x a c => if a = 0 ∨ c = 0 then x a c else -x a c
def s (t : ℂ) : Mat := fun x a c => if a = 0 then x a c else t*x a c
def scale (t : ℂ) : Mat := fun x a c => t*x a c
def u : Mat := d ∘ ha ∘ hc ∘ d
def v : Mat := d ∘ s I
def vi : Mat := s (-I) ∘ d
def j : Mat := ha ∘ s (-I)
def ji : Mat := s I ∘ ha
def sw : Mat := fun x a c => x c a
def z := s (-1)
def A : Mat := fun x a c =>
  if a = 0 then ((1-I)*x 0 c - (1+I)*x 1 c)/2
  else ((1-I)*x 0 c + (1+I)*x 1 c)/2
def revA : Mat := fun x a c =>
  if a = 0 then (1+I)*(x 0 c+x 1 c)/2 else (1-I)*(x 1 c-x 0 c)/2
def B : Mat := fun x a c =>
  if a = 0 then (-I)*x a c else I*x a c
set_option maxHeartbeats 4000000
lemma hp : h^2 = 1/2 := by rw [sq,hsq]
lemma h4 : h^4 = 1/4 := by rw [show 4=2*2 by rfl,pow_mul,hp]; norm_num
lemma h6 : h^6 = 1/8 := by rw [pow_mul h 2 3,hp]; norm_num
local macro "calc4" : tactic => `(tactic|
  (funext x a c
   fin_cases a <;> fin_cases c <;>
    simp [Function.comp,ha,hc,H,d,s,scale,u,v,vi,j,ji,sw,z,A,revA,B] <;>
    ring_nf <;> simp [h4,h6,hp,I_sq,I_pow_three,I_pow_four] <;> ring))
lemma leaf : scale (-I) ∘ s I ∘ ha ∘ s I ∘ ha = A := by calc4
lemma invA : revA ∘ A = id := by calc4
lemma readout : j ∘ A ∘ z ∘ revA ∘ z ∘ ji = B := by calc4
lemma swap : (hc ∘ d ∘ hc) ∘ (ha ∘ d ∘ ha) ∘ (hc ∘ d ∘ hc) = sw := by calc4
lemma uu : u ∘ u = id := by calc4
lemma av : A ∘ revA = id := by calc4
lemma vv : vi ∘ v = id := by calc4
lemma jj : j ∘ ji = id := by calc4
lemma zz : z ∘ z = id := by calc4
lemma hh : ha ∘ ha = id := by calc4
lemma ss : sw ∘ sw = id := by rfl
def mid : Mat := fun x a c =>
  if a = 0 then
    if c = 0 then (x 0 0-I*x 0 1-I*x 1 0-x 1 1)/2
    else (-I*x 0 0+x 0 1+x 1 0+I*x 1 1)/2
  else if c = 0 then (-I*x 0 0-x 0 1+x 1 0-I*x 1 1)/2
    else (x 0 0+I*x 0 1-I*x 1 0+x 1 1)/2
lemma mid_eq : u ∘ A ∘ u = mid := by unfold mid; calc4
lemma exchange : vi ∘ A ∘ mid = A ∘ vi ∘ mid ∘ A := by unfold mid; calc4
lemma hc2 : hc ∘ hc = id := by calc4
lemma uc (x : Vec) : u (u x) = x := congrFun uu x
lemma ac (x : Vec) : A (revA x) = x := congrFun av x
lemma vc (x : Vec) : vi (v x) = x := congrFun vv x
lemma merge_ok :
    vi ∘ A ∘ u ∘ A ∘ u ∘ revA ∘ u ∘ revA ∘ u ∘ v = A := by
  have he := exchange
  rw [← mid_eq] at he
  funext x
  have h1 := congrFun he (revA (u (revA (u (v x)))))
  simp only [Function.comp_apply,ac,uc,vc] at h1 ⊢
  exact h1
end EqualityPhase.Two.Half
