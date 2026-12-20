import HalfCircuit
noncomputable section
namespace EqualityPhase.Two.Half
open Complex Classical
variable {m r t : ℕ}
abbrev Pred (m : ℕ) := Word m → Word m → Prop
def condOp (P : Pred m) (T : Mat) : Family m := fun i l => if P i l then T else id

lemma runCond (f g : Word m → Bit) (k : Bit → ℤ) (T : Mat)
    (e : ∀ (x : Vec) a c, step (2*k a) * x a c = T x a c) :
    Run m 2 (condOp (fun i l => f i = g l) T) := by
  let w (b : Bit) : Side m := fun a i => if f i = b then k a else 0
  convert (Run.term (w 0) (right 0 g)).seq (Run.term (w 1) (right 1 g)) using 1
  funext i l x a c
  simp only [Function.comp_apply,pulse,w,right]
  rw [← mul_assoc,← step_add,← mul_add,split_bit]
  by_cases h : f i = g l <;> simp [condOp,h,e]

lemma runLeaf (f g : Word m → Bit) :
    Run m 8 (condOp (fun i l => f i = g l) A) := by
  have hs := runCond f g (fun a => if a = 0 then 0 else 1) (s I)
    (by intro x a c; fin_cases a <;> simp [s])
  have ht := runCond f g (fun _ => -1) (scale (-I))
    (by intro x a c; norm_num [scale])
  convert ht.seq (hs.seq (Run.left.seq (hs.seq Run.left))) using 1
  funext i l
  by_cases h : f i = g l <;> simp [condOp,h,leaf,hh]

lemma runU : Run m 4 (fun _ _ => u) :=
  runD.seq (Run.left.seq (Run.right.seq runD))
lemma runV : Run m 2 (fun _ _ => v) := runD.seq runS
lemma runVi : Run m 2 (fun _ _ => vi) := runSi.seq runD
lemma runSwap : Run m 9 (fun _ _ => sw) := by
  rw [← swap]
  have hc' := Run.right.seq ((runD (m := m)).seq Run.right)
  exact hc'.seq ((Run.left.seq (runD.seq Run.left)).seq hc')

lemma runRev {P : Pred m} (p : Run m r (condOp P A)) :
    Run m r (condOp P revA) := by
  apply p.reverse
  intro i l
  by_cases h : P i l <;> simp [condOp,h,invA]

lemma join {P Q : Pred m} (p : Run m r (condOp P A)) (q : Run m t (condOp Q A)) :
    Run m (2*r+2*t+20) (condOp (fun i l => P i l ∧ Q i l) A) := by
  have b := runU.seq (q.seq runU)
  have bi := runU.seq ((runRev q).seq runU)
  have h := runVi.seq (p.seq (b.seq ((runRev p).seq (bi.seq runV))))
  rw [show 2*r+2*t+20 = 2+(r+((4+(t+4))+(r+((4+(t+4))+2)))) by omega]
  convert h using 1
  funext i l
  by_cases e : P i l <;> by_cases f : Q i l
  · simp only [condOp,e,f,and_self,if_true,Function.comp_assoc,merge_ok]
  all_goals funext x; simp [condOp,e,f,uc,ac,vc]

lemma finish {P : Pred m} (p : Run m r (condOp P A)) :
    Run m (4*r+30) (fun i l => condOp P B i l ∘ sw ∘ condOp P B i l ∘ sw) := by
  have h : Run m (2*r+6) (condOp P B) := by
    rw [show 2*r+6 = 2+(r+(1+(r+(1+2)))) by omega]
    convert (Run.left.seq runSi).seq (p.seq (runZ.seq ((runRev p).seq
      (runZ.seq (runS.seq Run.left))))) using 1
    funext i l
    by_cases e : P i l
    · simp only [condOp,e,if_true]
      exact readout.symm
    · simp only [condOp,e,if_false,Function.id_comp]
      change id = j ∘ z ∘ z ∘ ji
      rw [← Function.comp_assoc z z,zz,Function.id_comp,jj]
  rw [show 4*r+30 = (2*r+6)+(9+((2*r+6)+9)) by omega]
  exact h.seq (runSwap.seq (h.seq runSwap))
end EqualityPhase.Two.Half
