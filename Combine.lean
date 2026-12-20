import TwoBit
noncomputable section
namespace EqualityPhase.Two
open Complex Classical
variable {m r s : ℕ}
abbrev Test (m : ℕ) := Key m → Prop
def ctrl (P : Test m) (A : Pair → Pair) : Gate m :=
  fun ψ z => if P z then A (ψ z) else ψ z
def Both (r : ℕ) (P : Test m) : Prop :=
  Builds m r (ctrl P (Z I)) ∧ Builds m r (ctrl P (Z (-I)))

lemma xGate {P : Test m} {u : ℂ} (a : Builds m r (ctrl P (Z u))) :
    Builds m (1+(r+1)) (ctrl P (X u)) := by
  have h := Builds.ha.seq (a.seq Builds.ha)
  convert h using 1
  funext ψ z
  by_cases hz : P z <;> simp [ctrl,HA,hz,HZH,HH]

def tGate (k : ℤ) : Gate m := fun ψ z => T k (ψ z)
lemma tBuild (k : ℤ) : Builds m 1 (tGate k) := by
  convert Builds.prod (m := m) (fun a _ => if a = 0 then 0 else k) (fun _ _ => 1) using 1
  funext ψ z a
  fin_cases a <;> simp [prod,tGate,T]

lemma yGate {P : Test m} {u : ℂ} (a : Builds m r (ctrl P (Z u))) :
    Builds m (1+((1+(r+1))+1)) (ctrl P (Y u)) := by
  have h := (tBuild 1).seq ((xGate a).seq (tBuild (-1)))
  convert h using 1
  funext ψ z
  by_cases hz : P z <;> simp [ctrl,tGate,hz,TXT,TT]

lemma combine {P Q : Test m} (p : Both r P) (q : Both s Q) :
    Both (2*r+2*s+12) (fun z => P z ∧ Q z) := by
  constructor
  · have h := (xGate p.1).seq ((yGate q.1).seq ((xGate p.2).seq (yGate q.2)))
    convert h using 1
    · omega
    · funext ψ z
      by_cases hp : P z <;> by_cases hq : Q z <;> simp [ctrl,hp,hq,XX,YY,xy]
  · have h := (yGate q.1).seq ((xGate p.1).seq ((yGate q.2).seq (xGate p.2)))
    convert h using 1
    · omega
    · funext ψ z
      by_cases hp : P z <;> by_cases hq : Q z <;> simp [ctrl,hp,hq,XX,YY,yx]

lemma root {P Q : Test m} (p : Both r P) (q : Both s Q) :
    Builds m (2*r+2*s+4) (ctrl (fun z => P z ∧ Q z) Neg.neg) := by
  have h := p.1.seq ((xGate q.1).seq (p.2.seq (xGate q.2)))
  convert h using 1
  · omega
  · funext ψ z
    by_cases hp : P z <;> by_cases hq : Q z <;> simp [ctrl,hp,hq,ZZ,XX,zx]

end EqualityPhase.Two
