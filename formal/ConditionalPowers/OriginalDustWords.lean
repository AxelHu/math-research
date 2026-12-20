import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalDustWords
abbrev Bit:=Fin 2
abbrev Pair:=Bit×Bit
abbrev Word (n:ℕ):=Fin n→Pair
def data (n:ℕ) (w:Fin n→Bit):ℤ:=match n with
  | 0=>0
  | n+1=>(w 0).val+4*data n (fun i=>w i.succ)
def X {n:ℕ} (w:Word n):ℤ:=data n (fun i=>(w i).1)
def Y {n:ℕ} (w:Word n):ℤ:=data n (fun i=>(w i).2)
def column (q p:ℤ) {n:ℕ} (w:Word n):ℤ:=q*X w+p*Y w
theorem step (q p:ℤ) {n:ℕ} (w:Word (n+1)):
    column q p w=q*((w 0).1.val:ℤ)+p*((w 0).2.val:ℤ)+4*column q p (fun i:Fin n=>w i.succ):=by
  dsimp only [column,X,Y,data];ring
theorem good (m l:ℤ) (n:ℕ):Injective (column (4*m+2) (4*l+1) (n:=n)):=by
  induction n with
  | zero=>intro x y _;exact Subsingleton.elim _ _
  | succ n ih=>
    intro x y eq
    rw [step,step] at eq
    let dig:=fun (z:Pair)=>(2:ℤ)*z.1.val+z.2.val
    have expand (z:Pair):(4*m+2)*(z.1.val:ℤ)+(4*l+1)*(z.2.val:ℤ)=4*(m*z.1.val+l*z.2.val)+dig z:=by dsimp [dig];ring
    rw [expand,expand] at eq
    have b (z:Pair):0≤dig z ∧ dig z<4:=by
      dsimp [dig];have l1:=z.1.isLt;have l2:=z.2.isLt;omega
    have ex:dig (x 0)=dig (y 0):=by have a:=b (x 0);have a':=b (y 0);omega
    have z:x 0=y 0:=by
      apply Prod.ext <;>apply Fin.ext <;>dsimp [dig] at ex <;>have a:=(x 0).2.isLt <;>have b':=(y 0).2.isLt <;>omega
    have e:column (4*m+2) (4*l+1) (fun i:Fin n=>x i.succ)=column (4*m+2) (4*l+1) (fun i:Fin n=>y i.succ):=by rw [z] at eq;omega
    have tail:=ih e
    funext i;refine Fin.cases z (fun j=>congrFun tail j) i
/-- The complementary-residue directions are dense. Each gives an integer-spaced, hence uniformly bounded multiplicity, finite word projection at every length. -/
theorem dense (t:ℝ) {ε:ℝ} (pos:0<ε):∃ m:ℕ,∃ l:ℤ,
    |(((4*l+1:ℤ):ℝ)/(4*m+2)-t)|<ε:=by
  obtain ⟨m,hm⟩:=exists_nat_gt (4/ε)
  let q:ℝ:=4*m+2
  let l:ℤ:=⌊t*q/4⌋
  have flo:(l:ℝ)≤t*q/4:=Int.floor_le _
  have fhi:t*q/4<(l:ℝ)+1:=Int.lt_floor_add_one _
  have pq:0<q:=by dsimp [q];positivity
  have b:4<ε*(m:ℝ):=by have h:=(div_lt_iff₀ pos).mp hm;linarith
  refine ⟨m,l,?_⟩
  change |(((4*l+1:ℤ):ℝ)/q)-t|<ε
  rw [div_sub' pq.ne',abs_div,abs_of_pos pq,div_lt_iff₀ pq]
  push_cast
  have big:4<ε*q:=by dsimp [q];nlinarith [mul_nonneg pos.le (Nat.cast_nonneg m)]
  apply abs_lt.mpr;constructor <;> nlinarith
#print axioms good
#print axioms dense
end ConditionalPowers.OriginalDustWords
