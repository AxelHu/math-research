import ConditionalPowers.OriginalCantorCoding
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology Metric
namespace ConditionalPowers.OriginalCantorPrefixes
open OriginalCantorCoding
def Same (n:ℕ) (x y:Addr):Prop:=∀ j<n,x j=y j
theorem tail {n:ℕ} {x y:Addr}:Same (n+1) x y ↔ x 0=y 0 ∧ Same n (shift x) (shift y):=by
  constructor
  · intro h;exact ⟨h 0 (by omega),fun j hj=>h (j+1) (by omega)⟩
  · rintro ⟨h,k⟩ (_|j) hj
    · exact h
    · exact k j (by omega)
theorem distance {r:ℝ} (hr:0<r) (hcut:r<1/2) {x y:Addr} (head:x 0=y 0):
    dist (code r x) (code r y)=r*dist (code r (shift x)) (code r (shift y)):=by
  have h:r<1:=by linarith
  rw [recur hr.le h x,recur hr.le h y,head,dist_add_left,dist_eq_norm,dist_eq_norm,←mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos hr]
theorem diameter {r:ℝ} (hr:0<r) (hcut:r<1/2) (n:ℕ) (x y:Addr) (h:Same n x y):dist (code r x) (code r y)≤r^n:=by
  induction n generalizing x y with
  | zero=>
    have one:r<1:=by linarith
    obtain ⟨xl,xu⟩:=bounds hr.le one x;obtain ⟨yl,yu⟩:=bounds hr.le one y
    rw [Real.dist_eq,pow_zero,abs_le];constructor <;>linarith
  | succ n ih=>
    obtain ⟨hd,h'⟩:=tail.mp h
    rw [distance hr hcut hd,pow_succ',mul_le_mul_iff_right₀ hr]
    exact ih _ _ h'
theorem gap {r:ℝ} (hr:0<r) (hcut:r<1/2) (x y:Addr) (h:x 0≠y 0):
    1-2*r ≤ dist (code r x) (code r y):=by
  have one:r<1:=by linarith
  obtain ⟨xl,xu⟩:=bounds hr.le one (shift x);obtain ⟨yl,yu⟩:=bounds hr.le one (shift y)
  rw [recur hr.le one x,recur hr.le one y,Real.dist_eq]
  have dis: (x 0=0 ∧ y 0=1) ∨ (x 0=1 ∧ y 0=0):=by omega
  rcases dis with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b];simp only [digit,Fin.val_zero,CharP.cast_eq_zero,Fin.val_one, Nat.cast_one,mul_zero,zero_add,mul_one]
    exact (by nlinarith [mul_le_mul_of_nonneg_left xu hr.le,mul_nonneg hr.le yl] : 1-2*r ≤ -(r*code r (shift x)-(1-r+r*code r (shift y)))).trans (neg_le_abs _)
  · rw [a,b];simp only [digit,Fin.val_zero,CharP.cast_eq_zero,Fin.val_one, Nat.cast_one,mul_zero,zero_add,mul_one]
    exact (by nlinarith [mul_le_mul_of_nonneg_left yu hr.le,mul_nonneg hr.le xl] : 1-2*r ≤ (1-r+r*code r (shift x))-r*code r (shift y)).trans (le_abs_self _)
theorem separated {r:ℝ} (hr:0<r) (hcut:r<1/2) (n:ℕ) (x y:Addr) (h:¬Same n x y):
    (1-2*r)*r^n≤dist (code r x) (code r y):=by
  induction n generalizing x y with
  | zero=>exact (h (fun j hj=>by omega)).elim
  | succ n ih=>
    by_cases eq:x 0=y 0
    · have nt:¬Same n (shift x) (shift y):=fun t=>h (tail.mpr ⟨eq,t⟩)
      have bound:=mul_le_mul_of_nonneg_left (ih _ _ nt) hr.le
      rw [distance hr hcut eq,pow_succ];linarith
    · apply le_trans _ (gap hr hcut x y eq)
      simpa using mul_le_mul_of_nonneg_left (show r^(n+1)≤1 from pow_le_one₀ hr.le (by linarith : r≤1)) (by linarith : 0≤1-2*r)
#print axioms diameter
#print axioms separated
end ConditionalPowers.OriginalCantorPrefixes
