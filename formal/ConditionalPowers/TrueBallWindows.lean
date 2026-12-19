import ConditionalPowers.TrueBlockGeometry
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
namespace ConditionalPowers.TrueBallWindows
open OrdinaryStop TransferStops StoppedAffineProduct RealStopGeometry BlockGridGeometry EntropyLower
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A geometric ball at any later scale forces a bounded window of
one-block labels, with the *true test map* used on the past. The net
map is used only on the difference of translations. -/
theorem step (P Q : F→L[ℝ]V) (x past child : F) (y : V) {S m R D : ℝ}
    (hS : 0<S) (hm : 1≤m) (hd : ‖Q-P‖≤m⁻¹)
    (ha : S*‖x-past‖≤R) (hb : (S*m)*‖x-child‖≤R) (hit : (S*m)*‖P x-y‖≤D) :
    ‖(S*m) • Q (child-past)-(S*m) • (y-P past)‖≤2*R+‖P‖*R+D := by
  have hm0 : 0<m := zero_lt_one.trans_le hm
  have hSm : 0<S*m := mul_pos hS hm0
  have hSle : S≤S*m := by simpa using mul_le_mul_of_nonneg_left hm hS.le
  have hD' : S*‖child-past‖≤2*R := by
    have h := norm_sub_le_norm_sub_add_norm_sub child x past
    rw [norm_sub_rev child x] at h
    calc
      _ ≤ S*(‖x-child‖+‖x-past‖) := mul_le_mul_of_nonneg_left h hS.le
      _ ≤ _ := by rw [mul_add];linarith only [ha,hb,mul_le_mul_of_nonneg_right hSle (norm_nonneg (x-child))]
  have a : (S*m)*‖(Q-P) (child-past)‖≤2*R := by
    calc
      _ ≤ (S*m)*(m⁻¹*‖child-past‖) := mul_le_mul_of_nonneg_left
        (((Q-P).le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hSm.le
      _ = S*‖child-past‖ := by field_simp
      _ ≤ _ := hD'
  have b : (S*m)*‖P (child-x)‖≤‖P‖*R := by
    refine (mul_le_mul_of_nonneg_left (P.le_opNorm _) hSm.le).trans ?_
    rw [norm_sub_rev child x,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb P.opNorm_nonneg
  have e : Q (child-past)-(y-P past)=(Q-P) (child-past)+P (child-x)+(P x-y) := by
    simp only [map_sub,ContinuousLinearMap.sub_apply]
    abel
  have hn := norm_add_le ((Q-P) (child-past)+P (child-x)) (P x-y)
  have hh := norm_add_le ((Q-P) (child-past)) (P (child-x))
  rw [←smul_sub,norm_smul_of_nonneg hSm.le,e]
  calc
    _ ≤ (S*m)*(‖(Q-P) (child-past)‖+‖P (child-x)‖+‖P x-y‖) :=
      mul_le_mul_of_nonneg_left (hn.trans (add_le_add hh le_rfl)) hSm.le
    _ ≤ _ := by rw [mul_add,mul_add];linarith only [a,b,hit]

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {A T : I→Type*}
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
theorem actual (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i)
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=Real.exp (-d i a)*‖x‖)
    (m : ℝ) (hm : 1≤m) (N : ℕ→I→ℕ) (hN : ∀ n i x,Real.log (m^n)≤elapsed (d i) x (N n i))
    (pad : ∀ i,A i) (R : ℝ) (hr : ∀ z,‖eval code z‖≤R)
    (P Q : (∀ i,T i)→L[ℝ](J→ℝ)) (hd : ‖Q-P‖≤m⁻¹) (D : ℝ) (C E Nlast : ℕ)
    (hC : 2*R+‖P‖*R+D≤(C:ℝ)) (y:J→ℝ) (x:Addr A) (hit : (m^Nlast)*‖P (eval code x)-y‖≤D)
    (n : ℕ) (hn:n<Nlast) :
    let W := fun n=>read d (fun _=>Real.log (m^n)) (N n) (hN n) pad
    let loc := fun n=>shift L b (N n) pad (W n x)
    observe E ((m^(n+1)) • Q (loc (n+1)-loc n))∈window E ((m^(n+1)) • (y-P (loc n))) C := by
  intro W loc
  have hm0 := zero_lt_one.trans_le hm
  have hdist (k:ℕ) : (m^k)*‖eval code x-loc k‖≤R := by
    have h := distance L b code rec d hL (m^k) (pow_pos hm0 _) (N k) (hN k) pad R hr x
    exact (mul_le_mul_of_nonneg_left h (pow_pos hm0 _).le).trans_eq (by rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hm0.ne'),one_mul])
  have H := step (D:=D) P Q (eval code x) (loc n) (loc (n+1)) y (pow_pos hm0 _) hm hd (hdist n)
    (by simpa only [←pow_succ] using hdist (n+1))
    (by rw [←pow_succ];exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by omega : n+1≤Nlast)) (norm_nonneg _)).trans hit)
  apply observe_mem_window
  exact (by simpa only [←pow_succ] using H : ‖m^(n+1) • Q (loc (n+1)-loc n)-m^(n+1) • (y-P (loc n))‖≤_).trans hC
#print axioms actual
end ConditionalPowers.TrueBallWindows
