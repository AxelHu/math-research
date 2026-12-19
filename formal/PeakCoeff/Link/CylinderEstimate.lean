import PeakCoeff.Link.PeriodicGauge

/-! Telescoping with a geometric error indexed by remaining time.
The constant is independent of word length, even for arbitrarily
many letters of different durations. -/
noncomputable section
namespace PeakLink
open PeakFlat.RenewalWordSummability

variable {I J : Type*} {d : I → ℕ} {R : I → Equiv.Perm J}
  {z : ℤ → J → ℂ} {A : ℤ → J → I → ℂ} {θ : ℝ} {i₀ : I}

def cylinder (d : I → ℕ) (R : I → Equiv.Perm J)
    (z : ℤ → J → ℂ) (A : ℤ → J → I → ℂ) (w : List I) (n : ℤ) (k : J) :=
  wordPhase d R A w n k * z (n-wordDuration d w) (wordState R w k)

theorem cylinder_cons (i : I) (w : List I) (n : ℤ) (k : J) :
    cylinder d R z A (i::w) n k = A n k i*cylinder d R z A w (n-d i) (R i k) := by
  simp only [cylinder,wordPhase,wordState,wordDuration,Nat.cast_add,← sub_sub,mul_assoc]

variable [Fintype J] (H : Gauge d R z A θ i₀)

def Gauge.B : ℝ := H.C/(1-H.q)

theorem Gauge.B_nonneg : 0 ≤ H.B := div_nonneg H.C_nonneg (sub_nonneg.mpr H.q_lt.le)

theorem Gauge.step_budget {u t : ℕ} (ht : 0<t) :
    H.C*H.q^(u+t-1) ≤ H.B*(H.q^u-H.q^(u+t)) := by
  have he : H.B*(1-H.q)=H.C := div_mul_cancel₀ _ (sub_pos.mpr H.q_lt).ne'
  have hm : H.q^(u+t-1) ≤ H.q^u :=
    pow_le_pow_of_le_one H.q_pos.le H.q_lt.le (by omega)
  have hr : H.q^(u+t-1)*H.q=H.q^(u+t) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  calc
    H.C*H.q^(u+t-1) = H.B*(H.q^(u+t-1)-H.q^(u+t)) := by
      rw [← he,← hr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub hm le_rfl) H.B_nonneg

theorem Gauge.next {u : ℕ} (i : I) (k : J) (hd : 0<d i) :
    ‖A ((u:ℤ)+d i) k i*H.u u (R i k)-H.u ((u:ℤ)+d i) k‖ ≤ H.B*(H.q^u-H.q^(u+d i)) := by
  have h := H.edge (u+d i-1) k i
  rw [show ((u+d i-1:ℕ):ℤ)+1=(u:ℤ)+d i by omega,add_sub_cancel_right] at h
  exact h.trans (H.step_budget hd)

theorem Gauge.telescope (hd : ∀ i, 0<d i) (ha : ∀ n k i, ‖A n k i‖=1)
    (hθ : 0≤θ) (w : List I) (m : ℕ) (k : J) :
    let n := m+wordDuration d w
    ‖cylinder d R z A w n k-(θ:ℂ)*H.u n k‖ ≤
      H.M*H.σ^(m/H.D) + θ*H.B*(H.q^m-H.q^n) := by
  induction w generalizing k with
  | nil =>
    simp only [cylinder,wordDuration,wordState,wordPhase,Nat.cast_zero,add_zero,sub_zero,
      one_mul,sub_self,mul_zero]
    exact H.value m k
  | cons i w ih =>
    let u := m+wordDuration d w
    have he : m+wordDuration d (i::w)=u+d i := by rw [wordDuration]; unfold u; omega
    dsimp only
    rw [he,Nat.cast_add,cylinder_cons,add_sub_cancel_right]
    let r := A ((u:ℤ)+d i) k i
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (r*cylinder d R z A w u (R i k))
      (r*((θ:ℂ)*H.u u (R i k))) ((θ:ℂ)*H.u ((u:ℤ)+d i) k)
    rw [← mul_sub,norm_mul,show ‖r‖=1 from ha _ _ _,one_mul,
      mul_left_comm r,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hθ] at h₁
    refine h₁.trans ((add_le_add (ih (R i k))
      (mul_le_mul_of_nonneg_left (H.next (u:=u) i k (hd i)) hθ)).trans_eq ?_)
    change H.M*H.σ^(m/H.D)+θ*H.B*(H.q^m-H.q^u)+θ*(H.B*(H.q^u-H.q^(u+d i)))=_
    ring

theorem Gauge.cylinder_bound (hd : ∀ i,0<d i) (ha : ∀ n k i, ‖A n k i‖=1)
    (hθ : 0≤θ) (w : List I) (n : ℕ) (k : J) (hn : wordDuration d w ≤ n) :
    let m := n-wordDuration d w
    ‖cylinder d R z A w n k-(θ:ℂ)*H.u n k‖ ≤ H.M*H.σ^(m/H.D)+θ*H.B*H.q^m := by
  have h := H.telescope hd ha hθ w (n-wordDuration d w) k
  dsimp only at h ⊢
  rw [Nat.sub_add_cancel hn] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_self _ (pow_nonneg H.q_pos.le _)) (mul_nonneg hθ H.B_nonneg)))

end PeakLink
