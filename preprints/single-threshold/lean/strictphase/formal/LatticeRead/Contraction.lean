import LatticeRead.Recursion

/-! # Uniform convergence in bounded Lipschitz tests -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Iterate

variable {L Y : Type*} {m : L → ℤ}
    {a : ℤ → Y → ℝ} {P : Y → Prop} {A B ε : ℝ} {N J : ℤ}

def StepBound (m : L → ℤ) (P : Y → Prop) (a : ℤ → Y → ℝ) (ε : ℝ) (n : ℤ) :=
  ∀ c : ℝ, (∀ i y, P y → a (n+m i) y ≤ c) → ∀ y, P y → a n y ≤ c/2 + ε

def UniformZero (P : Y → Prop) (a : ℤ → Y → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y, P y → a n y ≤ ε

lemma iterate (hε : 0 ≤ ε) (hb : 0 ≤ B)
    (hj : ∀ i, |m i| ≤ J) (hJ : 0 < J)
    (hl : ∀ n ≥ N, ∀ y, P y → a n y ≤ A + B*n)
    (hd : ∀ n ≥ N, StepBound m P a ε n) (k : ℕ) :
    ∀ n : ℤ, N + k*J ≤ n → ∀ y, P y →
      a n y ≤ 2*ε + (A+B*(n+k*J)) * (1/2:ℝ)^k := by
  induction k with
  | zero =>
    intro n hn y hy
    simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one] at hn ⊢
    exact (hl n hn y hy).trans (le_add_of_nonneg_left (by positivity))
  | succ k ih =>
    intro n hn y hy
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have hnj : 0 ≤ (k:ℤ)*J := by positivity
    let U := A+B*((n:ℝ)+((k:ℝ)+1)*J)
    have hu (i : L) (z : Y) (hz : P z) : a (n+m i) z ≤ 2*ε + U*(1/2:ℝ)^k := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (hj i)
      refine (ih _ (by omega) z hz).trans ?_
      have hm : ((m i):ℝ) ≤ J := by exact_mod_cast h₂
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ hb
      rw [Int.cast_add]
      linarith only [hm]
    have hx := hd n (by omega) _ hu y hy
    rw [Nat.cast_succ,pow_succ]
    unfold U at hx
    linarith only [hx]

end Iterate

section Uniform

variable {L Y : Type*} [Fintype L] {m : L → ℤ}
    {a : ℤ → Y → ℝ} {P : Y → Prop} {A B ε : ℝ} {N J : ℤ}

lemma linear_geometric (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ (a+b*k)*(1/2:ℝ)^k) atTop (𝓝 0) := by
  have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul a
  have h₂ := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul b
  have hh := h₁.add h₂
  simpa only [pow_one,mul_zero,zero_add,add_mul,mul_assoc] using hh

theorem dwindles (hb : 0 ≤ B)
    (hl : ∀ᶠ n in atTop, ∀ y, P y → a n y ≤ A + B*n)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, StepBound m P a ε n) :
    UniformZero P a := by
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.and (hd δ hδ))
  let J : ℤ := (∑ i, |m i|) + 1
  have hj : ∀ i, |m i| ≤ J := fun i ↦ le_trans
    (Finset.single_le_sum (f := fun j ↦ |m j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
    (le_add_of_nonneg_right zero_le_one)
  have hJ : 0 < J := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  have ht := linear_geometric (A+B*((N:ℝ)+J)) (2*B*J)
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (ht.eventually_lt_const (half_pos hε))
  filter_upwards [eventually_ge_atTop (N+k₀*J)] with n hn
  let k := ((n-N)/J).toNat
  have hq : (k₀:ℤ) ≤ (n-N)/J := (Int.le_ediv_iff_mul_le hJ).mpr (by omega)
  have hk : (k:ℤ) = (n-N)/J := Int.toNat_of_nonneg (by omega)
  have h₀ : k₀ ≤ k := by omega
  have hn₁ : N+k*J ≤ n := by
    rw [hk]
    have hv := Int.ediv_mul_le (n-N) hJ.ne'
    omega
  have hn₂ : (n:ℝ) ≤ N+((k:ℝ)+1)*J := by
    have hs : n-N < ((k:ℤ)+1)*J := (Int.ediv_lt_iff_lt_mul hJ).mp (by omega)
    exact_mod_cast (show n ≤ N+((k:ℤ)+1)*J by omega)
  intro y hy
  have hr := iterate hδ.le hb hj hJ (fun n hn ↦ (hN n hn).1)
    (fun n hn ↦ (hN n hn).2) k n hn₁ y hy
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn₂ hb)
    (by positivity : 0 ≤ (1/2:ℝ)^k)
  unfold δ at hr
  linarith only [hr,hu,hk₀ k h₀]

end Uniform

section Fibre

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)
variable (D : Cascade ν G p m h e) (K : Supported L ν G F)

def errors (p : L → ℝ) (m : L → ℤ) (h : ℝ) (ν η : Measure X) (e : L → X ≃ᵐ X)
    (G : X → ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) (n : ℤ) (f : X → ℝ) :=
  |deviation p m h ν η e G F (x+n*h) f|

include D K g

lemma advance {ε x : ℝ} {n : ℤ}
    (hn : cost p m h (total ν G F) R (x+n*h) ≤ ε) :
    StepBound m Test (errors p m h ν η e G F x) ε n := by
  intro M ha f hf
  let t := x+n*h
  have he (i : L) :
      |deviation p m h ν η e G F (t+m i*h) (pull e i f)| ≤ M := by
    have hi := ha i _ (hf.next g i)
    simpa only [errors,Int.cast_add,add_mul,← add_assoc,t] using hi
  rw [errors,residual_formula g hf D K]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (combine D.walk he (g.impulse hf)) (residual_bound g hf D K t)).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl hn

theorem spatial (hc : Controlled p m h (total ν G F)) (x : ℝ) :
    UniformZero Test (errors p m h ν η e G F x) := by
  obtain ⟨M,hM⟩ := hc.bounded x
  refine dwindles (m := m) (A := 2*R*M + 4*R*reach m h) (B := 2*R*h)
    (mul_nonneg (mul_nonneg (by norm_num) g.positive) D.span.le) ?_ ?_
  · filter_upwards [hM] with n hn
    intro f hf
    rw [errors,deviation]
    refine (abs_sub _ _).trans ((add_le_add (initial_bound g hf D K _) (response_bound g hf D.walk _)).trans ?_)
    rw [sample] at hn
    have hx := mul_le_mul_of_nonneg_left (abs_le.mp hn).2
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) g.positive)
    linarith only [hx]
  intro ε hε
  filter_upwards [(hc.small_cost D.walk x R).eventually_lt_const hε] with n hn
  exact advance g D K hn.le

end Fibre

section UnitBall

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)
variable (D : Cascade ν G p m h e) (K : Supported L ν G F)

def UnitTest (f : X → ℝ) := Test f ∧ ∀ x, |f x| ≤ 1

def reading (ν : Measure X) (G : X → ℝ) (F : ℝ → ℝ → ℝ) (t : ℝ) (f : X → ℝ) :=
  ∫ y, f y * F t (G y) ∂ν

lemma unit_base (η : Measure X) [IsProbabilityMeasure η] (hf : UnitTest f) :
    |base η f| ≤ 1 := by
  have hv := norm_integral_le_of_norm_le_const (μ := η) (f := f)
    (C := 1) (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hf.2 y))
  simpa [base] using hv

include D K g in
theorem expansion (hc : Controlled p m h (total ν G F)) (x : ℝ) :
    UniformZero UnitTest (fun n f ↦
      |reading ν G F (x+n*h) f - (n*h + limitAt h (total ν G F) x) * base η f -
        response p m h η e f|) := by
  intro ε hε
  have he := (hc.limit D.walk x).eventually
    (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [spatial g D K hc x (ε/2) (half_pos hε),he] with n hn hm
  intro f hf
  have hv := hn f hf.1
  rw [errors,deviation,effect,raw hf.1 (K.finite _)] at hv
  rw [Real.dist_eq,sample] at hm
  let U := reading ν G F (x+n*h) f
  let M := total ν G F
  let V := response p m h η e f
  change |U - base η f * M (x+n*h) - V| ≤ ε/2 at hv
  have hz := mul_le_mul hm.le (unit_base η hf) (abs_nonneg _) (half_pos hε).le
  rw [← abs_mul,mul_one] at hz
  change |U - (n*h+limitAt h M x) * base η f - V| ≤ ε
  rw [show U - (n*h+limitAt h M x) * base η f - V =
    U - base η f * M (x+n*h) - V + ((M (x+n*h) - n*h) - limitAt h M x) * base η f by ring]
  exact (abs_add_le _ _).trans ((add_le_add hv hz).trans_eq (add_halves _))

end UnitBall

section Removal

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)
variable (D : Cascade ν G p m h e) (K : Supported L ν G F)

omit [IsProbabilityMeasure η] in
lemma decomposition (P : Profile ν G) (t : ℝ) (hf : Test f) :
    reading ν G high t f = reading ν G trim t f - reading ν G keep t f := by
  rw [eq_sub_iff_add_eq,add_comm,reading,reading,reading,
    ← integral_add (hf.multiply (P.lower _)) (hf.multiply (P.upper _))]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [together,mul_add])

def TailLaw (ν η : Measure X) (G : X → ℝ) (h : ℝ) (k : ℝ → ℝ) :=
  ∀ x, UniformZero UnitTest (fun n f ↦ |reading ν G high (x+n*h) f - k x * base η f|)

include g D in
theorem cancellation (M : Data p m h (total ν G trim) (total ν G high) (total ν G keep)) :
    TailLaw ν η G h (coefficient h (total ν G trim) (total ν G keep)) := by
  intro x ε hε
  have h₁ := expansion g D (D.profile.bound_cap L) M.cap x
  have h₂ := expansion g D (D.profile.bound_low L) M.small x
  filter_upwards [h₁ (ε/2) (half_pos hε),h₂ (ε/2) (half_pos hε)] with n hn hm
  intro f hf
  rw [decomposition D.profile _ hf.1,coefficient]
  refine le_trans ?_ ((add_le_add (hn f hf) (hm f hf)).trans_eq (add_halves _))
  apply le_trans (le_of_eq (congrArg abs _)) (abs_sub _ _)
  ring

end Removal

end LatticeRead
end
