import RowWalk.Coupling

/-! # Integrated excess and exponential deviation from the operator norm -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section Net

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]

structure HalfNet (V : Type*) [NormedAddCommGroup V] where
  nodes : Finset V
  unit : ∀ y ∈ nodes, ‖y‖ = 1
  near : ∀ x : V, ‖x‖ = 1 → ∃ y ∈ nodes, ‖x - y‖ ≤ 1/2

theorem half_net (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Nonempty (HalfNet V) := by
  letI : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨s,hs,hf,hn⟩ := (isCompact_sphere (0 : V) 1).finite_cover_balls
    (show (0 : ℝ) < 1/2 by norm_num)
  refine ⟨hf.toFinset,fun y hy ↦ ?_,fun x hx ↦ ?_⟩
  · simpa [Metric.mem_sphere] using hs (hf.mem_toFinset.mp hy)
  · have ht := hn (show x ∈ Metric.sphere (0 : V) 1 by simpa [Metric.mem_sphere] using hx)
    obtain ⟨y,hy,hb⟩ := Set.mem_iUnion₂.mp ht
    exact ⟨y,hf.mem_toFinset.mpr hy,by simpa [dist_eq_norm] using (Metric.mem_ball.mp hb).le⟩

lemma extend_norm (B : Module.End ℝ V) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ x, ‖x‖ = 1 → ‖B x‖ ≤ M) : op B ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro x
  change ‖B x‖ ≤ _
  by_cases hx : x = 0
  · simp [hx]
  conv_lhs => rw [← recover_norm x,map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (h _ (normalized hx)) (norm_nonneg _)

theorem HalfNet.control (N : HalfNet V) (B : Module.End ℝ V) {M : ℝ}
    (hm : 0 ≤ M) (h : ∀ y ∈ N.nodes, ‖B y‖ ≤ M) : op B ≤ 2 * M := by
  have hh : op B ≤ op B * (1/2) + M := by
    refine extend_norm _ (add_nonneg (mul_nonneg (op_nn _) (by norm_num)) hm) ?_
    intro x hx
    obtain ⟨y,hy,hd⟩ := N.near x hx
    have h₁ := (op_le B (x-y)).trans (mul_le_mul_of_nonneg_left hd (op_nn _))
    rw [map_sub] at h₁
    exact (norm_le_norm_sub_add (B x) (B y)).trans (add_le_add h₁ (h y hy))
  linarith

lemma unit_le_op (T : Action V) (hx : ‖x‖ = 1) : ‖T x‖ ≤ op T.toLinearMap := by
  simpa only [hx,mul_one] using op_le T.toLinearMap x

end Net

section NetLoss

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}

def logOp (T : L → Action V) (w : Word L n) := log (op (walk T w).toLinearMap)

def loss (T : L → Action V) (x : V) (w : Word L n) :=
  logOp T w - log ‖walk T w x‖

omit [Fintype L] [MeasurableSpace L] in
theorem loss_nn (T : L → Action V) (hx : ‖x‖ = 1) (w : Word L n) :
    0 ≤ loss T x w :=
  sub_nonneg.mpr (Real.log_le_log (norm_pos _ hx) (unit_le_op _ hx))

omit [MeasurableSpace L] in
theorem HalfNet.discrepancy (N : HalfNet V) (T : L → Action V) (hx : ‖x‖ = 1)
    (k : ℕ) (w : Word L n) :
    max (loss T x w - (log 2 + k * speed T)) 0 ≤
      ∑ y ∈ N.nodes, disparity T k y x w := by
  let A := walk T w
  let R := ∑ y ∈ N.nodes, disparity T k y x w
  let B := R + k * speed T + log ‖A x‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hop : op A.toLinearMap ≤ 2 * Real.exp B := by
    refine N.control _ (exp_pos _).le fun y hy ↦ ?_
    have hh : disparity T k y x w ≤ R :=
      Finset.single_le_sum (f := fun z ↦ disparity T k z x w) (fun _ _ ↦ le_max_right _ _) hy
    have hb : log ‖A y‖ - log ‖A x‖ - k * speed T ≤ R :=
      (sub_le_sub_right (le_abs_self _) _).trans ((le_max_left _ _).trans hh)
    change ‖A y‖ ≤ _
    rw [← Real.log_le_iff_le_exp (norm_pos A (N.unit _ hy))]
    unfold B
    linarith
  have hl := Real.log_le_log ((norm_pos A hx).trans_le (unit_le_op A hx)) hop
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos _).ne',Real.log_exp] at hl
  refine max_le ?_ hR
  change log (op A.toLinearMap) - log ‖A x‖ - (log 2 + k * speed T) ≤ R
  unfold B at hl
  linarith

lemma mean_sum {ι : Type*} (s : Finset ι) (p : Measure L) (f : ι → Word L n → ℝ) :
    mean p (fun w ↦ ∑ i ∈ s, f i w) = ∑ i ∈ s, mean p (f i) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

end NetLoss

section Loss

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
    {S : Type*} {u : S → V} {step : S → L → S}
    [MeasurableSingletonClass L] [IsProbabilityMeasure p]
open Projection
variable {K q : ℝ}

lemma decay_slide (K q : ℝ) (hn : 0 < n) (j k : ℕ) :
    decay K q n (j + k*n) = decay K q n j * q^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_comm _ n,decay_shift K q hn,ih,pow_succ]
    ring

theorem Motion.remainder (h : Motion T u step) (ha : α ≤ 1)
    (hc : (directions p step).Coupling (power u α) (decay K q n))
    (hn : 0 < n) (hq : 0 ≤ q) (m k : ℕ) (s t : S) :
    mean p (disparity (n := m) T (k*n) (u s) (u t)) ≤
      speed T * (∑' j, decay K q n j) * q^k := by
  apply (h.budget ha m (k*n) s t).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (speed_nn T)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (hc.total.sum_le_tsum (Finset.range m) (fun j _ ↦ hc.pos j)) (pow_nonneg hq k))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← decay_slide K q hn]
  exact (hc.contract _ s t).trans (mul_le_of_le_one_right (hc.pos _) (hc.diam s t))

/-- The same constants work for every word length and every unit
vector, before restricting to decomposable directions. -/
theorem Test.excess (b : Test p T n) :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
    ∀ m k : ℕ, ∀ x : V, ‖x‖ = 1 →
      mean p (fun w : Word L m ↦
        max (loss T x w - (log 2 + (k*n : ℕ) * speed T)) 0) ≤ C * q^k := by
  obtain ⟨α,q,K,_,ha,hq,hu,_,hc⟩ := b.synchronize (sphere_motion T)
  obtain ⟨N⟩ := half_net V
  let B := speed T * ∑' j, decay K q n j
  have hb : 0 ≤ B := mul_nonneg (speed_nn _) (tsum_nonneg hc.pos)
  refine ⟨q,N.nodes.card * B,hq,hu,mul_nonneg (Nat.cast_nonneg _) hb,fun m k x hx ↦ ?_⟩
  apply (mean_le p (N.discrepancy T (n := m) hx (k*n))).trans
  rw [mean_sum _ _ (fun y ↦ disparity T (n := m) (k*n) y x),mul_assoc]
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro y hy
  exact (sphere_motion T).remainder ha hc b.length hq.le m k ⟨y,N.unit y hy⟩ ⟨x,hx⟩

theorem Test.mean_loss (b : Test p T n) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ m : ℕ, ∀ x, ‖x‖ = 1 →
      mean p (loss T (n := m) x) ≤ R := by
  obtain ⟨q,C,_,_,hC,h⟩ := b.excess
  refine ⟨C + log 2,add_nonneg hC (log_nonneg (by norm_num)),fun m x hx ↦ ?_⟩
  have hr := h m 0 x hx
  simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one] at hr
  have hsum := (mean_le p (n := m) (fun w ↦ le_max_left (loss T x w - log 2) 0)).trans hr
  rw [mean_sub,mean_const] at hsum
  exact sub_le_iff_le_add.mp hsum

end Loss

section Probability

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} {n : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V}
    [FiniteDimensional ℝ V]
    {T : L → Action V} {a : Word L n → ℝ} {α : ℝ}
    {S : Type*} {u : S → V} {step : S → L → S}
    [MeasurableSingletonClass L] [IsProbabilityMeasure p]
open Projection

def tailProb (p : Measure L) (f : Word L n → ℝ) (z : ℝ) :=
  mean p (fun w ↦ if z < f w then 1 else 0)

theorem tail_transfer {B D q C : ℝ} (hd : 0 < D)
    (hq : 0 < q) (hu : q < 1) (hc : 0 ≤ C)
    {f : Word L n → ℝ}
    (h : ∀ k : ℕ, mean p (fun w ↦ max (f w - (B + k*D)) 0) ≤ C * q^k)
    (z : ℝ) :
    tailProb p f z ≤
      (C+1)*Real.exp (-(log q / D)*(B+1) - log q) * Real.exp ((log q / D)*z) := by
  rw [mul_assoc,← Real.exp_add]
  have hneg := Real.log_neg hq hu
  rw [show -(log q / D)*(B+1) - log q + log q / D * z =
    ((z-(B+1))/D-1) * log q by ring]
  by_cases hz : z < B+1
  · have h₁ : 1 ≤ Real.exp (((z-(B+1))/D-1) * log q) :=
      Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.le) hd.le).trans
          zero_le_one)) hneg.le)
    have ht : tailProb p f z ≤ 1 := by
      rw [← mean_const p n 1]
      apply mean_le
      intro w
      split <;> simp
    exact ht.trans (one_le_mul_of_one_le_of_one_le (by linarith) h₁)
  · let k := ⌊(z - (B+1))/D⌋₊
    have hk : (k:ℝ)*D ≤ z-(B+1) :=
      (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (le_of_not_gt hz)) hd.le))
    have hs : (z-(B+1))/D-1 ≤ k :=
      sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
    have he : q^k ≤ Real.exp (((z-(B+1))/D-1) * log q) := by
      have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hs hneg.le)
      rwa [Real.exp_nat_mul,Real.exp_log hq] at ht
    apply le_trans _ ((h k).trans (mul_le_mul (by linarith : C ≤ C+1) he
      (pow_nonneg hq.le _) (by linarith)))
    apply mean_le
    intro w
    split
    · exact (show (1:ℝ) ≤ f w - (B+k*D) by linarith).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem Test.prob_loss (b : Test p T n) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ m : ℕ, ∀ x, ‖x‖ = 1 → ∀ z : ℝ,
      tailProb p (loss (n := m) T x) z ≤ C * Real.exp (-c*z) := by
  obtain ⟨q,C,hq,hu,hC,h⟩ := b.excess
  let D := (n:ℝ)*speed T + 1
  have hd : 0 < D := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (speed_nn _))
    zero_lt_one
  refine ⟨(C+1)*Real.exp (-(log q / D)*(log 2+1) - log q),-(log q / D),
    mul_pos (by linarith) (exp_pos _),neg_pos.mpr (div_neg_of_neg_of_pos (log_neg hq hu) hd),
    fun m x hx z ↦ ?_⟩
  rw [neg_neg]
  refine tail_transfer hd hq hu hC (fun k ↦ le_trans ?_ (h m k x hx)) z
  apply mean_le
  intro w
  refine max_le_max (sub_le_sub_left ?_ _) le_rfl
  unfold D
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

end Probability

end RowWalk
end
