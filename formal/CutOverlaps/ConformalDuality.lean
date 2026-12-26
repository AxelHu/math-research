import CutOverlaps.ConformalStationary

/-! Concatenating independent finite packets, then taking the
uniform phase. Recovery at complete cuts gives a rate lower bound
for any finite report. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A I J : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
variable {m n : ℕ}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable (p : Law I) (hm : 0 < m) (V : I → Word A m)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem expansion_ergodic :
    Ergodic (shift m) ((iid p).μ.map (expand hm V)) := by
  have E : Ergodic (shift 1) (iid p).μ := (Line.bernoulli (realize p)).ergodic one_ne_zero
  have h : MeasurePreserving (expand hm V) (iid p).μ ((iid p).μ.map (expand hm V)) :=
    ⟨expand_measurable _ _,rfl⟩
  exact h.ergodic_of_ergodic_semiconj E (measurable_shift _) (expand_shift hm V)

def concatenate : Aligned A m :=
  letI := Measure.isProbabilityMeasure_map (μ := (iid p).μ)
    (expand_measurable hm V).aemeasurable
  ⟨(iid p).μ.map (expand hm V),(expansion_ergodic p hm V).toMeasurePreserving⟩

def phases : Stat A := (concatenate p hm V).stationary hm

omit [Fintype A] [MeasurableSingletonClass A] in
theorem phases_ergodic : Ergodic (shift 1) (phases p hm V).μ :=
  (concatenate p hm V).ergodic hm (expansion_ergodic p hm V)

theorem aligned (j : ℕ) :
    segment (concatenate p hm V).μ 0 (j*m) = map (stack hm V) (window (iid p) j) := by
  haveI := Measure.isProbabilityMeasure_map (μ := (iid p).μ) (measurable_block 0 j).aemeasurable
  rw [window,←atoms_map]
  have h : ((concatenate p hm V).μ.map (block 0 (j*m))) =
      (((iid p).μ.map (block 0 j)).map (stack hm V)) := by
    change (((iid p).μ.map (expand hm V)).map (block 0 (j*m))) = _
    rw [Measure.map_map (measurable_block _ _) (expand_measurable _ _),
      Measure.map_map (measurable_of_finite _) (measurable_block _ _)]
    exact congrArg (fun f => (iid p).μ.map f) (funext (fun x => expand_prefix hm V x j))
  ext w
  exact congrArg (fun μ : Measure (Word A (j*m)) => μ.real {w}) h

theorem start : segment (concatenate p hm V).μ 0 m = map V p := by
  have h : ((concatenate p hm V).μ.map (block 0 m)) = ((realize p).map V) := by
    change (((iid p).μ.map (expand hm V)).map (block 0 m)) = _
    rw [Measure.map_map (measurable_block _ _) (expand_measurable _ _)]
    have e : block 0 m ∘ expand hm V = V ∘ (fun x : Path I => x 0) := by
      funext x
      simpa only [Nat.zero_mul,Nat.cast_zero] using expand_block hm V x 0
    rw [e,←Measure.map_map (measurable_of_finite V) (measurable_pi_apply (0:ℤ))]
    exact congrArg (fun μ : Measure I => μ.map V)
      (Measure.infinitePi_map_eval (fun _ : ℤ => realize p) 0)
  ext w
  exact congrArg (fun μ : Measure (Word A m) => μ.real {w})
    (h.trans (realized_map p V).map_eq) |>.trans (realized (map V p) w)

theorem recovered [Nonempty A] (d : Spectrum.Reading A) (Y : I → J)
    (pos : ∀ y, 0 < map Y p y)
    (recover : ∀ j, ∀ w z : Word I j, d.read (j*m) (stack hm V w) =
      d.read (j*m) (stack hm V z) → Y ∘ w = Y ∘ z) :
    H (map Y p) / m ≤ d.rate (phases p hm V) := by
  apply (concatenate p hm V).rate hm
  intro j _
  rw [Reading.cost,aligned,←iid_entropy (map Y p) pos,←iid_word_map p Y]
  unfold obs
  rw [stdSimplex.map_comp_apply]
  exact obs_le (window (iid p) j) _ _ (recover j)

end CutOverlaps.Lorentz.Spectrum
end

/-! Exact stationary variational formulae for the finite objectives,
and the limit of the weighted pressure for every real s. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Model

variable (M : Model A) [Nonempty A] {u s c : ℝ}

theorem S_limit (hu : 0 ≤ u) :
    IsGreatest (range (M.limiting (slope u))) (M.S u) ∧
      Tendsto (M.Sₙ u) atTop (𝓝 (M.S u)) := by
  obtain ⟨ν,b,l⟩ := M.variational (slope_ok hu) (v := M.Sₙ u) (by
    filter_upwards [M.sn_max u,eventually_gt_atTop 0] with n opt hn
    rwa [M.sn_eq hn])
  rw [S,b.csSup_eq]
  exact ⟨b,l⟩

theorem B_limit (k : ℝ) (hc : 0 ≤ c) :
    IsGreatest (range (M.limiting (capped k c))) (M.B k c) ∧
      Tendsto (M.Bₙ k c) atTop (𝓝 (M.B k c)) := by
  obtain ⟨ν,b,l⟩ := M.variational (capped_ok k hc) (v := M.Bₙ k c) (by
    filter_upwards [M.bn_max k c,eventually_gt_atTop 0] with n opt hn
    rwa [M.bn_eq hn])
  rw [B,b.csSup_eq]
  exact ⟨b,l⟩

def sum (u s : ℝ) (n : ℕ) : ℝ :=
  ∑ y : M.d.Out n, (M.reports n y)^(order u) * (M.scale n y)^((1-order u)*s)

def pressure (u s : ℝ) : ℝ :=
  sSup (range (M.limiting (straight u s))) / (1+u)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem finite_straight (u s : ℝ) (n : ℕ) (t : Law (M.d.Out n)) :
    M.finite (straight u s) n t = score (M.reports n) (M.L n) u s t / n := by
  unfold finite straight score
  rw [sub_div,sub_div,mul_div_assoc,mul_div_assoc]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem gibbs_level (hu : 0 ≤ u) (s : ℝ) (n : ℕ) :
    IsGreatest (range (M.finite (straight u s) n)) ((1+u) * (-bits (M.sum u s n) / n)) := by
  haveI : Nonempty (M.d.Out n) := ⟨M.d.read n (Classical.arbitrary _)⟩
  obtain ⟨⟨q,h⟩,b⟩ := weighted_gibbs (M.reports n) (M.reports_pos n)
    (M.scale n) (M.pos n) hu s
  rw [←mul_div_assoc]
  refine ⟨⟨q,(M.finite_straight _ _ _ _).trans (congrArg (· / (n:ℝ)) h)⟩,?_⟩
  rintro _ ⟨p,rfl⟩
  rw [M.finite_straight]
  exact div_le_div_of_nonneg_right (b (mem_range_self _)) (Nat.cast_nonneg _)

theorem weighted (hu : 0 ≤ u) (s : ℝ) :
    IsGreatest (range (M.limiting (straight u s))) ((1+u) * M.pressure u s) ∧
    Tendsto (fun n : ℕ => Real.log (M.sum u s n) / Real.log 2 / n)
      atTop (𝓝 (M.pressure u s)) := by
  obtain ⟨ν,b,l⟩ := M.variational (straight_ok hu s)
    (v := fun n => (1+u) * (-bits (M.sum u s n) / n))
    (Eventually.of_forall (M.gibbs_level hu s))
  have pos : 1+u ≠ 0 := by positivity
  rw [pressure,b.csSup_eq,mul_div_cancel₀ _ pos]
  refine ⟨b,?_⟩
  simpa only [mul_div_cancel_left₀ _ pos,bits,neg_div,neg_neg] using l.div_const (1+u)

theorem S_nonneg (hu : 0 ≤ u) : 0 ≤ M.S u := by
  apply ge_of_tendsto (M.S_limit hu).2
  filter_upwards [M.sn_max u,M.eventually_long] with n h e
  apply le_trans _ (h.2 (mem_range_self (M.reports n)))
  rw [sn,show KL (M.reports n) (M.reports n) = 0 from sub_self _,mul_zero,sub_zero]
  exact div_nonneg (H_nonneg _) (e _).le

end Model
end CutOverlaps.Lorentz.Spectrum
end

/-! Cost of a padded independent packet, uniformly over its law.
The estimate covers both the reference and the geometric charge. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

def close (f : Charge A) (n m : ℕ) (ε : ℝ) :=
  Good (per f) m (ε/4) ∧ m ≤ 2*n ∧
    ∀ (w : Word A n) (v : Word A m), Padded w v → |f m v - f n w| ≤ n*(ε/4)

theorem close_eventually {f : Charge A} (a : Regular (per f)) {d : ℕ → ℕ}
    (light : Tendsto (fun n : ℕ => (d n:ℝ)/n) atTop (𝓝 0))
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop, close f n (n+d n) ε := by
  have high : Tendsto (fun n => n+d n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  have e : 0 < ε/4 := by positivity
  filter_upwards [padding f a light e,high.eventually (a _ e),
    light.eventually_lt_const one_pos,eventually_gt_atTop 0] with n b h s pn
  have l : d n < n := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr pn),one_mul] at s
    exact_mod_cast s
  exact ⟨h,by omega,b⟩

variable {f : Charge A} {ε : ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem close.raw (a : close f n m ε) (V : Word A n → Word A m)
    (h : ∀ w, Padded w (V w)) (p : Law (Word A n)) :
    |mean p (fun w => f m (V w)) - mean p (f n)| ≤ n*(ε/4) := by
  have z (w : Word A n) := abs_le.mp (a.2.2 _ _ (h w))
  rw [←mean_sub]
  exact abs_le.mpr ⟨(mean_const p _).symm.trans_le (mean_le p fun w _ => (z w).1),
    (mean_le p fun w _ => (z w).2).trans_eq (mean_const p _)⟩

theorem close.phase (a : close f n m ε) (reg : Regular (per f))
    (he : 0 < ε) (hm : 0 < m) (V : Word A n → Word A m)
    (h : ∀ w, Padded w (V w)) (p : Law (Word A n)) :
    |m*charge (per f) (phases p hm V) - mean p (f n)| ≤ n*ε := by
  have u := reg.offset a.1 hm (concatenate p hm V)
  rw [start,mean_map] at u
  let G (w : Word A n) := f m (V w)
  change |mean p (fun w => G w / m) - charge (per f) (phases p hm V)| ≤ ε/4 at u
  rw [mean_div] at u
  have pm : (0:ℝ)<m := Nat.cast_pos.mpr hm
  have t := mul_le_mul_of_nonneg_left u pm.le
  have ab (z : ℝ) : m*|z| = |(m:ℝ)*z| := by rw [abs_mul,abs_of_pos pm]
  rw [ab,mul_sub,mul_div_cancel₀ _ pm.ne'] at t
  have v := a.raw V h p
  change |mean p G - mean p (f n)| ≤ _ at v
  have b : (m:ℝ) ≤ 2*n := by exact_mod_cast a.2.1
  rw [abs_sub_comm] at t
  exact (abs_sub_le _ _ _).trans ((add_le_add t v).trans (by
    nlinarith only [mul_le_mul_of_nonneg_right b he.le,mul_nonneg (Nat.cast_nonneg n) he.le]))

end CutOverlaps.Lorentz.Spectrum
end

/-! The unique pressure zero is the uncapped variational maximum. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Model
variable (M : Model A) [Nonempty A] {u s t : ℝ}

theorem weighted_strict (hu : 0 ≤ u) : StrictAnti (M.pressure u) := by
  intro s t e
  obtain ⟨ν,h⟩ := (M.weighted hu t).1.1
  have hi := (M.weighted hu s).1.2 (mem_range_self ν)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1+u)
  rw [←h]
  exact lt_of_lt_of_le (sub_lt_sub_left (mul_lt_mul_of_pos_right e (M.chi_pos ν)) _) hi

theorem weighted_zero (hu : 0 ≤ u) : M.pressure u (M.S u) = 0 := by
  have p := (M.weighted hu (M.S u)).1
  have q := (M.S_limit hu).1
  have h : (1+u)*M.pressure u (M.S u) = 0 := by
    apply le_antisymm
    · obtain ⟨ν,h⟩ := p.1
      rw [←h]
      exact sub_nonpos.mpr ((div_le_iff₀ (M.chi_pos ν)).mp (q.2 (mem_range_self ν)))
    obtain ⟨ν,h⟩ := q.1
    have e := (div_eq_iff (M.chi_pos ν).ne').mp h
    exact (sub_nonneg.mpr e.ge).trans (p.2 (mem_range_self ν))
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem zero_iff (hu : 0 ≤ u) : M.pressure u s = 0 ↔ s = M.S u :=
  ⟨fun h => (M.weighted_strict hu).injective (h.trans (M.weighted_zero hu).symm),
    fun e => e ▸ M.weighted_zero hu⟩

theorem S_max (hu : 0 ≤ u) :
    IsGreatest (range (fun ν : Stat A => (M.R ν-u*M.J ν) / M.chi ν)) (M.S u) :=
  (M.S_limit hu).1

theorem B_max (k : ℝ) (hu : 0 ≤ u) :
    IsGreatest (range (fun ν : Stat A =>
      min k (M.R ν / M.chi ν) - u*(M.J ν / M.chi ν))) (M.B k u) :=
  (M.B_limit k hu).1

theorem B_nonneg {k : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u) : 0 ≤ M.B k u := by
  apply ge_of_tendsto (M.B_limit k hu).2
  filter_upwards [M.bn_max k u,M.eventually_long] with n h e
  apply le_trans _ (h.2 (mem_range_self (M.reports n)))
  rw [bn,show KL (M.reports n) (M.reports n) = 0 from sub_self _,zero_div,mul_zero,sub_zero]
  exact le_min hk (div_nonneg (H_nonneg _) (e _).le)

theorem B_le (k : ℝ) (hu : 0 ≤ u) : M.B k u ≤ k := by
  obtain ⟨ν,h⟩ := (M.B_max k hu).1
  rw [←h]
  exact (sub_le_self _ (mul_nonneg hu (div_nonneg (M.J_nn ν) (M.chi_pos ν).le))).trans
    (min_le_left _ _)

end Model
end CutOverlaps.Lorentz.Spectrum
end

/-! Two-point mixtures are tested before taking the limit, directly
on the original spellings. Only concavity is needed. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Model
variable (M : Model A) {k c a b : ℝ}

def X (k c : ℝ) (ν : Stat A) := M.R ν - c*M.J ν - M.B k c * M.chi ν
def Y (k c : ℝ) (ν : Stat A) := k*M.chi ν - c*M.J ν - M.B k c * M.chi ν

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem bounds (k : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ n in atTop, ∀ p : Law (Word A n),
      min (M.d.norm p - c * M.divergence p - M.Bₙ k c n * M.clock p)
          (k * M.clock p - c * M.divergence p - M.Bₙ k c n * M.clock p) ≤ 0 := by
  obtain ⟨z,pz,hz⟩ := M.growth
  filter_upwards [hz,M.lift_max (capped_ok k hc),M.bn_max k c,eventually_gt_atTop 0]
    with n low h e hn
  intro p
  rw [←M.bn_eq hn] at e
  have u := (h _ e).2 (mem_range_self p)
  have pos : 0 < M.clock p := pz.trans_le (low _)
  unfold lifted capped at u
  rw [←mul_div_assoc,←min_sub_sub_right] at u
  rw [min_le_iff] at u ⊢
  rcases u with e|e
  · right
    have t := (le_div_iff₀ pos).mp (sub_le_comm.mp e)
    linarith only [t]
  · left
    rw [←sub_div,div_le_iff₀ pos] at e
    exact sub_nonpos.mpr e

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem mixture (p q : Law (Word A n)) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    M.clock (mix p q ha hb e) = a*M.clock p+b*M.clock q ∧
    M.divergence (mix p q ha hb e) ≤ a*M.divergence p+b*M.divergence q ∧
    a*M.d.norm p+b*M.d.norm q ≤ M.d.norm (mix p q ha hb e) := by
  refine ⟨?_,?_,?_⟩
  · rw [M.clock_eq,M.clock_eq,M.clock_eq,mix_mean]
  · unfold divergence
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (mix_KL p q ha hb e _) (Nat.cast_nonneg _)
  · unfold Reading.norm obs
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,mix_map]
    exact div_le_div_of_nonneg_right (mix_H _ _ ha hb e) (Nat.cast_nonneg _)

variable [Nonempty A]

theorem compatible (k : ℝ) (hc : 0 ≤ c) : Compatible (M.X k c) (M.Y k c) := by
  intro ν μ a b ha hb e
  let ξ (n : ℕ) (p : Law (Word A n)) := M.d.norm p - c*M.divergence p -
    M.Bₙ k c n * M.clock p
  let η (n : ℕ) (p : Law (Word A n)) := k*M.clock p - c*M.divergence p -
    M.Bₙ k c n * M.clock p
  have x (ν : Stat A) : Tendsto (fun n => ξ n (window ν n)) atTop (𝓝 (M.X k c ν)) :=
    ((M.R_limit ν).sub ((M.J_limit ν).const_mul c)).sub
      ((M.B_limit k hc).2.mul (M.chi_limit ν))
  have y (ν : Stat A) : Tendsto (fun n => η n (window ν n)) atTop (𝓝 (M.Y k c ν)) :=
    (((M.chi_limit ν).const_mul k).sub ((M.J_limit ν).const_mul c)).sub
      ((M.B_limit k hc).2.mul (M.chi_limit ν))
  have lim := (((x ν).const_mul a).add ((x μ).const_mul b)).min
    (((y ν).const_mul a).add ((y μ).const_mul b))
  apply le_of_tendsto lim
  filter_upwards [M.bounds k hc] with n bound
  let p := window ν n
  let q := window μ n
  obtain ⟨t,j,h⟩ := M.mixture p q ha hb e
  have cost := mul_le_mul_of_nonneg_left j hc
  apply le_trans _ (bound (mix p q ha hb e))
  dsimp only [ξ,η]
  change min (a*ξ n p+b*ξ n q) (a*η n p+b*η n q) ≤ _
  unfold ξ η
  rw [t]
  exact min_le_min (by linarith only [h,cost]) (by linarith only [cost])

end Model
end CutOverlaps.Lorentz.Spectrum
end

/-! The dual pressure expression, including the endpoint where
the constrained maximum attains the ambient cap. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Model
variable (M : Model A) [Nonempty A] {c u : ℝ}

theorem zero_cost : ∃ ν : Stat A, M.J ν = 0 := by
  obtain ⟨ν,φ,_,b,_,_,h,_,l,_⟩ := M.capture (N := fun i => i+1)
    (tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id) (fun _ => Nat.succ_pos _)
    (fun i => M.r.p (i+1))
  have eq : b = 0 := tendsto_nhds_unique l (by
    simp only [divergence,KL,H,sub_self,zero_div]
    exact tendsto_const_nhds)
  exact ⟨ν,le_antisymm (h.trans_eq eq) (M.J_nn ν)⟩

theorem S_le (hu : 0 ≤ u) : M.S u ≤ M.S 0 := by
  obtain ⟨ν,h⟩ := (M.S_max hu).1
  rw [←h]
  have b := (M.S_max le_rfl).2 (mem_range_self ν)
  rw [zero_mul,sub_zero] at b
  exact (div_le_div_of_nonneg_right (sub_le_self _ (mul_nonneg hu (M.J_nn ν)))
    (M.chi_pos ν).le).trans b

theorem dual_bound (k : ℝ) (hc : 0 < c) (hu : c ≤ u) :
    (k-M.S u) / u ≤ (k-M.B k c) / c := by
  obtain ⟨ν,h⟩ := (M.B_max k hc.le).1
  let j := M.J ν / M.chi ν
  have x : M.B k c + c*j ≤ M.R ν / M.chi ν :=
    (le_sub_iff_add_le.mp h.ge).trans (min_le_right _ _)
  have y : M.B k c + c*j ≤ k :=
    (le_sub_iff_add_le.mp h.ge).trans (min_le_left _ _)
  have t : M.R ν / M.chi ν - u*j ≤ M.S u := by
    rw [show j = M.J ν / M.chi ν from rfl,←mul_div_assoc,←sub_div]
    exact (M.S_max (hc.le.trans hu)).2 (mem_range_self ν)
  rw [div_le_div_iff₀ (hc.trans_le hu) hc]
  linarith only [mul_le_mul_of_nonneg_left (x.trans (sub_le_iff_le_add.mp t)) hc.le,
    mul_le_mul_of_nonneg_left y (sub_nonneg.mpr hu)]

theorem dual_point (k : ℝ) (hc : 0 < c) (hk : M.B k c < k) :
    ∃ u : ℝ, c ≤ u ∧ (k-M.B k c) / c ≤ (k-M.S u) / u := by
  obtain ⟨ν,hν⟩ := M.zero_cost
  have live : 0 < M.Y k c ν := by
    rw [Y,hν,mul_zero,sub_zero,←sub_mul]
    exact mul_pos (sub_pos.mpr hk) (M.chi_pos ν)
  obtain ⟨t,ht,p⟩ := (M.compatible k hc.le).separate ⟨ν,live⟩
  let u := c*(1+t)
  have hu : c ≤ u := le_mul_of_one_le_right hc.le (le_add_of_nonneg_right ht)
  obtain ⟨μ,hμ⟩ := (M.S_max (hc.le.trans hu)).1
  have e := p μ
  unfold X Y at e
  have high : M.S u ≤ k-(1+t)*(k-M.B k c) := by
    rw [←hμ,div_le_iff₀ (M.chi_pos μ)]
    unfold u
    linarith only [e]
  refine ⟨u,hu,?_⟩
  rw [div_le_div_iff₀ hc (hc.trans_le hu)]
  unfold u
  linarith only [mul_le_mul_of_nonneg_left high hc.le]

theorem dual (k : ℝ) (hc : 0 < c) :
    M.B k c = k - c * sSup ((fun u => (k-M.S u) / u) '' Ici c) := by
  let S := (fun u => (k-M.S u) / u) '' Ici c
  have high : (k-M.B k c)/c ∈ upperBounds S := by
    rintro _ ⟨u,h,rfl⟩
    exact M.dual_bound k hc h
  have low : (k-M.B k c)/c ≤ sSup S := by
    rcases (M.B_le k hc.le).eq_or_lt with h|h
    · rw [h,sub_self,zero_div]
      have lim := (tendsto_const_nhds (x := k-M.S 0)).div_atTop (tendsto_id (α := ℝ))
      apply le_of_tendsto lim
      filter_upwards [eventually_ge_atTop c] with u hu
      have pu := hc.le.trans hu
      refine le_trans ?_ (le_csSup ⟨_,high⟩ (show (k-M.S u)/u ∈ S from ⟨u,hu,rfl⟩))
      exact div_le_div_of_nonneg_right (sub_le_sub_left (M.S_le pu) _) pu
    obtain ⟨u,hu,e⟩ := M.dual_point k hc h
    exact e.trans (le_csSup ⟨_,high⟩ ⟨u,hu,rfl⟩)
  have eq := le_antisymm (csSup_le (show S.Nonempty from
    ⟨_,c,mem_Ici.mpr le_rfl,rfl⟩) high) low
  change _ = k-c*sSup S
  rw [eq,mul_div_cancel₀ _ hc.ne',sub_sub_cancel]

end Model
end CutOverlaps.Lorentz.Spectrum
end

/-! Use marginals of a stationary law as trials. A small full-support
perturbation preserves all three limiting rates. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

def small (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

theorem small_pos (n : ℕ) : 0 < small n := by unfold small; positivity

theorem small_le (n : ℕ) : small n ≤ 1 :=
  inv_le_one_of_one_le₀ (by simp)

theorem small_lim : Tendsto small atTop (𝓝 0) :=
  (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem approximate {f g : ℕ → ℝ} {a : ℝ} (t : Tendsto f atTop (𝓝 a))
    (e : ∀ n, |g n - f n| < small n) : Tendsto g atTop (𝓝 a) := by
  have h : Tendsto (fun n => g n - f n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (e n).le) small_lim
  simpa only [sub_add_cancel,zero_add] using h.add t

namespace Model
variable (M : Model A)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem perturb (p : Law (Word A n)) :
    ∃ t : Law (Word A n), (∀ i, 0 < t i) ∧
      |M.d.norm t - M.d.norm p| < small n ∧
      |M.divergence t - M.divergence p| < small n ∧
      |M.clock t - M.clock p| < small n := by
  let t (j : ℕ) := mix (M.r.p n) p (small_pos j).le
    (sub_nonneg.mpr (small_le j)) (show small j+(1-small j)=1 by ring)
  have lim : Tendsto t atTop (𝓝 p) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    have h := (small_lim.mul_const (M.r.p n i)).add
      (((tendsto_const_nhds (x := (1:ℝ))).sub small_lim).mul_const (p i))
    change Tendsto (fun j => small j * M.r.p n i + (1-small j)*p i)
      atTop (𝓝 (p i))
    simpa only [zero_mul,sub_zero,one_mul,zero_add] using h
  have u := ((continuous_obs (M.d.read n)).div_const (n:ℝ)).tendsto p |>.comp lim
  have v := ((continuous_KL (M.r.p n)).div_const (n:ℝ)).tendsto p |>.comp lim
  have z := (continuous_mean (loss M.d M.scale n)).tendsto p |>.comp lim
  obtain ⟨j,h₁,h₂,h₃⟩ := ((Metric.tendsto_nhds.mp u _ (small_pos n)).and
    ((Metric.tendsto_nhds.mp v _ (small_pos n)).and
      (Metric.tendsto_nhds.mp z _ (small_pos n)))).exists
  rw [Real.dist_eq] at h₁ h₂ h₃
  refine ⟨t j,?_,h₁,h₂,?_⟩
  · exact fun i => add_pos_of_pos_of_nonneg (mul_pos (small_pos j) (M.r.pos n i))
      (mul_nonneg (sub_nonneg.mpr (small_le j)) (zero_le p i))
  rw [clock_eq,clock_eq]
  exact h₃

theorem positive (ν : Stat A) :
    ∃ p : ∀ n, Law (Word A n), (∀ n i, 0 < p n i) ∧
      Tendsto (fun n => M.d.norm (p n)) atTop (𝓝 (M.R ν)) ∧
      Tendsto (fun n => M.divergence (p n)) atTop (𝓝 (M.J ν)) ∧
      Tendsto (fun n => M.clock (p n)) atTop (𝓝 (M.chi ν)) := by
  choose p hp using fun n => M.perturb (window ν n)
  exact ⟨p,fun n => (hp n).1,approximate (M.R_limit ν) (fun n => (hp n).2.1),
    approximate (M.J_limit ν) (fun n => (hp n).2.2.1),
    approximate (M.chi_limit ν) (fun n => (hp n).2.2.2)⟩

end Model
end CutOverlaps.Lorentz.Spectrum
end

/-! A fixed slack on all sufficiently long positive trials. The same
inequality is used for ergodic approximation and for the spatial
lower bound. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

def slack (k c ε : ℝ) : Objective := fun a b z =>
  min k (a/(z+ε)) - c*((b+ε)/(z-ε))

namespace Model
variable (M : Model A) [Nonempty A] {k c t : ℝ}

def trial (k c ε : ℝ) {n : ℕ} (p : Law (Word A n)) :=
  slack k c ε (M.d.norm p) (M.divergence p) (M.clock p)

theorem trials (hc : 0 ≤ c) (lt : t < M.B k c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∃ p : Law (Word A n),
      (∀ i, 0 < p i) ∧ ε < M.clock p ∧ t < M.trial k c ε p := by
  obtain ⟨ν,h⟩ := (M.B_max k hc).1
  obtain ⟨p,hp,a,b,z⟩ := M.positive ν
  have l : Tendsto (fun j => slack k c (small j) (M.R ν) (M.J ν) (M.chi ν))
      atTop (𝓝 (M.B k c)) := by
    rw [←h]
    have u := tendsto_const_nhds (x := M.chi ν) (f := atTop (α := ℕ))
    have v := (tendsto_const_nhds (x := M.J ν)).add small_lim
    have p := M.chi_pos ν
    have x := (tendsto_const_nhds (x := M.R ν)).div (u.add small_lim) (by simpa using p.ne')
    have y := v.div (u.sub small_lim) (by simpa using p.ne')
    simpa only [slack,add_zero,sub_zero] using
      ((tendsto_const_nhds (x := k)).min x).sub (y.const_mul c)
  obtain ⟨j,hj,jl⟩ := ((l.eventually_const_lt lt).and
    (small_lim.eventually_lt_const (M.chi_pos ν))).exists
  have ps := add_pos (M.chi_pos ν) (small_pos j)
  have ns := sub_pos.mpr jl
  have g := (tendsto_const_nhds (x := k)).min (a.div (z.add_const (small j)) ps.ne')
  have d := (b.add_const (small j)).div (z.sub_const (small j)) ns.ne'
  have goal := (g.sub (d.const_mul c)).eventually_const_lt hj
  refine ⟨small j,small_pos j,?_⟩
  filter_upwards [goal,z.eventually_const_lt jl] with n high r
  exact ⟨p n,hp n,r,high⟩

end Model
end CutOverlaps.Lorentz.Spectrum
end

/-! Packet form of the variational trial. In particular the entropy
and relative entropy are taken on different alphabets. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Model
variable (M : Model A)

def geometric : Charge A := fun n w => M.L n (M.d.read n w)
def bill : Charge A := fun n w => bits (M.r.p n w)

def ready (n m : ℕ) (ε : ℝ) := close M.geometric n m ε ∧ close M.bill n m ε

theorem prepare {d : ℕ → ℕ}
    (light : Tendsto (fun n : ℕ => (d n:ℝ)/n) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, M.ready n (n+d n) ε :=
  (close_eventually (f := M.geometric) M.regular light he).and
    (close_eventually (f := M.bill) M.r.regular light he)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem time_eq (q : Law (Word A n)) : M.clock q = mean q (M.geometric n) / n := by
  rw [clock,mean_map]
  rfl

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem live (q : Law (Word A n)) (hq : ∀ w, 0 < q w) (i : M.d.Out n) :
    0 < map (M.d.read n) q i := by
  obtain ⟨w,rfl⟩ := M.onto n i
  exact (hq _).trans_le (marginal_le _ _ _)

structure Packet (M : Model A) (n m : ℕ) where
  positive : 0 < m
  V : Word A n → Word A m
  padded : ∀ w, Padded w (V w)
  injective : Function.Injective V
  recover : ∀ j, ∀ w v : Word (Word A n) j,
    M.d.read (j*m) (stack positive V w) = M.d.read (j*m) (stack positive V v) →
      M.d.read n ∘ w = M.d.read n ∘ v

namespace Packet
variable {M} (P : M.Packet n m) (q : Law (Word A n))

def law : Stat A := phases q P.positive P.V

theorem ergodic : Ergodic (shift 1) (P.law q).μ :=
  phases_ergodic _ _ _

variable [Nonempty A]

theorem R_bound (hn : 0 < n) (hq : ∀ w, 0 < q w) :
    n*M.d.norm q ≤ m*M.R (P.law q) := by
  letI : MeasurableSpace (M.d.Out n) := ⊤
  letI : MeasurableSingletonClass (M.d.Out n) := ⟨fun _ => trivial⟩
  have a := recovered q P.positive P.V M.d (M.d.read n) (M.live q hq) P.recover
  rw [Reading.norm,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : (0:ℝ)<n).ne',mul_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr P.positive)).mp a

theorem H_bound (hq : ∀ w, 0 < q w) :
    H q ≤ m*(spelling A).rate (P.law q) := by
  have e : map id q = q := stdSimplex.map_id_apply _
  have l : ∀ y, 0 < map id q y := by rw [e]; exact hq
  have a := recovered q P.positive P.V (spelling A) id l (fun _ _ _ t =>
    stack_inj P.positive P.V P.injective t)
  rw [e,div_le_iff₀ (Nat.cast_pos.mpr P.positive),mul_comm] at a
  exact a

variable {ε : ℝ} (hn : 0 < n) (he : 0 < ε) (a : M.ready n m ε)
include hn he a

theorem J_bound (hq : ∀ w, 0 < q w) :
    m*M.J (P.law q) ≤ n*(M.divergence q+ε) := by
  have b := (abs_le.mp (a.2.phase M.r.regular he P.positive P.V P.padded q)).2
  change (m:ℝ)*charge (referenceCharge M.r.p) (P.law q) - mean q (M.bill n) ≤ _ at b
  rw [J,divergence,mul_add,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : (0:ℝ)<n).ne',KL]
  unfold bill at b
  linarith only [b,P.H_bound q hq]

omit [Nonempty A] in
theorem chi_bound :
    |m*M.chi (P.law q) - n*M.clock q| ≤ n*ε := by
  rw [time_eq,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : (0:ℝ)<n).ne']
  exact a.1.phase M.regular he P.positive P.V P.padded q

end Packet
end Model
end CutOverlaps.Lorentz.Spectrum
end
