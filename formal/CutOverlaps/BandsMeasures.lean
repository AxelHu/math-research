import CutOverlaps.BandsEstimates

/-! A bound at one narrow radius controls the cone normalization at every intermediate radius. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B η A M X D : ℝ}

omit [IsTopologicalGroup Γ] [Bi Γ] [μ.IsHaarMeasure] in
theorem weight_mono (μ : Measure Γ) [IsProbabilityMeasure μ] (pr : 0 < r) (le : r ≤ s) :
    weight μ r ≤ weight μ s := by
  apply integral_mono (integ μ (bump_cont r (1 : Γ))) (integ μ (bump_cont s 1))
  intro y
  exact max_le_max le_rfl
    (sub_le_sub_left (div_le_div_of_nonneg_left dist_nonneg pr le) 1)

theorem cost (pd : 0 < D) (pt : 0 < θ) (dom : Dominance μ θ D)
    (pr : 0 < r) (le : θ*r ≤ s) : weight μ r ≤ D * weight μ s := by
  have low := dom r pr (1 : Γ) 1 (by rw [dist_self]; positivity)
  have a := low.trans (mul_le_mul_of_nonneg_left (Port.height pr 1 1) pd.le)
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (weight_pos μ _) (weight_pos μ _),
    one_mul] at a
  exact a.trans (mul_le_mul_of_nonneg_left (weight_mono μ (by positivity) le) pd.le)

theorem enlarge (pa : 0 < A) (pd : 0 < D)
    (quarter : ∀ r : ℝ, 0 < r → weight μ r ≤ A * weight μ ((1/4)*r))
    (pt : 0 < θ) (dom : Dominance μ θ D) (le : θ ≤ s) (small : s ≤ 1/4) :
    Dominance μ s (4*A*D) := by
  intro r pr x y hxy
  have near := hxy.trans ((mul_le_mul_of_nonneg_right small pr.le).trans_eq
    (show 1/4*r=r/4 by ring))
  have p := weight_pos μ r
  have al : weight μ r ≤ A * weight μ (r / 4) := by
    rw [←show 1/4*r = r/4 by ring]
    exact quarter r pr
  have prod := mul_le_mul al
    (cost pd pt dom pr (mul_le_mul_of_nonneg_right le pr.le)) p.le (p.le.trans al)
  rw [div_le_iff₀ (weight_pos μ _)]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos p)).mp
  rw [mul_one,sq]
  apply prod.trans
  calc
    _ = A*D * weight μ (s*r) * weight μ (r/4) := by ring
    _ ≤ A*D * weight μ (s*r) * (4 * weight μ r ^ 2 * double μ r x y) :=
      mul_le_mul_of_nonneg_left (Cone.lower μ pr near)
        (mul_nonneg (by positivity) (weight_pos μ _).le)
    _ = _ := by ring

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! Using a finer window with room for the change of aperture keeps the same numerical loss. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B η A M X D : ℝ}

omit [IsTopologicalGroup Γ] [Bi Γ] [BorelSpace Γ] [CompactSpace Γ]
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem lower_cost (st : Stable μ B η r) (pa : 0 < A) (le : A ≤ B) :
    Stable μ A η r := by
  obtain ⟨pr,_,pe,t,d,pt,pd,small,dom,ok⟩ := st
  refine ⟨pr,pa,pe,t,d,pt,pd,?_,dom,?_⟩
  · exact le_trans (by gcongr) small
  have test {f : Γ → ℝ} (h : Sieve.Test μ A r f) : Sieve.Test μ B r f :=
    ⟨h.prob, fun x => (h.upper x).trans le, fun x y => (h.vary x y).trans
      (mul_le_mul_of_nonneg_right le (div_nonneg dist_nonneg pr.le))⟩
  exact fun x hx f g hf hg => ok x hx f g (test hf) (test hg)

theorem price_compare (pa : 0 < A) (pd : 0 < D)
    (pm : 1 ≤ M) (high : 8*A ≤ M) (le : M^2 ≤ X) :
    Sieve.price (4*A*D) M⁻¹ ≤ Sieve.price D X⁻¹ := by
  rw [Sieve.price,Sieve.price,div_inv_eq_mul,div_inv_eq_mul]
  have small : 4*A*(1+M) ≤ X := calc
    _ ≤ 4*A*(2*M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (8*A)*M := by ring
    _ ≤ M*M := mul_le_mul_of_nonneg_right high (by linarith)
    _ ≤ X := by rwa [←sq]
  nlinarith only [mul_le_mul_of_nonneg_right small pd.le,pd]

theorem interpolate (pa : 0 < A)
    (quarter : ∀ r : ℝ, 0 < r → weight μ r ≤ A * weight μ ((1/4)*r))
    (pm : 1024 ≤ M) (high : 8*A ≤ M) (le : M^2 ≤ X)
    (h : Whirl.Sharp μ r (X⁻¹*r) X⁻¹) : Whirl.Sharp μ r (r/M) (1/M) := by
  have pr : 0 < M := by linarith
  have one : 1 ≤ M := by linarith
  have mx : M ≤ X := (le_self_pow₀ one (by decide : (2:ℕ) ≠ 0)).trans le
  have pt : 0 < X⁻¹ := inv_pos.mpr (pr.trans_le mx)
  have sub : X⁻¹ ≤ M⁻¹ := inv_anti₀ pr mx
  have small : M⁻¹ ≤ 1/4 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨B,win,st⟩ := h
  obtain ⟨t,D,_,pd,dom,eq,rfl⟩ := win.narrow
  have t_eq : t = X⁻¹ := mul_right_cancel₀ st.1.ne' eq.symm
  subst t
  have ok := enlarge pa pd quarter pt dom sub small
  have pc := price_pos (show 0 < 4*A*D by positivity) (inv_pos.mpr pr)
  have bound := price_compare pa pd one high le
  refine ⟨_,⟨lower_cost win.stable pc bound,M⁻¹,4*A*D,by positivity,by positivity,ok,
    by rw [div_eq_inv_mul],rfl⟩,?_⟩
  exact Whirl.relax (lower_cost st pc bound) (by rwa [one_div])

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! Real scales with one polynomial exponent. A finer dyadic scale between the square and cube suffices. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B η A M X D : ℝ}

theorem windows (ratios : Ratios μ)
    (speed : ∃ (C : ℝ) (e : ℕ), 0 < C ∧ ∀ m, Covar.Speeds Γ m (C*((m:ℝ)+1)^e)) :
    ∃ D : ℕ, 0 < D ∧ ∃ M₀ : ℝ, 1024 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ r : ℝ, 0 < r → r ≤ 1/M^D → Whirl.Sharp μ r (r/M) (1/M) := by
  obtain ⟨d,pd,event⟩ := Whirl.gain ratios speed
  obtain ⟨j,ok⟩ := eventually_atTop.mp event
  obtain ⟨a,pa,quarter⟩ := ratios (1/4) (by norm_num)
  refine ⟨3*d,by omega,max 1024 (max (8*a) ((2:ℝ)^j)),le_max_left _ _,?_⟩
  intro M hM r pr hr
  obtain ⟨big,hM⟩ := max_le_iff.mp hM
  have h := (max_le_iff.mp hM).2
  have pm : 2 ≤ M := by linarith
  have one : 1 ≤ M := by linarith
  have nn : 0 < M := by linarith
  have sq : M ≤ M^2 := le_self_pow₀ one (by decide)
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near (one.trans sq) (by norm_num : (1:ℝ)<2)
  have large : j ≤ i+1 := by
    by_contra! lt
    exact (not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (le_of_lt lt))) ((h.trans sq).trans_lt hi')
  have cube : (2:ℝ)^(i+1) ≤ M^3 := by
    rw [pow_succ,pow_succ M 2]
    exact mul_le_mul hi pm (by norm_num) (sq_nonneg _)
  refine interpolate pa quarter big (max_le_iff.mp hM).1 hi'.le (ok _ large r pr ?_)
  rw [pow_mul] at hr
  exact hr.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) cube d))

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! Mix every rounded law with a small part of rounded Haar measure. The product retains an explicit fraction of its old mass. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B η A M X D : ℝ}

variable {I : Type*} [Fintype I] {q p : I → ℝ} {t : ℝ} {k : ℕ}

def blend (t : ℝ) (q p : I → ℝ) (x : I) := (1-t)*q x + t*p x

theorem blend_law (hq : Offer.law q) (hp : Offer.law p) (ht : t ∈ Icc (0:ℝ) 1) :
    Offer.law (blend t q p) := by
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hq.1 i)) (mul_nonneg ht.1 (hp.1 i))
  · simp only [blend,Finset.sum_add_distrib,← Finset.mul_sum,hq.2,hp.2]
    ring

theorem blend_mean (F : I → ℝ) :
    Offer.mean (blend t q p) F = (1-t)*Offer.mean q F + t*Offer.mean p F := by
  simp only [Offer.mean,blend,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem blend_mass {u v : Fin k → I → ℝ} (hu : ∀ i, Offer.law (u i))
    (hv : ∀ i, Offer.law (v i)) (ht : t ∈ Icc (0:ℝ) 1) (w : Fin k → I) :
    (1-t)^k * Offer.product u w ≤ Offer.product (fun i => blend t (u i) (v i)) w := by
  calc
    _ = ∏ i, ((1-t) * u i (w i)) := by simp [Finset.prod_mul_distrib,Offer.product]
    _ ≤ _ := Finset.prod_le_prod
      (fun i _ => mul_nonneg (sub_nonneg.mpr ht.2) ((hu i).1 _))
      (fun i _ => le_add_of_nonneg_right (mul_nonneg ht.1 ((hv i).1 _)))

theorem retained {a : ℝ} (hq : Offer.law q) (hp : Offer.law p)
    (mass : ∀ i, a*q i ≤ p i) (small : a ≤ 1)
    (F : I → ℝ) (lo : ∀ i, 0 ≤ F i) (hi : ∀ i, F i ≤ B) :
    |Offer.mean p F - Offer.mean q F| ≤ (1-a)*B := by
  have pos : 0 ≤ Offer.mean q F :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (lo i)
  have cap : Offer.mean q F ≤ B := by
    calc
      _ ≤ ∑ i, q i * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hq.1 i)
      _ = B := by rw [← Finset.sum_mul,hq.2,one_mul]
  have low : 0 ≤ Offer.mean p F - a*Offer.mean q F := by
    unfold Offer.mean
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => sub_nonneg.mpr ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mass i) (lo i)
  have cost : Offer.mean p F - a*Offer.mean q F ≤ (1-a)*B := by
    calc
      _ = ∑ i, (p i - a*q i) * F i := by
        simp only [Offer.mean,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
      _ ≤ ∑ i, (p i - a*q i) * B := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hi i) (sub_nonneg.mpr (mass i))
      _ = (1-a)*B := by
        rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hq.2,hp.2,mul_one]
  exact abs_sub_le_iff.mpr ⟨by nlinarith, by nlinarith⟩

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! The exact cap five halves survives quantization after an arbitrarily small Haar correction. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B η A M X D : ℝ}

open Port
variable {ν : Measure Γ} [IsProbabilityMeasure ν] {t : ℝ} {k : ℕ}

def bounded (μ : Measure Γ) (r : ℝ) (ν : Measure Γ) : Prop :=
  ∀ y : Γ, (∫ x, double μ r y x ∂ν) ≤ 5/2

theorem rounded (ν : Measure Γ) [IsProbabilityMeasure ν] (pr : 0 < r)
    {T : Set Γ} [Fintype T] {ρ : Γ → T} (meas : Measurable ρ)
    (near : ∀ x : Γ, dist x (ρ x : Γ) < t*weight μ r*r) (y : Γ) :
    broad μ r (masses ρ ν) Subtype.val y ≤ (∫ x, double μ r y x ∂ν) + t := by
  have den := double_density μ r y
  let F : T → ℝ := fun i => double μ r (i : Γ) y
  have ic : Integrable (fun x => F (ρ x)) ν :=
    Integrable.comp_measurable (g:=F) (f:=ρ) Integrable.of_finite meas
  rw [broad,integrate meas ν]
  calc
    _ ≤ ∫ z, double μ r y z + t ∂ν := by
      refine integral_mono ic ((integ ν den.cont).add (integrable_const _)) ?_
      intro z
      change double μ r (ρ z) y ≤ double μ r y z + t
      rw [double_symm μ r _ y, add_comm]
      apply sub_le_iff_le_add.mp
      refine (le_abs_self _).trans ((double_lip μ pr y (ρ z) z).trans ?_)
      rw [div_le_iff₀ (weight_pos μ _), div_le_iff₀ pr, dist_comm]
      exact (near z).le
    _ = _ := by
      rw [integral_add (integ ν den.cont) (integrable_const _),integral_const]
      simp

theorem correct (pr : 0 < r) (ht : t ∈ Icc (0:ℝ) 1)
    {T : Set Γ} [Fintype T] {ρ : Γ → T} (meas : Measurable ρ)
    (near : ∀ x : Γ, dist x (ρ x : Γ) < t*weight μ r*r) (cap : bounded μ r ν) :
    Sieve.Spread μ r (blend t (masses ρ ν) (masses ρ μ)) Subtype.val := by
  refine ⟨blend_law (Port.law meas _) (Port.law meas _) ht,?_⟩
  intro y
  have a := (rounded ν pr meas near y).trans (add_le_add_left (cap y) _)
  have b := rounded μ pr meas near y
  rw [(double_density μ r y).mean] at b
  rw [broad,blend_mean]
  unfold broad at a b
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left b ht.1,ht.1]

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! A uniform estimate on every finite mesh. Its error tends to zero with the Haar weight, independently of the mesh. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B η A M X D : ℝ}

open Port
variable {ν : Measure Γ} [IsProbabilityMeasure ν] {t : ℝ} {k : ℕ}
variable [PreconnectedSpace Γ] {l : ℕ} {ε : ℝ}

theorem finite_bound (sharp : Whirl.Sharp μ r s η) (pe : 0 < ε)
    (small : 2 * (2 * (3/4:ℝ)^l + 8*η) ≤ ε^2) (ps : 0 < s) (many : l+4 ≤ k)
    (ν : Fin k → Measure Γ) [∀ i, IsProbabilityMeasure (ν i)]
    (cap : ∀ i, bounded μ r (ν i)) (ht : t ∈ Icc (0:ℝ) 1)
    {T : Set Γ} [Fintype T] {ρ : Γ → T} (meas : Measurable ρ)
    (near : ∀ x : Γ, dist x (ρ x : Γ) < t*weight μ r*r) (y : Γ) :
    |Offer.mean (Offer.product fun i => masses ρ (ν i))
      (fun w => double μ s y (List.ofFn (fun i => (w i : Γ))).prod) - 1|
      ≤ (1-(1-t)^k) * (1/weight μ s) + ε := by
  have pr := sharp.choose_spec.2.1
  let u := fun i => masses ρ (ν i)
  let v := fun _ : Fin k => masses ρ μ
  let q := fun i => blend t (u i) (v i)
  let F := fun w : Fin k → T => double μ s y (List.ofFn (fun i => (w i : Γ))).prod
  have good (i) : Sieve.Spread μ r (q i) Subtype.val := correct pr ht meas near (cap i)
  have estimate : |Offer.mean (Offer.product q) F - 1| ≤ ε := by
    have h := Whirl.smooth sharp pe small q (fun _ => Subtype.val) Finset.univ
      (by simpa only [Finset.card_univ, Fintype.card_fin] using many)
      (fun i _ => good i) (by simp) y
    simpa only [F,Sieve.broad,Pool.read, double_symm μ s y] using h
  have lawu (i) : Offer.law (u i) := Port.law meas _
  have lawv (i) : Offer.law (v i) := Port.law meas _
  have lawq (i) : Offer.law (q i) := (good i).prob
  have mass := blend_mass lawu lawv ht
  have kept := retained (product_law lawu) (product_law lawq) mass
    (pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1)) F
    (fun w => (double_density μ s y).nn _) (fun w => Port.height ps y _)
  exact (abs_sub_le _ (Offer.mean (Offer.product q) F) 1).trans
    (add_le_add ((abs_sub_comm _ _).le.trans kept) estimate)

end Resolution
end CutOverlaps.Dictionary.MetricCode
end

/-! The same pointwise estimate for arbitrary independent Borel factors, including laws attaining the cap. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Resolution
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B η A M X D : ℝ}

open Port
variable {ν : Measure Γ} [IsProbabilityMeasure ν] {t : ℝ} {k : ℕ}
variable [PreconnectedSpace Γ] {l : ℕ} {ε : ℝ}

theorem continuum (sharp : Whirl.Sharp μ r s η) (pe : 0 < ε)
    (small : 2 * (2 * (3/4:ℝ)^l + 8*η) ≤ ε^2) (ps : 0 < s) (many : l+4 ≤ k)
    (ν : Fin k → Measure Γ) [∀ i, IsProbabilityMeasure (ν i)]
    (cap : ∀ i, bounded μ r (ν i)) (y : Γ) :
    |(∫ x, double μ s y (List.ofFn x).prod ∂Measure.pi ν) - 1| ≤ ε := by
  have pr := sharp.choose_spec.2.1
  have pw := weight_pos μ r
  have limit : Tendsto (fun t : ℝ => (1-(1-t)^k) * (1/weight μ s) + ε) (𝓝[>] 0) (𝓝 ε) := by
    have c : Continuous (fun t : ℝ => (1-(1-t)^k) * (1/weight μ s) + ε) := by fun_prop
    simpa using (c.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  apply ge_of_tendsto limit
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht lt
  change 0 < t at ht
  change t < 1 at lt
  refine close_test (δ:=t*weight μ r*r) (by positivity) ν
    ((double_density μ s y).cont.comp continuous_ordered) ?_
  intro T _ ρ meas near
  exact finite_bound sharp pe small ps many ν cap ⟨ht.le,lt.le⟩ meas near y

end Resolution
end CutOverlaps.Dictionary.MetricCode
end
