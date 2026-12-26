import CutOverlaps.ConformalGridLower

/-! Cover by parent cylinders at the first crossing. We pay for an
intrinsic map at a given level once, even when many spellings realize it. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type u} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

open MeasureTheory hiding cylinder
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {s c u t T : ℝ} {d : ℕ}

namespace Distinct.Source
variable (r : Source Ω f K) (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Spectrum.Axes E d)

omit [FiniteDimensional ℝ E] [Nontrivial E] [Nonempty A] in
theorem observed_le (i : Maps f K n) :
    ρ.real {x | token f K n (firstWord n x) = i} ≤
      stdSimplex.map (token f K n) (prefixLaw ρ n) i := by
  let v := Finset.univ.filter (fun w => token f K n w = i)
  let U := fun w : Word A n => {x | firstWord n x = w}
  have sub : {x | token f K n (firstWord n x) = i} ⊆ ⋃ w ∈ v, U w :=
    fun x hx => mem_iUnion₂.mpr
      ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  rw [marginal]
  exact (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le v U).trans_eq
      (Finset.sum_congr (by ext; simp [v]) fun w _ => (Spectrum.prefix_eq ρ w).symm))

theorem grid_budget (hu : 0 < u) (hs : (r.model (reference ρ h)).S u < s) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ t : ℝ, 0 < t →
      energyGrid e r.compact ρ r.output (order u) t * mesh t^((1-order u)*s) ≤ Z := by
  let M := r.model (reference ρ h)
  have pq : 0 < order u := div_pos hu (by positivity)
  have sq := order_lt hu.le
  have pp : 0 ≤ (1-order u)*s :=
    mul_nonneg (sub_nonneg.mpr sq.le) ((M.S_nonneg hu.le).trans hs.le)
  obtain ⟨C,_,stop⟩ := r.cutoff
  let B := (neighbours e (C*r.radius)).card
  refine ⟨max 1 (B * ∑' n, M.sum u s n),one_pos.trans_le (le_max_left _ _),?_⟩
  intro t ht
  obtain ⟨N,b⟩ := stop t ht
  let I := Σ n : Fin N, ↥(Maps f K n.val)
  let w : K := r.rich.1.to_subtype.some
  let R (z : Tag d) (i : I) := mesh t ≤ sizeOn f K i.2 ∧
    z ∈ neighbourhood e (C*r.radius) (tag e t ((r.entry i.2).val w).val)
  let V (i : I) := {x | token f K i.1.val (firstWord i.1.val x) = i.2}
  let W (i : I) := (M.reports i.1.val i.2)^(order u) * (sizeOn f K i.2)^((1-order u)*s)
  have bound (i : I) : ((labels e r.compact t).filter (fun z => R z i)).card ≤ B :=
    (Finset.card_le_card (fun _ hz => (Finset.mem_filter.mp hz).2.2)).trans
      (near_size e (C*r.radius) (tag e t ((r.entry i.2).val w).val))
  have cover (x) : ∃ i, x ∈ V i ∧ R (tag e t (r.output x)) i := by
    obtain ⟨n,hn,l,v⟩ := b x
    let y := token f K n (firstWord n x)
    refine ⟨⟨⟨n,Finset.mem_range.mp hn⟩,y⟩,rfl,l,nearby e ?_⟩
    exact (r.ball_bound x y rfl w).trans
      ((mul_le_mul_of_nonneg_right v (zero_le_one.trans r.wide)).trans_eq (mul_right_comm _ _ _))
  have nn (i : I) : 0 ≤ W i :=
    mul_nonneg (Real.rpow_nonneg (M.reports_pos _ i.2).le _)
      (Real.rpow_nonneg (M.pos _ i.2).le _)
  have pay (z) (i : I) (a : R z i) : (ρ.real (V i))^order u * mesh t^((1-order u)*s) ≤ W i :=
    mul_le_mul (Real.rpow_le_rpow measureReal_nonneg (observed_le ρ i.2) pq.le)
      (Real.rpow_le_rpow (mesh_pos t).le a.1 pp) (Real.rpow_nonneg (mesh_pos t).le _)
      (Real.rpow_nonneg (M.reports_pos _ i.2).le _)
  refine (charge_cover (labels e r.compact t) ρ _ V R B (by intro i; convert bound i using 1; congr 1; ext; simp) cover pq sq.le _
    (Real.rpow_nonneg (mesh_pos t).le _) W nn pay).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg B)) (le_max_right _ _)
  rw [Fintype.sum_sigma]
  change ∑ n : Fin N, M.sum u s n.val ≤ _
  rw [Fin.sum_univ_eq_sum_range]
  exact (M.summable hu.le hs).sum_le_tsum _ fun _ _ => (M.sum_pos _ _ _).le

end Distinct.Source
end CutOverlaps.Lorentz
end

/-! Full-product masses from the actual spelling marginal. Passing
from the full probabilities to the restricted probabilities needs
no hypothesis on their support. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type u} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

open MobiusOverlaps.Small
open stdSimplex (zero_le sum_eq_one)

section Full
variable (f : A → Lift E) (K : Set E)

def fullWeight (n : ℕ) (π : Law (Word A n)) (X : Ambient E) :=
  ∑ w ∈ Finset.univ.filter (fun w => full f w = X), π w

omit [FiniteDimensional ℝ E] [Nontrivial E] [Nonempty A] in
theorem fullWeight_le (π : Law (Word A n)) (w : Word A n) :
    π w ≤ fullWeight f n π (full f w) :=
  Finset.single_le_sum (fun i _ => zero_le π i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)

omit [FiniteDimensional ℝ E] [Nontrivial E] [Nonempty A] in
theorem mass_exact (π : Law (Word A n)) (i : Maps f K n) :
    massOn f K (fullWeight f n π) i = stdSimplex.map (token f K n) π i := by
  let S := Finset.univ.filter fun w => token f K n w = i
  let T := bucket (full (n := n) f) (cut K ∘ full f) i.val
  have lands (w) (hw : w ∈ S) : full f w ∈ T :=
    mem_bucket.mpr ⟨w,congrArg Subtype.val (Finset.mem_filter.mp hw).2,rfl⟩
  have localWeight (X) (hx : X ∈ T) :
      fullWeight f n π X = ∑ w ∈ S.filter (fun w => full f w = X), π w := by
    obtain ⟨v,hv,rfl⟩ := mem_bucket.mp hx
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun e => ⟨Subtype.ext ((congrArg (cut K) e).trans hv),e⟩,And.right⟩
  rw [marginal]
  refine (Finset.sum_congr rfl localWeight).trans ?_
  rw [Finset.sum_fiberwise_of_maps_to lands]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext
  simp [S]

end Full

namespace Distinct.Source
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable (r : Source Ω f K)

theorem weighted_full (p : Reference A) (cod : codimension K ≤ 2)
    {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    Tendsto (fun n : ℕ => Real.log
      (ambientSum f K (fullWeight f n (p.p n)) n (order u) ((1-order u)*s)) /
        Real.log 2 / n) atTop (𝓝 ((r.model p).pressure u s)) := by
  apply (pressure_iff f r.forward r.rich r.compact cod (fun n => fullWeight f n (p.p n))
    (fun n w => (p.pos n w).trans_le (fullWeight_le f _ w))
    (order_nonneg hu) (order_lt hu).le _ _).mp
  simpa only [intrinsicSum,mass_exact] using r.weighted_pressure p hu s

end Distinct.Source
end CutOverlaps.Lorentz
end

/-! Upper bound for the variational formula, at every large real
resolution, with no spatial dimension formula among the inputs. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type u} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

open MeasureTheory hiding cylinder
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {s c u t T : ℝ} {d : ℕ}

namespace Distinct.Source
variable (r : Source Ω f K) (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Spectrum.Axes E d)

theorem upper_grid (hc : 0 < c) (ht : (r.model (reference ρ h)).B (dimension K) c < T) :
    ∀ᶠ t : ℝ in atTop, spectrum e r.compact ρ r.output (order c) t < T := by
  let k : ℝ := dimension K
  obtain ⟨u,cu,s,hs,price⟩ := (r.model (reference ρ h)).strict_price hc ht
  have hu := hc.trans_le cu
  obtain ⟨B,_,cap⟩ := count_cells e r.compact (r.q.cover_dimension r.ho r.eq r.moves)
  obtain ⟨Z,_,bound⟩ := r.grid_budget ρ h e hu hs
  let a := order u / order c
  let b := 1-order c
  have pa : 0 < a := div_pos (order_pos hu) (order_pos hc)
  have pb : 0 < b := sub_pos.mpr (order_lt hc.le)
  have margin := mul_pos (mul_pos pa pb) (sub_pos.mpr price)
  have lim := (tendsto_const_nhds (x := -(a-1)*bits B-bits Z)).div_atTop
    (tendsto_id (α := ℝ))
  filter_upwards [lim.eventually_lt_const margin,eventually_gt_atTop 0] with t small pt
  have z := compare_logs e r.compact ρ r.output r.output_mem (order_pos hc)
    (order_mono hc.le cu) (order_lt hu.le) (cap t pt) (bound t pt)
  rw [←order_slope hc hu] at z
  rw [Spectrum.spectrum,renyi,div_lt_iff₀ pt,div_lt_iff₀ pb]
  apply lt_of_mul_lt_mul_left _ pa.le
  unfold a b at *
  linarith only [z,(div_lt_iff₀ pt).mp small]

end Distinct.Source
end CutOverlaps.Lorentz
end

/-! Full-product entropy at finite levels. This estimate allows
the stationary spelling marginal to vanish on arbitrary words. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type u} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

open MobiusOverlaps.Small
open stdSimplex (zero_le sum_eq_one)

section Full
variable (f : A → Lift E) (K : Set E)

omit [FiniteDimensional ℝ E] [Nontrivial E] [Nonempty A] in
theorem row_gap {I : Type*} (S : Finset I) (p : I → ℝ) (nn : ∀ i, 0 ≤ p i)
    {a : ℝ} (ha : ∑ i ∈ S, p i = a) {N : ℕ} (pn : 0 < N) (b : S.card ≤ N) :
    a * bits a ≤ ∑ i ∈ S, p i * bits (p i) ∧
    (∑ i ∈ S, p i * bits (p i)) ≤ a * bits a + a * (Real.log N / Real.log 2) := by
  constructor
  · rw [←ha,Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rcases (nn i).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left
      (bits_le h (Finset.single_le_sum (fun j _ => nn j) hi)) h.le
  have pos : (0:ℝ) < N := Nat.cast_pos.mpr pn
  have small : (∑ _i ∈ S, (N:ℝ)⁻¹) ≤ 1 := by
    rw [Finset.sum_const,nsmul_eq_mul,←div_eq_mul_inv,div_le_one pos]
    exact Nat.cast_le.mpr b
  have bound := gibbs_row S (fun i _ => nn i) ha (fun _ _ => (inv_pos.mpr pos).le)
    small (fun _ _ _ => inv_pos.mpr pos)
  have e : bits (N:ℝ)⁻¹ = Real.log N / Real.log 2 := by
    rw [bits,Real.log_inv,neg_neg]
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,ha,e] at bound
  exact (sub_le_iff_le_add'.mp bound)

def fullEntropy (n : ℕ) (π : Law (Word A n)) :=
  ∑ X ∈ Finset.univ.image (full (n := n) f), fullWeight f n π X * bits (fullWeight f n π X)

omit [FiniteDimensional ℝ E] [Nontrivial E] [Nonempty A] in
theorem entropy_gap (π : Law (Word A n)) {N : ℕ} (pn : 0 < N)
    (bound : ∀ y, fibre (K := K) f n y ≤ N) :
    obs π (token f K n) ≤ fullEntropy f n π ∧
    fullEntropy f n π ≤ obs π (token f K n) + Real.log N / Real.log 2 := by
  let p := fullWeight f n π
  let v := stdSimplex.map (token f K n) π
  let S (y : Maps f K n) := bucket (full (n := n) f) ((cut K) ∘ full f) y.val
  have nn (i) : 0 ≤ p i := Finset.sum_nonneg fun w _ => zero_le π _
  have size (y : Maps f K n) : (S y).card ≤ N := by
    have h := bound y.val
    unfold fibre at h
    rw [Set.ncard_eq_toFinset_card _ ((Set.toFinite _).image _)] at h
    exact h
  have g (i : Maps f K n) := row_gap (S i) p nn (mass_exact f K π i) pn (size i)
  unfold fullEntropy
  change (obs π (token f K n) ≤ ∑ X ∈ Finset.univ.image (full (n := n) f), p X * bits (p X)) ∧ _
  rw [←bucket_sum (full (n := n) f) (cut K) (fun X => p X * bits (p X))]
  refine ⟨Finset.sum_le_sum (fun i _ => (g i).1),
    (Finset.sum_le_sum (fun i _ => (g i).2)).trans_eq ?_⟩
  rw [Finset.sum_add_distrib,←Finset.sum_mul,sum_eq_one,one_mul]
  rfl

end Full
end CutOverlaps.Lorentz
end

/-! Actual grid entropy of the one-sided law. Empty cells outside
the compact support carry zero mass and are omitted. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type u} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

open MeasureTheory hiding cylinder
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {s c u t T : ℝ} {d : ℕ}

namespace Distinct.Source
variable (r : Source Ω f K) (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
variable (e : Spectrum.Axes E d)
variable [MeasurableSpace E] [BorelSpace E]
variable (formula : ∀ n : ℕ, 0 < n → BernoulliFormula Ω r.o (Maps f K n))

include formula

theorem spatial (hc : 0 < c) :
    Tendsto (spectrum e r.compact ρ r.output (order c)) atTop
      (𝓝 ((r.model (reference ρ h)).B (dimension K) c)) :=
  tendsto_order.mpr ⟨fun _ => r.lower_grid ρ h e formula hc,fun _ => r.upper_grid ρ h e hc⟩

theorem grid_limit {q : ℝ} (hq : 0 < q) (sq : q < 1) :
    Tendsto (fun t : ℝ =>
      (1-q)⁻¹ * (Real.log (∑ z ∈ labels e r.compact t,
        (ρ.real {x | tag e t (r.output x) = z})^q) / Real.log 2) / t) atTop
      (𝓝 ((r.model (reference ρ h)).B (dimension K) (q/(1-q)))) := by
  have pc := div_pos hq (sub_pos.mpr sq)
  have lim := r.spatial ρ h e formula pc
  have eq : order (q/(1-q)) = q := by
    rw [order,div_eq_iff (by positivity)]
    have nz := (sub_pos.mpr sq).ne'
    field_simp
    ring
  rw [eq] at lim
  exact lim.congr fun t => congrArg (· / t) (renyi_eq e r.compact ρ r.output q t)

end Distinct.Source
end CutOverlaps.Lorentz
end

/-! The normal-factor comparison for every stationary law, not
just for ergodic sources or laws with positive marginals. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type u} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

open MeasureTheory hiding cylinder
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable {s c u t T : ℝ} {d : ℕ}

namespace Distinct.Source
variable (r : Source Ω f K)

open MobiusOverlaps.Small

theorem full_entropy_limit (p : Reference A) (ν : Stat A)
    {N : ℕ → ℕ} (pos : ∀ n, 0 < N n) (slow : Subexp N)
    (bound : ∀ n y, fibre (K := K) f n y ≤ N n) :
    Tendsto (fun n : ℕ => fullEntropy f n (Spectrum.window ν n) / n)
      atTop (𝓝 ((r.model p).R ν)) := by
  let H : ℕ → ℝ := fun n => obs (Spectrum.window ν n) (token f K n)
  let F : ℕ → ℝ := fun n => fullEntropy f n (Spectrum.window ν n)
  apply (same_rate (A := H) (B := F) slow (c := (Real.log 2)⁻¹) ?_).mp
  · exact (r.model p).R_limit ν
  intro n
  rw [inv_mul_eq_div]
  exact entropy_gap f K _ (pos n) (bound n)

theorem full_stationary (p : Reference A) (cod : codimension K ≤ 2) :
    (∀ ν : Stat A, Tendsto (fun n : ℕ => fullEntropy f n (Spectrum.window ν n) / n)
      atTop (𝓝 ((r.model p).R ν))) ∧
    ∀ u : ℝ, 0 ≤ u → ∀ s : ℝ,
      Tendsto (fun n : ℕ => Real.log
        (ambientSum f K (fullWeight f n (p.p n)) n (order u) ((1-order u)*s)) /
          Real.log 2 / n) atTop (𝓝 ((r.model p).pressure u s)) :=
  ⟨fun ν => r.full_entropy_limit p ν (fun _ => by unfold MobiusOverlaps.Small.budget; positivity)
    (subexp_budget _) (fun n y => polynomial_fibre f r.forward r.rich n y cod),
    fun _ hu => r.weighted_full p cod hu⟩

end Distinct.Source
end CutOverlaps.Lorentz
end

/-! Low orders for the actual one-sided reference, including all
real grid scales and all stationary variational competitors. The
Bernoulli dimension theorem enters only for the spatial conclusions. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Lorentz

open Spectrum
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {A : Type u} [Fintype A] [Nonempty A]
variable {K Ω : Set E} {o : E} {f : A → Lift E} {g : A → Option E → Option E}
variable {m n : ℕ}

open MeasureTheory hiding cylinder
open Distinct
variable [MeasurableSpace A] [MeasurableSingletonClass A]
variable [MeasurableSpace E] [BorelSpace E]

/-- One-sided coding by the original maps. The negative coordinates
of the auxiliary two-sided stream are never read. -/
def oneCode (g : A → Option E → Option E) (o : E) (x : ℕ → A) :=
  code g o (Source.stream x)

theorem OpenFamily.low_order (family : OpenFamily Ω g) (ho : o ∈ Ω)
    (moves : ¬ ∃ p : Option E, ∀ i, g i p = p)
    (ρ : Measure (ℕ → A)) [IsProbabilityMeasure ρ] (h : LS ρ)
    {q : ℝ} (hq : 0 < q) (sq : q < 1) :
    let K := attractor g o
    let k : ℝ := dimension K
    let c := q/(1-q)
    ∃ (f : A → Lift E) (r : Source Ω f K),
      (∀ i, ⇑(f i).act = g i) ∧ r.o = o ∧
      let M := r.model (reference ρ h)
      (∀ ν : Stat A, 0 < M.chi ν ∧
        Tendsto (fun n => M.clock (Spectrum.window ν n)) atTop (𝓝 (M.chi ν)) ∧
        Tendsto (fun n => M.d.norm (Spectrum.window ν n)) atTop (𝓝 (M.R ν)) ∧
        Tendsto (fun n => M.divergence (Spectrum.window ν n)) atTop (𝓝 (M.J ν))) ∧
      (∀ u, 0 ≤ u →
        (∀ s : ℝ, Tendsto (fun n : ℕ => Real.log (∑ i : Maps f K n,
          (stdSimplex.map (token f K n) (prefixLaw ρ n) i)^(order u) *
          (sizeOn f K i)^((1-order u)*s)) / Real.log 2 / n)
          atTop (𝓝 (M.pressure u s))) ∧
        StrictAnti (M.pressure u) ∧ (∀ s, M.pressure u s = 0 ↔ s = M.S u) ∧
        IsGreatest (range (fun ν : Stat A => (M.R ν-u*M.J ν)/M.chi ν)) (M.S u)) ∧
      0 ≤ M.S 0 ∧ r.pressure (M.S 0) = 0 ∧
      (∀ᶠ n in atTop, IsGreatest (range (M.bn k c n)) (M.Bₙ k c n)) ∧
      Tendsto (M.Bₙ k c) atTop (𝓝 (M.B k c)) ∧
      IsGreatest (range (fun ν : Stat A =>
        min k (M.R ν / M.chi ν) - c * (M.J ν / M.chi ν))) (M.B k c) ∧
      IsLUB (M.ergodicValues k c) (M.B k c) ∧
      M.B k c = k - c * sSup ((fun u => (k-M.S u) / u) '' Ici c) ∧
      (codimension K ≤ 2 → (∀ ν : Stat A,
        Tendsto (fun n : ℕ => fullEntropy f n (Spectrum.window ν n) / n) atTop (𝓝 (M.R ν))) ∧
        ∀ u : ℝ, 0 ≤ u → ∀ s : ℝ, Tendsto (fun n : ℕ => Real.log
          (ambientSum f K (fullWeight f n (prefixLaw ρ n)) n (order u) ((1-order u)*s)) /
            Real.log 2 / n) atTop (𝓝 (M.pressure u s))) ∧
      ((∀ n : ℕ, 0 < n → BernoulliFormula Ω o (Maps f K n)) →
        Dimensions K (min k (M.S 0)) ∧
        ∀ {d : ℕ} (e : Spectrum.Axes E d), Tendsto (fun t : ℝ =>
          (1-q)⁻¹ * (Real.log (∑ z ∈ labels e r.compact t,
            (ρ.real {x | tag e t (oneCode g o x) = z})^q) / Real.log 2) / t)
          atTop (𝓝 (M.B k c))) := by
  intro K k c
  obtain ⟨f,r,fg,eq⟩ := family.source ho moves
  let p := reference ρ h
  let M := r.model p
  have hc : 0 < c := div_pos hq (sub_pos.mpr sq)
  obtain ⟨limits,pressure,finite,conv,maximal,dual⟩ := r.stationary_spectrum p hc
  have z := M.S_nonneg (le_refl 0)
  have root := (r.zero_order p z).symm.trans (M.weighted_zero le_rfl)
  refine ⟨f,r,fg,eq,limits,fun u hu => ⟨r.weighted_pressure p hu,pressure u hu⟩,
    z,root,finite,conv,maximal,r.ergodic_spectrum p hc.le,dual,r.full_stationary p,?_⟩
  intro formula
  have v : ∀ n : ℕ, 0 < n → BernoulliFormula Ω r.o (Maps f K n) := by rw [eq]; exact formula
  refine ⟨r.dimensions v z root,?_⟩
  intro d e
  have out : oneCode g o = r.output := by
    funext x
    rw [oneCode,code_eq fg,Source.output,eq]
  simpa only [out] using r.grid_limit ρ h e v hq sq

end CutOverlaps.Lorentz
end
