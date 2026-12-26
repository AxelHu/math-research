import CutOverlaps.AtlasCollisions
import CutOverlaps.AtlasProfiles

/-! The actual iterated limit follows from bounds at every fine resolution. Only fine resolutions need to be bounded before taking a limsup. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

def iterated (g : ℕ → ℕ → ℝ) (b : ℝ) : Prop :=
  ∃ a : ℝ, a ≤ b ∧ Tendsto (fun R : ℝ =>
    limsup (fun n : ℕ => g n ⌈R*n⌉₊ / n) atTop) atTop (𝓝 a)

theorem iterated_of_fine {g : ℕ → ℕ → ℝ} {b : ℝ}
    (nn : ∀ n v, 0 ≤ g n v) (anti : ∀ n, Antitone (g n))
    (fine : ∀ τ > 0, ∃ r : ℕ, ∀ᶠ n in atTop, ∀ v : ℕ, r*n ≤ v →
      g n v ≤ (b+τ)*n) : iterated g b := by
  let f := fun (R : ℝ) (n : ℕ) => g n ⌈R*n⌉₊ / n
  have positive (R n) : 0 ≤ f R n := div_nonneg (nn _ _) (Nat.cast_nonneg n)
  have co (R) : IsCoboundedUnder (· ≤ ·) atTop (f R) :=
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (positive R))).isCoboundedUnder_le
  have end' (τ : ℝ) (pt : 0 < τ) :
      ∃ r : ℕ, ∀ R : ℝ, r ≤ R → ∀ᶠ n in atTop, f R n ≤ b+τ := by
    obtain ⟨r,high⟩ := fine τ pt
    refine ⟨r,?_⟩
    intro R high'
    filter_upwards [high,eventually_ge_atTop 1] with n cap pn
    have le : r*n ≤ ⌈R*n⌉₊ := by
      have z := (mul_le_mul_of_nonneg_right high' (Nat.cast_nonneg n)).trans (Nat.le_ceil _)
      exact_mod_cast z
    exact (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr (cap _ le)
  obtain ⟨r,bound⟩ := end' 1 one_pos
  let h := fun R : ℝ => limsup (f (max r R)) atTop
  have finite (R) : IsBoundedUnder (· ≤ ·) atTop (f (max r R)) :=
    isBoundedUnder_of_eventually_le (bound _ (le_max_left _ _))
  have down : Antitone h := by
    intro a b le
    refine limsup_le_limsup ?_ (co _) (finite a)
    filter_upwards with n
    exact div_le_div_of_nonneg_right
      (anti n (Nat.ceil_mono (mul_le_mul_of_nonneg_right (max_le_max le_rfl le)
        (Nat.cast_nonneg n)))) (Nat.cast_nonneg n)
  have low : BddBelow (range h) := by
    refine ⟨0,?_⟩
    rintro _ ⟨R,rfl⟩
    refine le_limsup_of_le (finite R) ?_
    intro c ev
    obtain ⟨n,hn⟩ := ev.exists
    exact (positive _ n).trans hn
  refine ⟨⨅ R, h R,?_,?_⟩
  · apply le_of_forall_pos_le_add
    intro τ pt
    obtain ⟨k,budget⟩ := end' τ pt
    exact (ciInf_le low (k:ℝ)).trans (limsup_le_of_le (co _) (budget _ (le_max_right _ _)))
  exact (tendsto_atTop_ciInf down low).congr'
    ((eventually_ge_atTop (r:ℝ)).mono fun x hx => by
      change limsup (f (max r x)) atTop = limsup (f x) atTop
      rw [max_eq_right hx])

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! The iterated limit bounds of §5.5.1 with or without a revealed translation. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

variable {ε c C E δf δr τ : ℝ} {Z₀ : ℕ → Type}
    {Q : ℕ → Pack A} {label : ∀ n, (Q n).R → Z₀ n}

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem posterior_anti (q : Pack A) (p : Normal F K D I V i r)
    {X : Type} (L : q.R → X) (o : ℂ) : Antitone (fun v => posterior q p L v o) := by
  intro u v uv
  exact entropy_mono _ MeasurableSet.univ _ (((coordinates q p o).scales 0).nested uv)

variable (p : Normal F K D I V i r) (data : Packets Q i ε c C E)
    (df : 0 ≤ δf) (dr : 0 ≤ δr)
    (f : Supplies Q label φ I δf) (rev : Requires Q label φ I δr)

include data df dr f rev

theorem clock_revealed (pt : 0 < τ) :
    ∃ R : ℕ, ∀ᶠ n in atTop, ∀ v : ℕ, R*n ≤ v → ∀ ν : Measure ℂ, IsProbabilityMeasure ν →
      revealed (Q n) p (label n) v ν ≤ (δf+δr+τ)*n := by
  obtain ⟨R,all⟩ := clock_bound p data df dr f rev pt
  refine ⟨R,?_⟩
  filter_upwards [all] with n hn
  exact fun v hv ν _ => (revealed_le _ p _ v ν).trans (hn v hv)

/-- Proposition 5.5.1. The first conclusion uses the unshifted grid.
The second permits every independent translation law, including uniform. -/
theorem clock_posterior :
    iterated (fun n v => posterior (Q n) p (label n) v 0) (δf+δr) ∧
    ∀ ν : ℕ → Measure ℂ, (∀ n, IsProbabilityMeasure (ν n)) →
      iterated (fun n v => revealed (Q n) p (label n) v (ν n)) (δf+δr) := by
  constructor
  · refine iterated_of_fine (fun n v => posterior_nonneg _ p _ v 0)
      (fun n => posterior_anti _ p _ 0) ?_
    intro τ pt
    obtain ⟨R,all⟩ := clock_all p data df dr f rev pt
    exact ⟨R,all.mono fun n hn v hv => hn v hv 0⟩
  intro ν prob
  refine iterated_of_fine ?_ ?_ ?_
  · intro n v
    exact integral_nonneg (fun o => posterior_nonneg (Q n) p (label n) v o)
  · intro n u v uv
    letI := prob n
    exact integral_mono (posterior_integrable _ p _ _ _) (posterior_integrable _ p _ _ _)
      (fun o => posterior_anti (Q n) p (label n) o uv)
  intro τ pt
  obtain ⟨R,all⟩ := clock_revealed p data df dr f rev pt
  exact ⟨R,all.mono fun n hn v hv => hn v hv (ν n) (prob n)⟩

end Sampled
end CutOverlaps.History.Sets.Scan
end

/-! The packet posterior bound with arbitrary auxiliary randomness in the forward report. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
open Disks History.Cylinder
open Frame (mark clock)
namespace Sampled

variable {A : Type} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {q : Pack A} {b : A} {s h N : ℕ}

variable {ε c C E δf δr τ : ℝ} {Z₀ : ℕ → Type}
    {Q : ℕ → Pack A} {label : ∀ n, (Q n).R → Z₀ n}

def RandomSupply (Q : ℕ → Pack A) (label : ∀ n, (Q n).R → Z₀ n)
    (φ : A → ℂ → ℂ) (I : Set ℂ) (δf : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ τ > 0, ∀ᶠ n in atTop,
    ∃ s : Randomized (Q n).ν,
      (∀ a b, s.report a = s.report b → ∀ z ∈ I, dist ((Q n).map φ (s.record a) z)
        ((Q n).map φ (s.record b) z) ≤ tolerance (C*n)) ∧
      s.budget (label n) ≤ (δf+τ)*n

theorem RandomSupply.deterministic (f : RandomSupply Q label φ I δf) :
    Supplies Q label φ I δf := by
  intro C pc τ pt
  filter_upwards [f C pc τ pt] with n hn
  obtain ⟨s,acc,cheap⟩ := hn
  obtain ⟨P,valid,budget⟩ := s.select (label n)
  refine ⟨P,?_,?_⟩
  · intro a b eq z hz
    rcases valid a b eq with rfl | ⟨x,y,rfl,rfl,e⟩
    · rw [dist_self]
      exact (tolerance_pos _).le
    exact acc x y e z hz
  have tr := read_entropy (measurable_pi_apply (0 : ℤ)) (Q n).paths
    (Dictionary.label P) (Dictionary.label (label n))
  have eq : (Q n).paths.map (fun x => x 0) = (Q n).ν :=
    Measure.infinitePi_map_eval (fun _ : ℤ => (Q n).ν) 0
  rw [eq] at tr
  exact tr.le.trans (budget.trans cheap)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Proposition 5.5.1 with general finite random reports. The reverse
assumption need only be invoked for deterministic reports. -/
theorem actual (p : Normal F K D I V i r) (data : Packets Q i ε c C E)
    (df : 0 ≤ δf) (dr : 0 ≤ δr) (f : RandomSupply Q label φ I δf)
    (rev : Requires Q label φ I δr) :
    iterated (fun n v => posterior (Q n) p (label n) v 0) (δf+δr) ∧
    ∀ ν : ℕ → Measure ℂ, (∀ n, IsProbabilityMeasure (ν n)) →
      iterated (fun n v => revealed (Q n) p (label n) v (ν n)) (δf+δr) :=
  clock_posterior p data df dr f.deterministic rev

end Sampled
end CutOverlaps.History.Sets.Scan
end
