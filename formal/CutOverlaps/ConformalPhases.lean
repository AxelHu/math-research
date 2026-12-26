import CutOverlaps.ConformalEntropy
import CutOverlaps.HistoryVarFactor
import CutOverlaps.IidFormula

/-! A law invariant only at the block boundaries and the stationary
law obtained by choosing the phase uniformly. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts MeasureTheory
open scoped Classical ENNReal
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*} [MeasurableSpace A] {m n : ℕ}

structure Aligned (A : Type*) [MeasurableSpace A] (n : ℕ) where
  μ : Measure (Path A)
  [prob : IsProbabilityMeasure μ]
  inv : MeasurePreserving (shift n) μ μ

attribute [instance] Aligned.prob

def align (ν : Stat A) (n : ℕ) : Aligned A n :=
  ⟨ν.μ,ν.moves n⟩

namespace Aligned

variable (p : Aligned A n)

def phases (p : Aligned A n) : Measure (Path A) :=
  (n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, p.μ.map (shift i)

theorem phases_apply {S : Set (Path A)} (hS : MeasurableSet S) :
    p.phases S = (n : ℝ≥0∞)⁻¹ *
      ∑ i ∈ Finset.range n, p.μ (shift i ⁻¹' S) := by
  simp only [phases,Measure.smul_apply,smul_eq_mul,Measure.finset_sum_apply,
    Measure.map_apply (measurable_shift _) hS]

theorem phases_prob (hn : 0 < n) : IsProbabilityMeasure p.phases := by
  refine ⟨?_⟩
  rw [phases_apply p MeasurableSet.univ]
  simp only [preimage_univ,measure_univ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (by simp)

theorem phases_inv : MeasurePreserving (shift 1) p.phases p.phases := by
  refine ⟨measurable_shift 1,?_⟩
  ext S hS
  let F (i : ℕ) := p.μ (shift i ⁻¹' S)
  have last : F n = F 0 := by
    have h := p.inv.measure_preimage hS.nullMeasurableSet
    change p.μ (shift n ⁻¹' S) = _
    exact h.trans (by simp [F])
  have eq (i : ℕ) : shift (A := A) i ⁻¹' (shift 1 ⁻¹' S) = shift (i+1:ℕ) ⁻¹' S := by
    rw [←preimage_comp]
    have a : shift (A := A) 1 ∘ shift i = shift (i+1:ℕ) := by
      funext x t
      change x (t+1+i) = x (t+↑(i+1:ℕ))
      congr 1
      omega
    rw [a]
  rw [Measure.map_apply (measurable_shift _) hS,phases_apply p ((measurable_shift _) hS),
    phases_apply p hS]
  simp only [eq]
  congr 1
  change ∑ i ∈ Finset.range n, F (i+1) = ∑ i ∈ Finset.range n, F i
  cases n with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ (fun i => F (i+1)),Finset.sum_range_succ' F,last]

def stationary (hn : 0 < n) : Stat A :=
  letI := p.phases_prob hn
  ⟨p.phases,p.phases_inv⟩

theorem stationary_real (hn : 0 < n) {S : Set (Path A)} (hS : MeasurableSet S) :
    (p.stationary hn).μ.real S =
      (∑ i ∈ Finset.range n, p.μ.real (shift i ⁻¹' S)) / n := by
  change p.phases.real S = _
  simp only [measureReal_def,phases_apply p hS,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  rw [div_eq_inv_mul]

end Aligned
end CutOverlaps.Lorentz.Spectrum
end

/-! Short cylinders and the phase average. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

def segment (μ : Measure (Path A)) [IsProbabilityMeasure μ] (i n : ℕ) : Law (Word A n) :=
  letI := Measure.isProbabilityMeasure_map (μ := μ) (measurable_block i n).aemeasurable
  atoms (μ.map (block i n))

theorem segment_eq (μ : Measure (Path A)) [IsProbabilityMeasure μ] (i : ℕ) (w : Word A n) :
    segment μ i n w = μ.real (cylinder i w) :=
  map_measureReal_apply (μ := μ) (measurable_block i n) (measurableSet_singleton w)

theorem segment_mean (μ : Measure (Path A)) [IsProbabilityMeasure μ] (i n : ℕ)
    (F : Word A n → ℝ) :
    mean (segment μ i n) F = ∫ w, F (block i n w) ∂μ := by
  rw [segment,atoms_mean]
  exact integral_map (measurable_block _ _).aemeasurable
    (measurable_of_finite F).aestronglyMeasurable

theorem segment_inside (μ : Measure (Path A)) [IsProbabilityMeasure μ] (i : ℕ)
    {F : Word A n → Word A m} (e : ∀ x, F (block 0 n x) = block i m x) :
    map F (segment μ 0 n) = segment μ i m := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (measurable_block 0 n).aemeasurable
  rw [segment,←atoms_map]
  have h : (μ.map (block 0 n)).map F = μ.map (block i m) := by
    rw [Measure.map_map (measurable_of_finite F) (measurable_block _ _),
      show F ∘ block 0 n = block i m from funext e]
  ext w
  exact congrArg (fun μ : Measure (Word A m) => μ.real {w}) h

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem shifted (i j m : ℕ) (x : Path A) :
    block i m (shift j x) = block (i+j) m x := by
  funext t
  change x (i+t.val+(j:ℤ)) = x (↑(i+j:ℕ)+t.val)
  congr 1
  omega

theorem segment_shift (μ : Measure (Path A)) [IsProbabilityMeasure μ] (j : ℕ)
    (h : MeasurePreserving (shift j) μ μ) (i m : ℕ) :
    segment μ (i+j) m = segment μ i m := by
  ext w
  have e : cylinder (i+j) w = shift j ⁻¹' cylinder i w := by
    ext x
    exact iff_of_eq (congrArg (· = w) (shifted i j m x).symm)
  rw [segment_eq,segment_eq,e,measureReal_def,measureReal_def,
    h.measure_preimage (cylinder_measurable _ _).nullMeasurableSet]

theorem segment_stationary (ν : Stat A) (i m : ℕ) :
    segment ν.μ i m = window ν m := by
  simpa only [zero_add] using segment_shift ν.μ i (ν.moves i) 0 m

namespace Aligned

variable (p : Aligned A n)

theorem segment_period (m : ℕ) :
    Function.Periodic (fun i : ℕ => segment p.μ i m) n :=
  fun i => segment_shift p.μ n p.inv i m

theorem marginal_phase (hn : 0 < n) (w : Word A m) :
    window (p.stationary hn) m w = (∑ i ∈ Finset.range n, segment p.μ i m w) / n := by
  rw [window_eq,p.stationary_real hn (cylinder_measurable _ _)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : shift i ⁻¹' cylinder 0 w = cylinder i w := by
    ext x
    exact iff_of_eq (congrArg (· = w) (by simpa using shifted 0 i m x))
  rw [eq,segment_eq]

theorem mean_phase (hn : 0 < n) (F : Word A m → ℝ) :
    mean (window (p.stationary hn) m) F =
      (∑ i ∈ Finset.range n, mean (segment p.μ i m) F) / n := by
  simp only [mean,marginal_phase p hn,div_mul_eq_mul_div,Finset.sum_mul,←Finset.sum_div]
  rw [Finset.sum_comm]

end Aligned
end CutOverlaps.Lorentz.Spectrum
end

/-! A law on finite spellings gives an aligned periodic extension.
No positivity or independence is required. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

variable [MeasurableSpace I] [MeasurableSingletonClass I]

def realize (p : Law I) := Line.Iid.law (p : I → ℝ)

omit [MeasurableSingletonClass I] in
instance realize_prob (p : Law I) : IsProbabilityMeasure (realize p) := by
  constructor
  rw [realize,Line.Iid.law,Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => zero_le p i),sum_eq_one,ENNReal.ofReal_one]

theorem realize_eq (p : Law I) : atoms (realize p) = p := by
  ext a
  change (realize p).real {a} = _
  rw [measureReal_def,realize,Line.Iid.law,Measure.finset_sum_apply,Finset.sum_eq_single a]
  · simp [Measure.smul_apply,ENNReal.toReal_ofReal (zero_le p a)]
  · intro b _ h
    simp [Measure.smul_apply,h]
  simp

def repeatPath (hn : 0 < n) (w : Word A n) (i : ℤ) :=
  w ⟨(i%n).toNat,by
    have h := Int.emod_lt_of_pos i (Nat.cast_pos.mpr hn)
    omega⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem repeatPath_block (hn : 0 < n) (w : Word A n) :
    block 0 n (repeatPath hn w) = w := by
  funext i
  simp only [block,repeatPath,Nat.cast_zero,zero_add]
  congr 1
  exact Fin.ext (by simp [Int.emod_eq_of_lt (Nat.cast_nonneg i.val) (Nat.cast_lt.mpr i.isLt)])

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem repeatPath_shift (hn : 0 < n) (w : Word A n) :
    shift n (repeatPath hn w) = repeatPath hn w := by
  funext i
  simp only [shift,repeatPath,Int.add_emod_right]

def periodic (hn : 0 < n) (p : Law (Word A n)) : Aligned A n :=
  let μ := (realize p).map (repeatPath hn)
  letI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  ⟨μ,measurable_shift _,by
    unfold μ
    rw [Measure.map_map (measurable_shift _) (measurable_of_finite _),
      show shift n ∘ repeatPath (A := A) hn = repeatPath hn from funext (repeatPath_shift hn)]⟩

theorem periodic_start (hn : 0 < n) (p : Law (Word A n)) :
    segment (periodic hn p).μ 0 n = p := by
  ext w
  rw [segment_eq]
  have e : repeatPath hn ⁻¹' cylinder 0 w = {w} := by
    ext u
    change block 0 n (repeatPath hn u) = w ↔ u = w
    rw [repeatPath_block]
  change ((realize p).map (repeatPath hn)).real _ = _
  rw [map_measureReal_apply (measurable_of_finite _) (cylinder_measurable _ _),e]
  exact congrArg (fun q : Law (Word A n) => q w) (realize_eq p)

end CutOverlaps.Lorentz.Spectrum
end

/-! A report whose value on a concatenation is determined by its
two parts. Both spellings and exact restrictions are reports. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

def left (m n : ℕ) (w : Word A (m+n)) : Word A m := fun i => w (Fin.castAdd n i)
def right (m n : ℕ) (w : Word A (m+n)) : Word A n := fun i => w (Fin.natAdd m i)

structure Reading (A : Type*) where
  Out : ℕ → Type*
  [family : ∀ j, Fintype (Out j)]
  read : ∀ j, Word A j → Out j
  join : ∀ {m n} (w v : Word A (m+n)), read m (left m n w) = read m (left m n v) →
    read n (right m n w) = read n (right m n v) → read (m+n) w = read (m+n) v

attribute [instance] Reading.family

def spelling (A : Type*) [Fintype A] : Reading A where
  Out := Word A
  read _ := id
  join := by
    intro m n w v h₁ h₂
    funext i
    exact Fin.addCases (motive := fun i => w i = v i)
      (fun j => congrFun h₁ j) (fun j => congrFun h₂ j) i

theorem subword (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    {F : Word A n → Word A m} {i j : ℕ} (e : ∀ x, F (block i n x) = block j m x) :
    map F (segment μ i n) = segment μ j m := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (measurable_block i n).aemeasurable
  rw [segment,←atoms_map]
  have h : (μ.map (block i n)).map F = μ.map (block j m) := by
    rw [Measure.map_map (measurable_of_finite F) (measurable_block _ _),
      show F ∘ block i n = block j m from funext e]
  ext w
  exact congrArg (fun μ : Measure (Word A m) => μ.real {w}) h

theorem segment_left (μ : Measure (Path A)) [IsProbabilityMeasure μ] (i m n : ℕ) :
    map (left m n) (segment μ i (m+n)) = segment μ i m := by
  exact subword μ (fun _ => rfl)

theorem segment_right (μ : Measure (Path A)) [IsProbabilityMeasure μ] (i m n : ℕ) :
    map (right m n) (segment μ i (m+n)) = segment μ (i+m) n := by
  refine subword μ ?_
  intro x
  funext t
  simp [block,right,add_assoc]

namespace Reading
variable (d : Reading A)

def cost (μ : Measure (Path A)) [IsProbabilityMeasure μ] (i n : ℕ) :=
  obs (segment μ i n) (d.read n)

theorem subadd (μ : Measure (Path A)) [IsProbabilityMeasure μ] (i m n : ℕ) :
    d.cost μ i (m+n) ≤ d.cost μ i m + d.cost μ (i+m) n := by
  have h := obs_pair (segment μ i (m+n)) (d.read (m+n)) (d.read m ∘ left m n)
    (d.read n ∘ right m n) (fun u v => d.join u v)
  unfold cost obs
  rw [←segment_left μ i m n,←segment_right μ i m n,
    stdSimplex.map_comp_apply,stdSimplex.map_comp_apply]
  exact h

theorem nonneg (μ : Measure (Path A)) [IsProbabilityMeasure μ] (i m : ℕ) :
    0 ≤ d.cost μ i m := H_nonneg _

def tariff (A : Type*) [Fintype A] : ℝ := -bits (Fintype.card A)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem ceiling [Nonempty A] (p : Law (Word A m)) :
    obs p (d.read m) ≤ m * tariff A := by
  have h : obs p (d.read m) ≤ H p := by
    simpa only [obs,stdSimplex.map_id_apply] using
      obs_le p (d.read m) id (fun i j (e : i = j) => congrArg _ e)
  refine (h.trans (H_max p)).trans_eq ?_
  simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,tariff,bits,Real.log_pow]
  ring

def raw (ν : Stat A) (m : ℕ) := obs (window ν m) (d.read m)

theorem subadditive (ν : Stat A) : Subadditive (d.raw ν) := by
  intro m n
  simpa only [raw,cost,segment_stationary] using d.subadd ν.μ 0 m n

theorem bounded (ν : Stat A) : BddBelow (range fun n : ℕ => d.raw ν n / n) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (H_nonneg _) (Nat.cast_nonneg _)

def rate (ν : Stat A) := (d.subadditive ν).lim

theorem tends (ν : Stat A) :
    Tendsto (fun n : ℕ => d.raw ν n / n) atTop (𝓝 (d.rate ν)) :=
  (d.subadditive ν).tendsto_lim (d.bounded ν)

theorem below (ν : Stat A) (hn : 0 < n) : d.rate ν ≤ d.raw ν n / n :=
  (d.subadditive ν).lim_le_div (d.bounded ν) hn.ne'

theorem rate_nn (ν : Stat A) : 0 ≤ d.rate ν :=
  ge_of_tendsto' (d.tends ν) fun _ => div_nonneg (H_nonneg _) (Nat.cast_nonneg _)

end Reading
end CutOverlaps.Lorentz.Spectrum
end

/-! Uniform block comparison for charges, normalised per letter.
The LS reference condition is precisely the iterated eventual
bound, with an arbitrary positive slack. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

abbrev Charge (A : Type*) := (n : ℕ) → Word A n → ℝ

def Good (F : Charge A) (m : ℕ) (ε : ℝ) :=
  ∀ᶠ j : ℕ in atTop, ∀ x : Path A,
    |F (j*m) (block 0 (j*m) x) - avg j (fun i => F m (block (i*m) m x))| ≤ ε

def Regular (F : Charge A) := ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, Good F m ε

def value (F : Charge A) (ν : Stat A) (m : ℕ) : ℝ := mean (window ν m) (F m)

variable {F : Charge A} {ε : ℝ}

theorem integrable_block (μ : Measure (Path A)) [IsProbabilityMeasure μ]
    (i : ℕ) (g : Word A m → ℝ) : Integrable (fun x => g (block i m x)) μ := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (measurable_block i m).aemeasurable
  exact (Integrable.of_finite (f := g) (μ := μ.map (block i m))).comp_measurable
    (measurable_block _ _)

theorem Good.bound (a : Good F m ε) (μ : Measure (Path A)) [IsProbabilityMeasure μ] :
    ∀ᶠ j : ℕ in atTop, |Spectrum.mean (segment μ 0 (j*m)) (F (j*m)) -
      avg j (fun i => Spectrum.mean (segment μ (i*m) m) (F m))| ≤ ε := by
  filter_upwards [a] with j h
  let g (i : ℕ) (x : Path A) := F m (block (i*m) m x)
  have ig (i : ℕ) : Integrable (g i) μ := integrable_block μ _ _
  have hg := (integrable_finset_sum (Finset.range j) fun i _ => ig i).div_const (j:ℝ)
  have hf := integrable_block μ 0 (F (j*m))
  have b := integral_mono (hf.sub hg).abs (integrable_const ε) h
  have c := (abs_integral_le_integral_abs (μ := μ)).trans b
  simp only [Pi.sub_apply] at c
  rw [integral_sub hf hg,integral_div,integral_finset_sum _ (fun i _ => ig i),
    integral_const,probReal_univ,one_smul] at c
  simpa only [segment_mean,avg,g] using c

theorem Good.stationary (a : Good F m ε) (ν : Stat A) :
    ∀ᶠ j : ℕ in atTop, |value F ν (j*m) - value F ν m| ≤ ε := by
  filter_upwards [a.bound ν.μ,eventually_gt_atTop 0] with j h hj
  simpa only [value,segment_stationary,avg_const hj] using h

theorem Good.aligned (a : Good F n ε) (p : Aligned A n) :
    ∀ᶠ j : ℕ in atTop, |mean (segment p.μ 0 (j*n)) (F (j*n)) -
      mean (segment p.μ 0 n) (F n)| ≤ ε := by
  filter_upwards [a.bound p.μ,eventually_gt_atTop 0] with j h hj
  have per (i : ℕ) : segment p.μ (i*n) n = segment p.μ 0 n :=
    (p.segment_period n).nat_mul_eq i
  simpa only [per,avg_const hj] using h

end CutOverlaps.Lorentz.Spectrum
end

/-! The IID word law in finite-simplex coordinates, with arbitrary
finite observations of the individual letters. -/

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

variable (p : Law I)

theorem realized (i : I) : (realize p).real {i} = p i :=
  congrArg (fun q : Law I => q i) (realize_eq p)

theorem atoms_inj {μ ν : Measure I} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : atoms μ = atoms ν) : μ = ν := by
  apply Measure.ext_of_singleton
  intro i
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (congrArg (fun q : Law I => q i) e)

theorem realized_map (X : I → J) :
    MeasurePreserving X (realize p) (realize (map X p)) := by
  have h := measurable_of_finite X
  haveI := Measure.isProbabilityMeasure_map (μ := realize p) h.aemeasurable
  refine ⟨h,atoms_inj ?_⟩
  rw [atoms_map,realize_eq,realize_eq]

abbrev iid (p : Law I) := History.Sets.Variation.iid (realize p)

theorem iid_map (X : I → J) :
    MeasurePreserving (fun w : Path I => X ∘ w) (iid p).μ (iid (map X p)).μ :=
  History.Sets.Variation.paths_map (realized_map p X)

theorem iid_word_map (X : I → J) (n : ℕ) :
    map (fun w : Word I n => X ∘ w) (window (iid p) n) = window (iid (map X p)) n := by
  have f := iid_map p X
  haveI := Measure.isProbabilityMeasure_map (μ := (iid p).μ)
    (measurable_block 0 n).aemeasurable
  rw [window,←atoms_map]
  have e : (((iid p).μ.map (block 0 n)).map (fun w => X ∘ w)) =
      (iid (map X p)).μ.map (block 0 n) := by
    rw [Measure.map_map (measurable_of_finite _) (measurable_block _ _),←f.map_eq,
      Measure.map_map (measurable_block _ _) f.measurable]
    rfl
  ext y
  exact congrArg (fun μ : Measure (Word J n) => μ.real {y}) e

theorem iid_weight (w : Word I n) :
    window (iid p) n w = ∏ i, p (w i) := by
  rw [window_eq]
  change (Line.independent (realize p)).real _ = _
  simp only [Line.Iid.probability,Line.Iid.weight,realized]

theorem iid_letter (i : Fin n) :
    map (fun w : Word I n => w i) (window (iid p) n) = p := by
  haveI := Measure.isProbabilityMeasure_map (μ := (iid p).μ)
    (measurable_block 0 n).aemeasurable
  rw [window,←atoms_map]
  have e : (((iid p).μ.map (block 0 n)).map (fun w => w i)) = realize p := by
    rw [Measure.map_map (measurable_of_finite _) (measurable_block _ _)]
    exact Measure.infinitePi_map_eval (fun _ : ℤ => realize p) (0+i.val)
  ext y
  exact (congrArg (fun μ : Measure I => μ.real {y}) e).trans (realized p y)

theorem iid_sum (F : I → ℝ) (n : ℕ) :
    mean (window (iid p) n) (fun w => ∑ i, F (w i)) = n * mean p F := by
  have each (i : Fin n) : mean (window (iid p) n) (fun w => F (w i)) = mean p F := by
    rw [←mean_map _ (fun w : Word I n => w i) F,iid_letter]
  rw [mean_sum (window (iid p) n) Finset.univ (fun (i : Fin n) (w : Word I n) => F (w i))]
  simp only [each,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem iid_entropy (pos : ∀ i, 0 < p i) (n : ℕ) :
    H (window (iid p) n) = n * H p := by
  have e (w : Word I n) : bits (window (iid p) n w) = ∑ i, bits (p (w i)) := by
    rw [iid_weight,bits,Real.log_prod (fun i _ => (pos _).ne'),←Finset.sum_neg_distrib,
      Finset.sum_div]
    rfl
  simp only [H,e]
  exact iid_sum p (fun i => bits (p i)) n

end CutOverlaps.Lorentz.Spectrum
end

/-! The complete starting positions of the m-block reports are
counted once. At each offset fewer than 3m letters remain. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

theorem Aligned.support (p : Aligned A n) (hn : 0 < n) {i : ℕ}
    (hi : i ∈ Finset.range n) (m : ℕ) :
    Supported (segment p.μ i m) (window (p.stationary hn) m) := by
  intro w hw
  rw [p.marginal_phase hn]
  exact div_pos (hw.trans_le (Finset.single_le_sum
    (f := fun i => segment p.μ i m w) (fun _ _ => zero_le _ _) hi)) (Nat.cast_pos.mpr hn)

namespace Reading
variable (d : Reading A)

theorem averaged (p : Aligned A n) (hn : 0 < n) (m : ℕ) :
    ∑ i ∈ Finset.range n, d.cost p.μ i m ≤ n * d.raw (p.stationary hn) m := by
  let q := window (p.stationary hn) m
  let t := map (d.read m) q
  let F (w : Word A m) := bits (t (d.read m w))
  have eq : d.raw (p.stationary hn) m = mean q F := obs_eq q _
  rw [eq,p.mean_phase hn,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne']
  apply Finset.sum_le_sum
  intro i hi
  have a := predict (map (d.read m) (segment p.μ i m)) t (zero_le t)
    (sum_eq_one t).le ((p.support hn hi m).proj (d.read m))
  rw [mean_map] at a
  exact a

variable [Nonempty A] (μ : Measure (Path A)) [IsProbabilityMeasure μ]

theorem zero (i : ℕ) : d.cost μ i 0 = 0 :=
  le_antisymm ((d.ceiling (segment μ i 0)).trans_eq (by simp)) (d.nonneg μ _ _)

theorem grouped (i k m : ℕ) :
    d.cost μ i (k*m) ≤ ∑ j ∈ Finset.range k, d.cost μ (j*m+i) m := by
  induction k with
  | zero => simp [zero]
  | succ k ih =>
    rw [Nat.succ_mul,Finset.sum_range_succ]
    exact (d.subadd μ i (k*m) m).trans (add_le_add ih (by rw [add_comm i]))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem tariff_nn : 0 ≤ tariff A := by
  have a : 1 ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [tariff,bits,neg_div,neg_neg]
  exact div_nonneg (Real.log_nonneg a) log_two_pos.le

theorem incomplete {i k : ℕ} (hi : i < m) (h : k*m+m ≤ n) (h' : n ≤ k*m+2*m) :
    d.cost μ 0 n ≤ (∑ j ∈ Finset.range k, d.cost μ (j*m+i) m) + 3*m*tariff A := by
  let l := n - (i+k*m)
  have e : n = i + (k*m+l) := by unfold l; omega
  have r : (i:ℝ)+l ≤ 3*m := by exact_mod_cast (show i+l ≤ 3*m by unfold l; omega)
  have head : d.cost μ 0 i ≤ i * tariff A := d.ceiling _
  have tail : d.cost μ (i+k*m) l ≤ l * tariff A := d.ceiling _
  rw [e]
  have mid := d.subadd μ i (k*m) l
  have first := d.subadd μ 0 i (k*m+l)
  rw [zero_add] at first
  linarith only [first,mid,d.grouped μ i k m,head,tail,
    mul_le_mul_of_nonneg_right r (tariff_nn (A := A))]

theorem overhang (hm : 0 < m) (large : m ≤ n) :
    m * d.cost μ 0 n ≤
      (∑ i ∈ Finset.range n, d.cost μ i m) + m * (3*m*tariff A) := by
  let k := n / m - 1
  have q : n / m = k+1 := by
    have := Nat.div_pos large hm
    unfold k
    omega
  have len := Nat.mod_add_div n m
  rw [q,Nat.mul_succ,mul_comm m k] at len
  have rem := Nat.mod_lt n hm
  have h : k*m+m ≤ n := by omega
  have h' : n ≤ k*m+2*m := by omega
  have t := Finset.sum_le_sum (s := Finset.range m)
    (fun i hi => d.incomplete μ (Finset.mem_range.mp hi) h h')
  rw [Finset.sum_add_distrib,Finset.sum_comm,
    ←blocks (fun i => d.cost μ i m),Finset.sum_const,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,nsmul_eq_mul] at t
  exact t.trans (add_le_add_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show k*m ≤ n by omega))
      (fun i _ _ => d.nonneg μ i m)) _)

end Reading
end CutOverlaps.Lorentz.Spectrum
end

/-! Per-letter cost on invariant laws. The common-length argument
uses only complete blocks. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

variable {F : Charge A} {ε δ : ℝ}

def charge (F : Charge A) (ν : Stat A) := limUnder atTop (value F ν)

theorem high (hn : 0 < n) : Tendsto (fun i : ℕ => i*n) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hn) tendsto_id

theorem compare_blocks (hn : 0 < n) (hm : 0 < m) {a b : ℝ} (g : ℕ → ℝ)
    (l : ∀ᶠ j in atTop, |g (j*n)-a| ≤ ε)
    (r : ∀ᶠ j in atTop, |g (j*m)-b| ≤ δ) :
    |a-b| ≤ ε+δ := by
  obtain ⟨k,h₁,h₂⟩ := ((high hm).eventually l |>.and ((high hn).eventually r)).exists
  rw [mul_assoc,mul_comm m n,←mul_assoc] at h₁
  rw [abs_sub_comm] at h₁
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

theorem Good.near (a : Good F n ε) (b : Good F m δ)
    (hn : 0 < n) (hm : 0 < m) (ν : Stat A) :
    |value F ν n - value F ν m| ≤ ε + δ :=
  compare_blocks hn hm _ (a.stationary ν) (b.stationary ν)

theorem Regular.tends (r : Regular F) (ν : Stat A) :
    Tendsto (value F ν) atTop (𝓝 (charge F ν)) := by
  have h : CauchySeq (value F ν) := by
    apply Metric.cauchySeq_iff'.mpr
    intro δ hd
    obtain ⟨k,hk⟩ := eventually_atTop.1 ((r (δ/3) (by positivity)).and (eventually_gt_atTop 0))
    refine ⟨k,fun i hi => ?_⟩
    rw [Real.dist_eq]
    exact ((hk i hi).1.near (hk k le_rfl).1 (hk i hi).2 (hk k le_rfl).2 ν).trans_lt
      (by linarith)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete h
  rwa [charge,hv.limUnder_eq]

theorem Regular.uniform (r : Regular F) (h : Good F n ε) (hn : 0 < n) (ν : Stat A) :
    |value F ν n - charge F ν| ≤ ε := by
  apply le_of_forall_pos_le_add
  intro δ hd
  exact le_of_tendsto ((tendsto_const_nhds.sub (r.tends ν)).abs)
    (by filter_upwards [r δ hd,eventually_gt_atTop 0] with m b hm using h.near b hn hm ν)

theorem Regular.continuous (r : Regular F) {ν : ℕ → Stat A} {μ : Stat A}
    (h : Windows ν μ) :
    Tendsto (fun i => charge F (ν i)) atTop (𝓝 (charge F μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  obtain ⟨m,b,hm⟩ := ((r (δ/3) (by positivity)).and (eventually_gt_atTop 0)).exists
  have lim : Tendsto (fun i => value F (ν i) m) atTop (𝓝 (value F μ m)) :=
    ((continuous_mean (F m)).tendsto _).comp (h m)
  filter_upwards [Metric.tendsto_nhds.mp lim (δ/3) (by positivity)] with i hi
  rw [Real.dist_eq] at hi ⊢
  have x := abs_le.mp (r.uniform b hm (ν i))
  have y := abs_le.mp (r.uniform b hm μ)
  exact abs_lt.mpr (by constructor <;> linarith [abs_lt.mp hi])

end CutOverlaps.Lorentz.Spectrum
end

/-! Block error in unnormalised units. A uniformly bounded
concatenation defect implies the reference condition. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {A : Type*}

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable {m n : ℕ}

def per (f : Charge A) : Charge A := fun n w => f n w / n

def discrepancy (f : Charge A) (m j : ℕ) (x : Path A) :=
  f (j*m) (block 0 (j*m) x) - ∑ i ∈ Finset.range j, f m (block (i*m) m x)

theorem difference (f : Charge A) (m j : ℕ) (x : Path A) :
    per f (j*m) (block 0 (j*m) x) -
      avg j (fun i => per f m (block (i*m) m x)) = discrepancy f m j x / (j*m:ℕ) := by
  rw [per,avg,discrepancy,sub_div]
  simp only [per,←Finset.sum_div,div_div, Nat.cast_mul]
  ring

def Condition (f : Charge A) := ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
  ∀ᶠ j : ℕ in atTop, ∀ x : Path A, |discrepancy f m j x| ≤ ε * (j*m:ℕ)

theorem condition_iff (f : Charge A) : Condition f ↔ Regular (per f) := by
  have e (ε : ℝ) (m j : ℕ) (hm : 0 < m) (hj : 0 < j) (x : Path A) :
      |discrepancy f m j x| ≤ ε * (j*m:ℕ) ↔
      |per f (j*m) (block 0 (j*m) x) - avg j (fun i => per f m (block (i*m) m x))| ≤ ε := by
    rw [difference,abs_div,abs_of_nonneg (Nat.cast_nonneg (j*m) : (0:ℝ) ≤ ↑(j*m:ℕ)),
      div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hj hm))]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε,eventually_gt_atTop 0] with m a hm
    unfold Good
    filter_upwards [a,eventually_gt_atTop 0] with j b hj
    exact fun x => (e ε m j hm hj x).mp (b x)
  intro h ε hε
  filter_upwards [h ε hε,eventually_gt_atTop 0] with m a hm
  unfold Good at a
  filter_upwards [a,eventually_gt_atTop 0] with j b hj
  exact fun x => (e ε m j hm hj x).mpr (b x)

def Almost (f : Charge A) (C : ℝ) :=
  ∀ m n, ∀ x : Path A, |f (m+n) (block 0 (m+n) x) -
    f m (block 0 m x) - f n (block m n x)| ≤ C

variable {f : Charge A} {C : ℝ}

theorem Almost.sum (a : Almost f C) (hc : 0 ≤ C) (m j : ℕ) (hj : 0 < j) (x : Path A) :
    |discrepancy f m j x| ≤ j*C := by
  induction j, hj using Nat.le_induction with
  | base =>
    change |discrepancy f m 1 x| ≤ (1:ℕ)*C
    have e := congrArg (fun n => f n (block 0 n x)) (one_mul m)
    dsimp at e
    simpa only [discrepancy,e,Finset.sum_range_one,zero_mul,sub_self,abs_zero,Nat.cast_one,one_mul] using hc
  | succ j _ ih =>
    have e := a (j*m) m x
    unfold discrepancy at *
    rw [Nat.succ_mul,Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (show |f (j*m+m) (block 0 (j*m+m) x) -
        ((∑ i ∈ Finset.range j, f m (block (i*m) m x)) + f m (block (j*m) m x))| ≤
        j*C+C from by
          rw [show f (j*m+m) (block 0 (j*m+m) x) -
              ((∑ i ∈ Finset.range j, f m (block (i*m) m x)) + f m (block (j*m) m x)) =
              (f (j*m) (block 0 (j*m) x) - ∑ i ∈ Finset.range j, f m (block (i*m) m x)) +
              (f (j*m+m) (block 0 (j*m+m) x) - f (j*m) (block 0 (j*m) x) -
                f m (block (j*m) m x)) by ring]
          exact (abs_add_le _ _).trans (add_le_add ih e))

theorem Almost.regular (a : Almost f C) (hc : 0 ≤ C) : Regular (per f) := by
  rw [←condition_iff]
  intro ε pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C/ε))]
    with m large
  filter_upwards [eventually_gt_atTop 0] with j hj
  intro x
  apply (a.sum hc m j hj x).trans
  have b := (div_le_iff₀ pos).mp large
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg j)).trans_eq (by ring)

end CutOverlaps.Lorentz.Spectrum
end

/-! The LS offset estimate, including the case of an arbitrary finite
spelling law extended by periodic concatenation. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

variable {F : Charge A} {ε δ : ℝ}

theorem Good.coprime (a : Good F n ε) (b : Good F m δ)
    (hn : 0 < n) (hm : 0 < m) (cop : n.Coprime m) (p : Aligned A n) :
    |mean (segment p.μ 0 n) (F n) - value F (p.stationary hn) m| ≤ ε + δ := by
  obtain ⟨k,h₁,h₂,hk⟩ := (((high hm).eventually (a.aligned p)).and
    (((high hn).eventually (b.bound p.μ)).and (eventually_gt_atTop 0))).exists
  have per : Function.Periodic (fun i => mean (segment p.μ i m) (F m)) n :=
    fun i => congrArg (fun q => mean q (F m)) (p.segment_period m i)
  have e := avg_cycles per hn cop hk
  rw [show k*n*m = k*m*n by ring,e] at h₂
  rw [value,p.mean_phase hn]
  rw [abs_sub_comm] at h₁
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

theorem Regular.offset (r : Regular F) (a : Good F n ε) (hn : 0 < n)
    (p : Aligned A n) :
    |mean (segment p.μ 0 n) (F n) - charge F (p.stationary hn)| ≤ ε := by
  apply le_of_forall_pos_le_add
  intro δ hd
  have large : Tendsto (fun i : ℕ => i*n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) (high hn)
  obtain ⟨i,b⟩ := (large.eventually (r (δ/2) (by positivity))).exists
  have cop : n.Coprime (i*n+1) := (Nat.coprime_mul_right_add_right _ _ _).mpr
    (Nat.coprime_one_right n)
  have h := a.coprime b hn (Nat.succ_pos _) cop p
  have l := r.uniform b (Nat.succ_pos _) (p.stationary hn)
  exact (abs_sub_le _ _ _).trans ((add_le_add h l).trans_eq (by ring))

theorem Regular.periodic (r : Regular F) (a : Good F n ε) (hn : 0 < n)
    (p : Law (Word A n)) :
    |mean p (F n) - charge F ((Spectrum.periodic hn p).stationary hn)| ≤ ε := by
  simpa only [periodic_start] using r.offset a hn (Spectrum.periodic hn p)

theorem Regular.track (r : Regular F) {N : ℕ → ℕ} (big : Tendsto N atTop atTop)
    (hn : ∀ j, 0 < N j) (p : ∀ j, Aligned A (N j)) {ν : Stat A}
    (h : Windows (fun j => (p j).stationary (hn j)) ν) :
    Tendsto (fun j => mean (segment (p j).μ 0 (N j)) (F (N j))) atTop (𝓝 (charge F ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [big.eventually (r (δ/2) (by positivity)),
    Metric.tendsto_nhds.mp (r.continuous h) (δ/2) (by positivity)] with j a b
  rw [Real.dist_eq] at b ⊢
  exact (abs_sub_le _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt (r.offset a (hn j) (p j)) b).trans_eq (by ring))

end CutOverlaps.Lorentz.Spectrum
end

/-! Upper bound on every entropy accumulation point, with the block
length allowed to vary along an arbitrary sequence. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

namespace Reading
variable (d : Reading A) [Nonempty A]

def norm {n : ℕ} (q : Law (Word A n)) := obs q (d.read n) / n

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem bounded_norm (q : Law (Word A n)) (hn : 0 < n) :
    d.norm q ∈ Icc 0 (tariff A) := by
  refine ⟨div_nonneg (H_nonneg _) (Nat.cast_nonneg _),?_⟩
  rw [norm,div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  exact d.ceiling q

theorem boundary (p : Aligned A n) (hn : 0 < n) (hm : 0 < m) (large : m ≤ n) :
    m * d.norm (segment p.μ 0 n) ≤ d.raw (p.stationary hn) m + (m*(3*m*tariff A))/n := by
  have e := d.overhang p.μ hm large
  have h := e.trans (add_le_add_left (d.averaged p hn m) _)
  have a := div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
  rw [add_div,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at a
  rw [norm,←mul_div_assoc]
  exact a

theorem control {N : ℕ → ℕ} (big : Tendsto N atTop atTop)
    (hn : ∀ j, 0 < N j) (p : ∀ j, Aligned A (N j)) {ν : Stat A}
    (h : Windows (fun j => (p j).stationary (hn j)) ν)
    {a : ℝ} (e : Tendsto (fun j => d.norm (segment (p j).μ 0 (N j))) atTop (𝓝 a)) :
    a ≤ d.rate ν := by
  apply ge_of_tendsto (d.tends ν)
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm),mul_comm]
  have L := ((continuous_obs (d.read m)).tendsto _).comp (h m)
  have R := tendsto_const_nhds (x := m*(3*m*tariff A)) |>.div_atTop
    (tendsto_natCast_atTop_atTop.comp big)
  have lim := L.add R
  rw [add_zero] at lim
  exact le_of_tendsto_of_tendsto (e.const_mul (m:ℝ)) lim
    (by filter_upwards [big.eventually (eventually_ge_atTop m)] with j hj using
      d.boundary (p j) (hn j) hm hj)

end Reading

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem spell_H (p : Law (Word A n)) : (spelling A).norm p = H p / n := by
  change H (map id p) / n = _
  rw [stdSimplex.map_id_apply]

end CutOverlaps.Lorentz.Spectrum
end
