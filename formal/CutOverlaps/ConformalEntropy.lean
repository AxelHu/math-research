import CutOverlaps.Gibbs
import CutOverlaps.HistoryVarLaw
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.ModEq
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Expectations and information of finite observations. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

abbrev Law (I : Type*) [Fintype I] : Type _ := stdSimplex ℝ I

def mean (p : Law I) (F : I → ℝ) : ℝ := ∑ i, p i * F i

def H (p : Law I) : ℝ := mean p fun i => bits (p i)

def KL (p q : Law I) : ℝ := mean p (fun i => bits (q i)) - H p

def obs (p : Law I) (X : I → J) : ℝ := H (stdSimplex.map X p)

theorem marginal (p : Law I) (X : I → J) (y : J) :
    stdSimplex.map X p y = ∑ i ∈ Finset.univ.filter (fun i => X i = y), p i := by
  rw [stdSimplex.map_coe,FunOnFinite.linearMap_apply_apply]

theorem marginal_le (p : Law I) (X : I → J) (i : I) : p i ≤ stdSimplex.map X p (X i) := by
  rw [marginal]
  exact Finset.single_le_sum (fun j _ => stdSimplex.zero_le p j) (by simp)

theorem mean_map (p : Law I) (X : I → J) (F : J → ℝ) :
    mean (stdSimplex.map X p) F = mean p (fun i => F (X i)) := by
  unfold mean
  rw [←Finset.sum_fiberwise Finset.univ X (fun i => p i * F (X i))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [marginal,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

theorem obs_eq (p : Law I) (X : I → J) :
    obs p X = mean p (fun i => bits (stdSimplex.map X p (X i))) :=
  mean_map p X _

@[simp] theorem mean_const (p : Law I) (c : ℝ) : mean p (fun _ => c) = c := by
  rw [mean,←Finset.sum_mul,stdSimplex.sum_eq_one p,one_mul]

theorem mean_add (p : Law I) (F G : I → ℝ) :
    mean p (fun i => F i + G i) = mean p F + mean p G := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

theorem mean_sub (p : Law I) (F G : I → ℝ) :
    mean p (fun i => F i - G i) = mean p F - mean p G := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

theorem mean_mul (p : Law I) (c : ℝ) (F : I → ℝ) :
    mean p (fun i => c * F i) = c * mean p F := by
  rw [mean,mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem mean_div (p : Law I) (F : I → ℝ) (c : ℝ) :
    mean p (fun i => F i / c) = mean p F / c := by
  simp only [mean,Finset.sum_div,mul_div_assoc]

theorem mean_sum {B : Type*} (p : Law I) (t : Finset B) (F : B → I → ℝ) :
    mean p (fun i => ∑ b ∈ t, F b i) = ∑ b ∈ t, mean p (F b) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mean_le (p : Law I) {F G : I → ℝ} (h : ∀ i, 0 < p i → F i ≤ G i) :
    mean p F ≤ mean p G :=
  Finset.sum_le_sum fun i _ => by
    rcases (stdSimplex.zero_le p i).eq_or_lt with eq|pos
    · simp [←eq]
    exact mul_le_mul_of_nonneg_left (h i pos) pos.le

theorem mean_eq (p : Law I) {F G : I → ℝ} (h : ∀ i, 0 < p i → F i = G i) :
    mean p F = mean p G :=
  le_antisymm (mean_le p (fun i hi => (h i hi).le)) (mean_le p (fun i hi => (h i hi).ge))

theorem continuous_mean (F : I → ℝ) : Continuous (fun p : Law I => mean p F) := by
  unfold mean
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

theorem continuous_H : Continuous (H (I := I)) := by
  have e : (H (I := I)) = fun p : Law I => ∑ i, Real.negMulLog (p i) / Real.log 2 := by
    funext p
    unfold H mean bits Real.negMulLog
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  apply continuous_finset_sum
  intro i _
  exact (Real.continuous_negMulLog.comp ((continuous_apply i).comp
    continuous_subtype_val)).div_const _

theorem continuous_obs (X : I → J) : Continuous (fun p => obs p X) :=
  continuous_H.comp (stdSimplex.continuous_map X)

theorem continuous_KL (q : Law I) : Continuous (fun p => KL p q) :=
  (continuous_mean _).sub continuous_H

end CutOverlaps.Lorentz.Spectrum
end

/-! Entropy of a finite report, with no positivity on unused atoms. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

theorem bits_le {a b : ℝ} (ha : 0 < a) (le : a ≤ b) : bits b ≤ bits a :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log ha le)) log_two_pos.le

theorem bits_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bits (a * b) = bits a + bits b := by
  rw [bits,bits,bits,Real.log_mul ha.ne' hb.ne']
  ring

theorem bits_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bits (a / b) = bits a - bits b := by
  rw [bits,bits,bits,Real.log_div ha.ne' hb.ne']
  ring

theorem H_nonneg (p : Law I) : 0 ≤ H p :=
  Finset.sum_nonneg fun i _ => mul_nonneg (zero_le p i) (bits_nonneg (zero_le p i) (le_one p i))

theorem predict (p : Law I) (q : I → ℝ) (nn : ∀ i, 0 ≤ q i) (total : ∑ i, q i ≤ 1)
    (support : ∀ i, 0 < p i → 0 < q i) : H p ≤ mean p (fun i => bits (q i)) := by
  have h := gibbs_row Finset.univ (fun i _ => zero_le p i) (sum_eq_one p)
    (fun i _ => nn i) total (fun i _ => support i)
  simpa only [show bits 1 = 0 by simp [bits],sub_zero] using h

theorem KL_nonneg (p q : Law I) (support : ∀ i, 0 < p i → 0 < q i) : 0 ≤ KL p q :=
  sub_nonneg.mpr (predict p q (zero_le q) (sum_eq_one q).le support)

theorem H_max [Nonempty I] (p : Law I) : H p ≤ -bits (Fintype.card I) := by
  have pos : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h := predict p (fun _ => (Fintype.card I : ℝ)⁻¹) (fun _ => by positivity)
    (by simp) (fun _ _ => by positivity)
  rw [mean_const,bits,Real.log_inv] at h
  unfold bits
  exact h.trans_eq (by ring)

theorem obs_le (p : Law I) (X : I → J) (Y : I → V)
    (h : ∀ i j, Y i = Y j → X i = X j) : obs p X ≤ obs p Y := by
  rw [obs_eq,obs_eq]
  apply mean_le
  intro i hi
  refine bits_le (hi.trans_le (marginal_le p Y i)) ?_
  rw [marginal,marginal]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.monotone_filter_right _ fun j _ => h j i
  exact fun j _ _ => zero_le p j

theorem marginal_hit {p : Law I} {X : I → J} {y : J} (hy : 0 < map X p y) :
    ∃ i, X i = y ∧ 0 < p i := by
  rw [marginal] at hy
  by_contra! e
  exact hy.not_ge (Finset.sum_nonpos fun i hi => e i (Finset.mem_filter.mp hi).2)

theorem obs_add (p : Law I) (X : I → J) (Y : I → V) :
    obs p (fun i => (X i,Y i)) ≤ obs p X + obs p Y := by
  let Z := fun i => (X i,Y i)
  let q (z : J × V) := map X p z.1 * map Y p z.2
  have one : ∑ z, q z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [q,←Finset.mul_sum,sum_eq_one,mul_one]
  have pos (i : I) (hi : 0 < p i) : 0 < q (Z i) :=
    mul_pos (hi.trans_le (marginal_le p X i)) (hi.trans_le (marginal_le p Y i))
  have support (z : J × V) (hz : 0 < map Z p z) : 0 < q z := by
    obtain ⟨i,rfl,hp⟩ := marginal_hit hz
    exact pos i hp
  have h := predict (map Z p) q (fun z => mul_nonneg (zero_le _ _) (zero_le _ _)) one.le support
  rw [mean_map] at h
  refine h.trans_eq ?_
  rw [obs_eq,obs_eq,←mean_add]
  exact mean_eq p fun i hi =>
    bits_mul (hi.trans_le (marginal_le p X i)) (hi.trans_le (marginal_le p Y i))

theorem obs_pair (p : Law I) {B : Type*} [Fintype B] (Z : I → B) (X : I → J) (Y : I → V)
    (h : ∀ i j, X i = X j → Y i = Y j → Z i = Z j) : obs p Z ≤ obs p X + obs p Y :=
  (obs_le p Z (fun i => (X i,Y i)) fun i j e =>
    h i j (congrArg Prod.fst e) (congrArg Prod.snd e)).trans (obs_add p X Y)

end CutOverlaps.Lorentz.Spectrum
end

/-! Stationary laws need not be ergodic. Their finite marginals are
ordinary finite simplices. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts MeasureTheory

abbrev Stat (A : Type*) [MeasurableSpace A] := History.Sets.Variation.Law A

variable [MeasurableSpace I] [MeasurableSingletonClass I]

def atoms (μ : Measure I) [IsProbabilityMeasure μ] : Law I :=
  ⟨fun i => μ.real {i},fun _ => measureReal_nonneg,by
    rw [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]⟩

theorem atoms_mean (μ : Measure I) [IsProbabilityMeasure μ] (F : I → ℝ) :
    mean (atoms μ) F = ∫ i, F i ∂μ := by
  rw [integral_fintype (Integrable.of_finite (μ := μ) (f := F))]
  rfl

theorem atoms_map [MeasurableSpace J] [MeasurableSingletonClass J]
    (μ : Measure I) [IsProbabilityMeasure μ] (X : I → J) :
    letI := Measure.isProbabilityMeasure_map (μ := μ) (measurable_of_finite X).aemeasurable
    atoms (μ.map X) = map X (atoms μ) := by
  ext y
  rw [marginal]
  change (μ.map X).real {y} = ∑ i ∈ Finset.univ.filter (fun i => X i = y), μ.real {i}
  rw [map_measureReal_apply (measurable_of_finite X) (measurableSet_singleton y),
    sum_measureReal_singleton]
  congr 1
  ext i
  simp

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

def window (ν : Stat A) (n : ℕ) : Law (Word A n) :=
  letI := Measure.isProbabilityMeasure_map (μ := ν.μ) (measurable_block 0 n).aemeasurable
  atoms (ν.μ.map (block 0 n))

theorem window_eq (ν : Stat A) (n : ℕ) (w : Word A n) :
    window ν n w = ν.μ.real (cylinder 0 w) :=
  map_measureReal_apply (μ := ν.μ) (measurable_block 0 n) (measurableSet_singleton w)

theorem window_mean (ν : Stat A) (n : ℕ) (F : Word A n → ℝ) :
    mean (window ν n) F = ∫ w, F (block 0 n w) ∂ν.μ := by
  rw [window,atoms_mean]
  exact integral_map (measurable_block _ _).aemeasurable
    (measurable_of_finite F).aestronglyMeasurable

def Windows (ν : ℕ → Stat A) (μ : Stat A) : Prop :=
  ∀ n, Tendsto (fun i => window (ν i) n) atTop (𝓝 (window μ n))

end CutOverlaps.Lorentz.Spectrum
end

/-! Concavity of finite Shannon entropy and convexity of the
reference cost, allowing unused atoms on either side. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

variable {a b : ℝ} (p q : Law I) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1)

def mix (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) : Law I :=
  ⟨fun i => a*p i+b*q i,
    fun i => add_nonneg (mul_nonneg ha (zero_le p i)) (mul_nonneg hb (zero_le q i)),by
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_eq_one,sum_eq_one,
      mul_one,mul_one,e]⟩

theorem mix_mean (F : I → ℝ) :
    mean (mix p q ha hb e) F = a * mean p F + b * mean q F := by
  change ∑ i, (a*p i+b*q i)*F i = _
  simp only [mean,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem mix_H :
    a * H p + b * H q ≤ H (mix p q ha hb e) := by
  simp only [H,mean,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Real.concaveOn_negMulLog.2 (show p i ∈ Ici (0:ℝ) from zero_le p i)
    (show q i ∈ Ici (0:ℝ) from zero_le q i) ha hb e
  simp only [smul_eq_mul,Real.negMulLog] at h
  change a*(p i*bits (p i)) + b*(q i*bits (q i)) ≤
    (a*p i+b*q i)*bits (a*p i+b*q i)
  unfold bits
  have r := log_two_pos
  field_simp
  linarith only [h]

theorem mix_KL (t : Law I) :
    KL (mix p q ha hb e) t ≤ a * KL p t + b * KL q t := by
  rw [KL,KL,KL,mix_mean]
  linarith only [mix_H p q ha hb e]

theorem mix_map (X : I → J) :
    map X (mix p q ha hb e) = mix (map X p) (map X q) ha hb e := by
  ext y
  rw [marginal]
  change ∑ i ∈ Finset.univ.filter (fun i => X i = y), (a*p i + b*q i) =
    a*map X p y + b*map X q y
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,marginal,marginal]

end CutOverlaps.Lorentz.Spectrum
end

/-! Change the observed distribution while keeping all reference
conditionals, including when some target fibres have zero mass. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

def Supported (p q : Law I) := ∀ i, 0 < p i → 0 < q i

theorem Supported.proj {p q : Law I} (h : Supported p q) (X : I → J) :
    Supported (map X p) (map X q) := by
  intro y hy
  obtain ⟨i,rfl,hp⟩ := marginal_hit hy
  exact (h i hp).trans_le (marginal_le q X i)

variable (q : Law I) (X : I → J) (t : Law J) (ht : Supported t (map X q))

def adjust (i : I) := q i * (t (X i) / map X q (X i))

include ht in
theorem adjust_sum (y : J) :
    (∑ i ∈ Finset.univ.filter (fun i => X i = y), adjust q X t i) = t y := by
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => X i = y), q i * (t y / map X q y) :=
      Finset.sum_congr rfl fun i hi => by rw [adjust,(Finset.mem_filter.mp hi).2]
    _ = _ := by
      rw [←Finset.sum_mul,←marginal]
      rcases (zero_le t y).eq_or_lt with e|e
      · simp only [←e,zero_div,mul_zero]
      exact mul_div_cancel₀ _ (ht y e).ne'

def tilt : Law I :=
  ⟨adjust q X t, fun i => mul_nonneg (zero_le q i) (div_nonneg (zero_le t _) (zero_le _ _)),by
    rw [←Finset.sum_fiberwise Finset.univ X]
    simp only [adjust_sum q X t ht,sum_eq_one]⟩

theorem tilt_map : map X (tilt q X t ht) = t := by
  ext y
  rw [marginal]
  exact adjust_sum q X t ht y

theorem tilt_pos {i : I} (hi : 0 < tilt q X t ht i) : 0 < q i := by
  rcases (zero_le q i).eq_or_lt with eq|e
  · change 0 < adjust _ _ _ _ at hi
    rw [adjust,←eq,zero_mul] at hi
    exact hi.false.elim
  exact e

theorem KL_tilt {p : Law I} (h : Supported p q) (e : map X p = t) :
    KL p q = KL p (tilt q X t ht) + KL t (map X q) := by
  subst t
  have m : mean p (fun i => bits (tilt q X (map X p) ht i)) =
      mean p (fun i => bits (q i)) + H (map X p) - mean (map X p) (fun y => bits (map X q y)) := by
    rw [show H (map X p) = obs p X from rfl,obs_eq,mean_map,←mean_add,←mean_sub]
    apply mean_eq
    intro i hi
    have a := hi.trans_le (marginal_le p X i)
    have b := (h i hi).trans_le (marginal_le q X i)
    change bits (q i * (map X p (X i) / map X q (X i))) = _
    rw [bits_mul (h i hi) (div_pos a b),bits_div a b]
    ring
  rw [KL,KL,KL,m]
  ring

theorem KL_lift : KL (tilt q X t ht) q = KL t (map X q) := by
  have h := KL_tilt q X t ht (p := tilt q X t ht)
    (fun _ => tilt_pos q X t ht) (tilt_map q X t ht)
  rw [show KL (tilt q X t ht) (tilt q X t ht) = 0 from sub_self _,zero_add] at h
  exact h

theorem KL_map {p : Law I} (h : Supported p q) :
    KL (map X p) (map X q) ≤ KL p q := by
  have a : Supported p (tilt q X (map X p) (h.proj X)) :=
    fun i hi => mul_pos (h i hi) (div_pos (hi.trans_le (marginal_le p X i))
      ((h i hi).trans_le (marginal_le q X i)))
  rw [KL_tilt q X (map X p) (h.proj X) h rfl]
  exact le_add_of_nonneg_left (KL_nonneg _ _ a)

end CutOverlaps.Lorentz.Spectrum
end

/-! Counting all starting positions, and averaging over complete
cycles at a stride coprime to the period. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

variable {n m k : ℕ} {f : ℕ → ℝ}

theorem blocks (f : ℕ → ℝ) (k n : ℕ) :
    ∑ i ∈ Finset.range (k*n), f i =
    ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range n, f (j*n+i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ _ k,ih]

def avg (n : ℕ) (f : ℕ → ℝ) := (∑ i ∈ Finset.range n, f i) / n

theorem avg_const (hn : 0 < n) (c : ℝ) : avg n (fun _ => c) = c := by
  rw [avg,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel_left₀ _]
  exact Nat.cast_ne_zero.mpr hn.ne'

theorem avg_repeat (h : Function.Periodic f n) (hk : 0 < k) :
    avg (k*n) f = avg n f := by
  have e (i j : ℕ) : f (j*n+i) = f i := by
    rw [Nat.add_comm]
    exact h.nat_mul j i
  simp only [avg,blocks f k n,e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')

theorem avg_coprime (h : Function.Periodic f n) (hn : 0 < n) (cop : n.Coprime m) :
    avg n (fun i => f (i*m)) = avg n f := by
  let g (i : Fin n) : Fin n := ⟨(i.val*m)%n, Nat.mod_lt _ hn⟩
  have inj : Function.Injective g := by
    intro i j e
    have eq : i.val % n = j.val % n :=
      Nat.ModEq.cancel_right_of_coprime cop (show i.val*m ≡ j.val*m [MOD n] from congrArg Fin.val e)
    rwa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,←Fin.ext_iff] at eq
  have val (i : ℕ) : f (i%n) = f i := by
    have a := h.nat_mul (i/n) (i%n)
    rw [Nat.cast_id,mul_comm (i/n),Nat.mod_add_div] at a
    exact a.symm
  rw [avg,avg,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  congr 1
  apply Fintype.sum_equiv (Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩)
  exact fun i => (val (i.val*m)).symm

theorem avg_cycles (h : Function.Periodic f n) (hn : 0 < n)
    (cop : n.Coprime m) (hk : 0 < k) :
    avg (k*n) (fun i => f (i*m)) = avg n f := by
  have hh : Function.Periodic (fun i => f (i*m)) n := by
    intro i
    dsimp
    rw [Nat.add_mul,mul_comm n m]
    exact h.nat_mul m _
  rw [avg_repeat hh hk,avg_coprime h hn cop]

end CutOverlaps.Lorentz.Spectrum
end

/-! An elementary planar supporting-line argument. The test on
two-point mixtures suffices, so no closure of an unbounded set or
endpoint continuity for a family of suprema is needed. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

def Compatible {T : Type*} (x y : T → ℝ) :=
  ∀ i j, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    min (a*x i+b*x j) (a*y i+b*y j) ≤ 0

variable {T : Type*} {x y : T → ℝ}

theorem Compatible.scaled (h : Compatible x y) (i j : T) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (pos : 0 < a+b) (hy : 0 < a*y i+b*y j) :
    a*x i+b*x j ≤ 0 := by
  have m := h i j (a/(a+b)) (b/(a+b)) (div_nonneg ha pos.le)
    (div_nonneg hb pos.le) (by rw [←add_div,div_self pos.ne'])
  simp only [div_mul_eq_mul_div,←add_div] at m
  have e := (min_le_iff.mp m).resolve_right (div_pos hy pos).not_ge
  rwa [div_le_iff₀ pos,zero_mul] at e

theorem Compatible.cross (h : Compatible x y) {i j : T}
    (hi : 0 < y i) (hj : y j ≤ 0) :
    x j + (-x i / y i)*y j ≤ 0 := by
  let g (t : ℝ) := (-y j+t)*x i+y i*x j
  have cont : Continuous g := by unfold g; fun_prop
  have lim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have z : g 0 ≤ 0 := by
    apply le_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have p : 0 < t := ht
    exact h.scaled i j (a := -y j+t) (b := y i) (by linarith) hi.le
      (by linarith) (by nlinarith)
  unfold g at z
  field_simp
  linarith

theorem Compatible.separate (h : Compatible x y) (w : ∃ i, 0 < y i) :
    ∃ u : ℝ, 0 ≤ u ∧ ∀ i, x i + u*y i ≤ 0 := by
  let S : Set ℝ := {z | ∃ i, 0 < y i ∧ z = -x i / y i}
  have live : S.Nonempty := by
    obtain ⟨i,hi⟩ := w
    exact ⟨_,i,hi,rfl⟩
  have nn : 0 ∈ lowerBounds S := by
    rintro _ ⟨i,hi,rfl⟩
    have b := h.scaled i i (a := 1) (b := 0) zero_le_one le_rfl (by norm_num) (by simpa using hi)
    exact div_nonneg (neg_nonneg.mpr (by simpa using b)) hi.le
  refine ⟨sInf S,le_csInf live nn,?_⟩
  intro j
  rcases lt_trichotomy (y j) 0 with neg|zero|pos
  · have b : -x j / y j ≤ sInf S := by
      apply le_csInf live
      rintro _ ⟨i,hi,rfl⟩
      rw [div_le_iff_of_neg neg]
      linarith only [h.cross hi neg.le]
    rw [div_le_iff_of_neg neg] at b
    linarith
  · obtain ⟨i,hi⟩ := w
    rw [zero,mul_zero,add_zero]
    simpa only [zero,mul_zero,add_zero] using h.cross hi zero.le
  have t : sInf S ≤ -x j / y j := csInf_le ⟨0,nn⟩ ⟨j,pos,rfl⟩
  rw [le_div_iff₀ pos] at t
  linarith

end CutOverlaps.Lorentz.Spectrum
end

/-! Sequential compactness of two-sided invariant laws, expressed
only through their finite marginals. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

open MobiusOverlaps.Cuts MeasureTheory
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
variable {m n : ℕ}

theorem compact (ν : ℕ → Stat A) :
    ∃ μ : Stat A, ∃ θ : ℕ → ℕ, StrictMono θ ∧ Windows (ν ∘ θ) μ := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  let p (i : ℕ) : ProbabilityMeasure (Path A) := ⟨(ν i).μ,inferInstance⟩
  obtain ⟨μ,θ,t,e⟩ := CompactSpace.tendsto_subseq p
  have c : Continuous (shift (A := A) 1) := continuous_pi fun _ => continuous_apply _
  have eq : μ.map c.measurable.aemeasurable = μ := by
    have lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ e c
    have ident (i : ℕ) : (p (θ i)).map c.measurable.aemeasurable = p (θ i) :=
      Subtype.ext (ν (θ i)).stationary.map_eq
    exact tendsto_nhds_unique lim (e.congr fun i => (ident i).symm)
  refine ⟨⟨μ,c.measurable,congrArg ProbabilityMeasure.toMeasure eq⟩,θ,t,?_⟩
  intro n
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro w
  change Tendsto (fun i => window (ν (θ i)) n w) _ (𝓝 (window _ n w))
  simp only [window_eq]
  have b : Continuous (block (A := A) 0 n) := continuous_pi fun _ => continuous_apply _
  have cl : IsClopen (cylinder 0 w) := (isClopen_discrete {w}).preimage b
  exact NNReal.tendsto_coe.mpr (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto e cl)

end CutOverlaps.Lorentz.Spectrum
end

/-! Finite Gibbs optimisation over all probability masses, with
zeros admitted for applications to grid observations. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.Lorentz.Spectrum

variable {I J V A : Type*} [Fintype I] [Fintype J] [Fintype V]

open stdSimplex (map zero_le le_one sum_eq_one)

def energy (w : I → ℝ) (p : Law I) : ℝ :=
  H p - mean p (fun i => bits (w i))

theorem gibbs (w : I → ℝ) (nn : ∀ i, 0 ≤ w i)
    (pos : 0 < ∑ i, w i) :
    IsGreatest {x | ∃ p : Law I, (∀ i, 0 < p i → 0 < w i) ∧ x = energy w p}
      (-bits (∑ i, w i)) := by
  let q : Law I := ⟨fun i => w i / ∑ j, w j,fun i => div_nonneg (nn i) pos.le,by
    rw [←Finset.sum_div,div_self pos.ne']⟩
  have price (p : Law I) (hp : ∀ i, 0 < p i → 0 < w i) :
      energy w p = -bits (∑ i, w i) - KL p q := by
    have e : mean p (fun i => bits (q i)) =
        mean p (fun i => bits (w i)) - bits (∑ i, w i) := by
      calc
        _ = mean p (fun i => bits (w i) - bits (∑ j, w j)) :=
          mean_eq p fun i hi => bits_div (hp i hi) pos
        _ = _ := by rw [mean_sub,mean_const]
    rw [energy,KL,e]
    ring
  have live : ∀ i, 0 < q i → 0 < w i := fun i hi =>
    (div_pos_iff_of_pos_right pos).mp hi
  refine ⟨⟨q,live,?_⟩,?_⟩
  · rw [price q live, show KL q q = 0 from sub_self _,sub_zero]
  rintro _ ⟨p,hp,rfl⟩
  rw [price p hp]
  exact sub_le_self _ (KL_nonneg p q fun i hi => div_pos (hp i hi) pos)

theorem bits_pow {x : ℝ} (p : 0 < x) (t : ℝ) : bits (x^t) = t * bits x := by
  rw [bits,bits,Real.log_rpow p]
  ring

def order (u : ℝ) := u / (1+u)

theorem order_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ order u :=
  div_nonneg hu (by positivity)

theorem order_lt {u : ℝ} (hu : 0 ≤ u) : order u < 1 := by
  rw [order,div_lt_iff₀ (by positivity : 0 < 1+u)]
  linarith

def score (q : Law I) (L : I → ℝ) (u s : ℝ) (p : Law I) : ℝ :=
  H p - u * KL p q - s * mean p L

theorem weighted_gibbs [Nonempty I] (q : Law I) (hq : ∀ i, 0 < q i)
    (b : I → ℝ) (hb : ∀ i, 0 < b i) {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    IsGreatest (range (score q (fun i => bits (b i)) u s))
      ((1+u) * -bits (∑ i, (q i)^(order u) * (b i)^((1-order u)*s))) := by
  let w (i : I) := (q i)^(order u) * (b i)^((1-order u)*s)
  have pos (i : I) : 0 < w i :=
    mul_pos (Real.rpow_pos_of_pos (hq i) _) (Real.rpow_pos_of_pos (hb i) _)
  have e (p : Law I) :
      score q (fun i => bits (b i)) u s p = (1+u) * energy w p := by
    have eq (i : I) : bits (w i) =
        order u * bits (q i) + ((1-order u)*s) * bits (b i) := by
      unfold w
      rw [bits_mul (Real.rpow_pos_of_pos (hq i) _) (Real.rpow_pos_of_pos (hb i) _),
        bits_pow (hq i),bits_pow (hb i)]
    simp only [score,KL,energy,eq,mean_add,mean_mul,order]
    have ne : 1+u ≠ 0 := by positivity
    field_simp
    ring
  obtain ⟨⟨p,_,hp⟩,high⟩ := gibbs w (fun i => (pos i).le)
    (Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty)
  refine ⟨⟨p,(e p).trans (congrArg ((1+u) * ·) hp.symm)⟩,?_⟩
  rintro _ ⟨p,rfl⟩
  rw [e]
  exact mul_le_mul_of_nonneg_left (high ⟨p,fun i _ => pos i,rfl⟩) (by positivity)

end CutOverlaps.Lorentz.Spectrum
end
