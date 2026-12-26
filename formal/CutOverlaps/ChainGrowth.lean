import CutOverlaps.GateGrowthIncrement
import CutOverlaps.ShortLists
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Entropy in bits for integer-valued readings with finite range on arbitrary probability spaces. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

def price (μ : Measure X) (f : X → ℤ) : ℝ :=
  ∫ x, bits (μ.real {u | f u = f x}) ∂μ

structure Limited (f : X → ℤ) : Prop where
  meas : Measurable f
  fin : (range f).Finite

namespace Limited

variable {f g : X → ℤ}

def partition (h : Limited f) : Cells X :=
  byLabel f (fun j => h.meas (measurableSet_singleton j)) h.fin

lemma eq (h : Limited f) :
    price μ f = entropy μ univ h.partition (blank X) := by
  simp only [entropy,setIntegral_univ,score,pointCost,pair_unit,univ_inter,
    blank_at,probReal_univ,show bits 1 = 0 by simp [bits],sub_zero]
  rfl

lemma nonneg (h : Limited f) : 0 ≤ price μ f := by
  rw [h.eq]
  exact entropy_nonneg μ MeasurableSet.univ _ _

lemma upper (h : Limited f) (V : Finset ℤ) (cover : ∀ x, f x ∈ V) :
    price μ f ≤ bits (1/((V.card+1:ℕ):ℝ)) := by
  have list : Lists h.partition (blank X) (V.card+1) := by
    intro x
    refine ⟨V.image (fun i => {y | f y = i}),Finset.card_image_le.trans (Nat.le_succ _),?_⟩
    exact fun y _ => Finset.mem_image.mpr ⟨f y,cover y,rfl⟩
  rw [h.eq]
  simpa only [probReal_univ,one_mul] using list.price μ (Nat.succ_pos _) MeasurableSet.univ

theorem two (h : Limited f) (k : Limited g)
    (list : ∀ x, ∃ u v : ℤ, ∀ y, g y = g x → f y = u ∨ f y = v) :
    price μ f ≤ price μ g + 1 := by
  have two : Lists h.partition k.partition 2 := by
    intro x
    obtain ⟨u,v,small⟩ := list x
    refine ⟨{{y | f y = u},{y | f y = v}},Finset.card_insert_le _ _ |>.trans
      (by simp),?_⟩
    intro y hy
    change {z | f z = f y} ∈ _
    rcases small y hy with eq|eq <;> simp [eq]
  have one : bits (1/(2:ℝ)) = 1 := by
    rw [bits,one_div,Real.log_inv,neg_neg,div_self log_two_pos.ne']
  have small := two.price μ (by decide) MeasurableSet.univ
  rw [Nat.cast_ofNat,one,probReal_univ,one_mul] at small
  have cost := observe_cost μ h.partition (blank _) (blank _) k.partition
  rw [pair_unit,pair_unit] at cost
  rw [h.eq,k.eq]
  exact cost.trans (by linarith only [small])

end Limited

end CutOverlaps.GateGrowth.General
end

/-! Finite ranges are needed only at each fixed scale. The diameter of the support is absent from every gain estimate. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

structure Bounded (x : X → ℝ) : Prop where
  meas : Measurable x
  bounded : ∃ B, ∀ i, |x i| ≤ B

def level (N : ℕ) (x : X → ℝ) := fun t => bin N (x t)

def H (μ : Measure X) (N : ℕ) (x : X → ℝ) := price μ (level N x)

omit [MeasurableSpace X] in
theorem level_eq (N : ℕ) (x : X → ℝ) (t : X) :
    level N x t = ⌊(2:ℝ)^N*x t⌋ := by
  rw [level,bin,period,Components.tolerance,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_natCast,div_inv_eq_mul,mul_comm]

theorem level_m (N : ℕ) (mx : Measurable x) : Measurable (level N x) :=
  (mx.div_const (period N)).floor

theorem level_cover (B : ℝ) (N : ℕ) :
    ∃ V : Finset ℤ, ∀ z : ℝ, |z| ≤ B → bin N z ∈ V := by
  refine ⟨Finset.Icc (bin N (-B)) (bin N B),?_⟩
  intro z hz
  have mono : Monotone (bin N) :=
    fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h (period_pos _).le)
  exact Finset.mem_Icc.mpr ⟨mono (abs_le.mp hz).1,mono (abs_le.mp hz).2⟩

theorem Bounded.limited (h : Bounded x) (N : ℕ) : Limited (level N x) := by
  obtain ⟨B,b⟩ := h.bounded
  obtain ⟨V,cover⟩ := level_cover B N
  exact ⟨level_m N h.meas,V.finite_toSet.subset
    (range_subset_iff.mpr (fun i => cover _ (b i)))⟩

def plus (x : X → ℝ) (y : Y → ℝ) : X × Y → ℝ := fun z => x z.1 + y z.2

theorem Bounded.plus (h : Bounded x) (g : Bounded y) :
    Bounded (General.plus x y) := by
  obtain ⟨B,b⟩ := h.bounded
  obtain ⟨C,c⟩ := g.bounded
  exact ⟨(h.meas.comp measurable_fst).add (g.meas.comp measurable_snd), B+C,
    fun z => (abs_add_le _ _).trans (add_le_add (b z.1) (c z.2))⟩

theorem Bounded.shift (h : Bounded x) (t : ℝ) : Bounded (fun i => x i + t) := by
  obtain ⟨B,b⟩ := h.bounded
  exact ⟨h.meas.add_const t,B+|t|,fun i => (abs_add_le _ _).trans (add_le_add (b i) le_rfl)⟩

theorem Bounded.split (h : Bounded x) (g : Bounded y) (N : ℕ) :
    Limited (fun z : X × Y => level N x z.1 + level N y z.2) := by
  have u := h.limited N
  have v := g.limited N
  exact ⟨(u.meas.comp measurable_fst).add (v.meas.comp measurable_snd),
    (u.fin.image2 (· + ·) v.fin).subset (range_subset_iff.mpr
      fun z => ⟨_,mem_range_self z.1,_,mem_range_self z.2,rfl⟩)⟩

end CutOverlaps.GateGrowth.General
end

/-! Measurability and integrability for a jointly measurable integer reading of a sample from a Markov kernel. A common finite range suffices for the latter. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

variable (κ : Kernel S X) [IsMarkovKernel κ] {f : S → X → ℤ}

theorem price_sm (mf : Measurable (Function.uncurry f)) :
    StronglyMeasurable (fun s => price (κ s) (f s)) := by
  let K : Kernel (S × X) X := κ.comap (Prod.fst : S × X → S) measurable_fst
  let E : Set ((S × X) × X) := {z | f z.1.1 z.2 = f z.1.1 z.1.2}
  have me : MeasurableSet E :=
    measurableSet_eq_fun (mf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (mf.comp measurable_fst)
  have m : Measurable (fun p : S × X => (κ p.1).real {y | f p.1 y = f p.1 p.2}) :=
    (Kernel.measurable_kernel_prodMk_left (κ := K) me).ennreal_toReal
  have bits_m : Measurable bits :=
    (measurable_id.log.neg.div_const (Real.log 2))
  exact (bits_m.comp m).stronglyMeasurable.integral_kernel_prod_right' (κ := κ)

theorem price_integrable (P : Measure S) [IsProbabilityMeasure P]
    (mf : Measurable (Function.uncurry f)) (V : Finset ℤ) (cover : ∀ s x, f s x ∈ V) :
    Integrable (fun s => price (κ s) (f s)) P := by
  refine Integrable.of_bound (price_sm κ mf).aestronglyMeasurable
    (bits (1/((V.card+1:ℕ):ℝ))) (ae_of_all _ fun s => ?_)
  have h : Limited (f s) :=
    ⟨mf.comp measurable_prodMk_left, V.finite_toSet.subset (range_subset_iff.mpr (cover s))⟩
  rw [Real.norm_of_nonneg h.nonneg]
  exact h.upper V (cover s)

end CutOverlaps.GateGrowth.General
end

/-! The only ambiguity when adding two quantized readings is a carry of zero or one. This costs at most one bit either for the whole sum or for a single translate. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

theorem bin_add (N : ℕ) (a b : ℝ) :
    bin N a + bin N b ≤ bin N (a+b) ∧ bin N (a+b) ≤ bin N a + bin N b + 1 := by
  simp only [bin,add_div]
  let x := a / period N
  let y := b / period N
  have low : ⌊x⌋+⌊y⌋ ≤ ⌊x+y⌋ :=
    Int.le_floor.mpr (by push_cast; exact add_le_add (Int.floor_le x) (Int.floor_le y))
  have high : ⌊x+y⌋ < ⌊x⌋+⌊y⌋+2 := Int.floor_lt.mpr (by
    push_cast
    linarith only [Int.lt_floor_add_one x,Int.lt_floor_add_one y])
  exact ⟨low,show ⌊x+y⌋ ≤ ⌊x⌋+⌊y⌋+1 by omega⟩

theorem aggregate (hx : Bounded x) (hy : Bounded y) :
    price (μ.prod ν) (fun z => level N x z.1 + level N y z.2) ≤
      H (μ.prod ν) N (plus x y) + 1 := by
  apply (hx.split hy N).two ((hx.plus hy).limited N)
  intro z
  refine ⟨level N (plus x y) z,level N (plus x y) z-1,?_⟩
  intro w e
  rw [←e]
  simp only [level,plus]
  have h := bin_add N (x w.1) (y w.2)
  omega

theorem shift_bound (hx : Bounded x) (t : ℝ) :
    H μ N (fun i => x i+t) ≤ H μ N x + 1 := by
  apply ((hx.shift t).limited N).two (hx.limited N)
  intro z
  refine ⟨level N x z + bin N t,level N x z + bin N t+1,?_⟩
  intro w e
  rw [←e]
  simp only [level]
  have h := bin_add N (x w) t
  omega

end CutOverlaps.GateGrowth.General
end

/-! A terminal grid on an arbitrary bounded sample space preserves every coarser reading, including atoms on the boundaries. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

structure Draw (x : X → ℝ) (N : ℕ) where
  U : Type
  [meas : MeasurableSpace U]
  [sing : MeasurableSingletonClass U]
  [fin : Fintype U]
  π : X → U
  measurable : Measurable π
  rep : U → ℝ
  agree : ∀ m ≤ N, ∀ i, bin m (rep (π i)) = level m x i

attribute [instance] Draw.meas Draw.sing Draw.fin

def Bounded.draw (h : Bounded x) (N : ℕ) : Draw x N := by
  let U := ↥(range (level N x))
  letI : Fintype U := (h.limited N).fin.fintype
  refine ⟨U,rangeFactorization (level N x),(level_m N h.meas).subtype_mk,
    fun u => x (Classical.choose u.prop),?_⟩
  intro m hm i
  let u : U := rangeFactorization (level N x) i
  have eq : level N x (Classical.choose u.prop) = level N x i := Classical.choose_spec u.prop
  have eq' : digit N 0 (x (Classical.choose u.prop)) = digit N 0 (x i) := by
    simpa only [digit,add_zero] using eq
  simpa only [digit,add_zero] using Phase.nested hm eq'

namespace Draw

variable (a : Draw x N)

def law (μ : Measure X) := μ.map a.π

instance (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (a.law μ) := Measure.isProbabilityMeasure_map a.measurable.aemeasurable

theorem mp (μ : Measure X) : MeasurePreserving a.π μ (a.law μ) := ⟨a.measurable,rfl⟩

def code (u : a.U) : ℤ := bin N (a.rep u)

end Draw

theorem cost_mp {U : Type} [MeasurableSpace U] [MeasurableSingletonClass U] [Finite U]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {π : X → U} (hπ : MeasurePreserving π μ ρ)
    (v : U → ℤ) {f : X → ℤ} (hf : Limited f) (heq : ∀ i, v (π i) = f i) :
    GroupGain.cost ρ v = price μ f := by
  have h := read_entropy hπ.measurable μ (Dictionary.label v) (blank U)
  rw [hπ.map_eq] at h
  rw [hf.eq]
  have e : (Dictionary.label v).read hπ.measurable = hf.partition := by
    apply Cells.ext
    intro i
    ext j
    change v (π j) = v (π i) ↔ f j = f i
    rw [heq,heq]
  rw [e] at h
  exact h.symm

end CutOverlaps.GateGrowth.General
end

/-! Scales depending on X alone. Removing both edge intervals leaves enough tests to integrate against any environment. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

variable {η : ℝ} {A K : ℕ}

theorem window (budget : (J:ℝ)+F ≤ η*N)
    {U : Finset ℕ} (sub : U ⊆ Finset.range (N+1)) (many : 2*η*N ≤ U.card)
    (fit : ∀ u ∈ U, K + A + 1 ≤ N-u) :
    ∃ E : Finset ℕ, E ⊆ Finset.range N ∧ η*N ≤ E.card ∧
      ∀ m ∈ E, (J ≤ m ∧ m+F ≤ N) ∧ ∃ u ∈ U, m = u+A := by
  let bad := Finset.range J ∪ Finset.Ico (N-F) N
  have few : (bad.card : ℝ) ≤ η*N := by
    have b : bad.card ≤ J+F := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_range,Nat.card_Ico]
      omega
    exact le_trans (by exact_mod_cast b : (bad.card:ℝ) ≤ (J:ℝ)+F) budget
  obtain ⟨E,ran,card,orig⟩ := dense U bad many sub (A := A)
    (fun u hu => by have := fit u hu; omega) few
  refine ⟨E,ran,card,?_⟩
  intro m hm
  obtain ⟨fresh,pick⟩ := orig m hm
  refine ⟨?_,pick⟩
  have := Finset.mem_range.mp (ran hm)
  simp only [bad,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at fresh
  omega

end CutOverlaps.GateGrowth.General
end

/-! The mutual information of the true Y and the quantized sum is the entropy of that sum minus the exact average conditional entropy over Y. Neither Y nor the environment needs a finite law. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

def translate (μ : Measure X) (N : ℕ) (x : X → ℝ) (y : Y → ℝ) :=
  fun j => H μ N (fun i => x i + y j)

def information (μ : Measure X) (ν : Measure Y) (N : ℕ) (x : X → ℝ) (y : Y → ℝ) :=
  H (μ.prod ν) N (plus x y) - ∫ j, translate μ N x y j ∂ν

theorem translate_sm (μ : Measure X) [IsProbabilityMeasure μ] (N : ℕ)
    (hx : Bounded x) (hy : Bounded y) : StronglyMeasurable (translate μ N x y) := by
  have m : Measurable (fun z : Y × X => bin N (x z.2 + y z.1)) :=
    level_m _ ((hx.meas.comp measurable_snd).add (hy.meas.comp measurable_fst))
  exact price_sm (Kernel.const Y μ) (f := fun j i => bin N (x i + y j)) m

theorem translate_int (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    [IsProbabilityMeasure ν] (N : ℕ) (hx : Bounded x) (hy : Bounded y) :
    Integrable (translate μ N x y) ν := by
  refine Integrable.of_bound (translate_sm μ N hx hy).aestronglyMeasurable
    (H μ N x+1) (ae_of_all _ fun j => ?_)
  have nn : 0 ≤ translate μ N x y j := ((hx.shift (y j)).limited N).nonneg
  rw [Real.norm_of_nonneg nn]
  exact shift_bound hx _

theorem translated (hx : Bounded x) (hy : Bounded y) :
    (∫ j, translate μ N x y j ∂ν) ≤ H μ N x + 1 := by
  have h : ∀ j, translate μ N x y j ≤ H μ N x+1 := fun _ => shift_bound hx _
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (translate_int μ ν N hx hy) (integrable_const _) h

theorem compare (hx : Bounded x) (hy : Bounded y) :
    price (μ.prod ν) (fun z => level N x z.1 + level N y z.2) - H μ N x ≤
      information μ ν N x y + 2 := by
  unfold information
  linarith only [aggregate (μ := μ) (ν := ν) (N := N) hx hy,
    translated (μ := μ) (ν := ν) (N := N) hx hy]

variable (P : Measure S) [IsProbabilityMeasure P]

theorem H_int (κ : Kernel S X) [IsMarkovKernel κ] (N : ℕ) (hx : Bounded x) :
    Integrable (fun s => H (κ s) N x) P := by
  obtain ⟨B,b⟩ := hx.bounded
  obtain ⟨V,v⟩ := level_cover B N
  exact price_integrable κ (f := fun _ => level N x) P
    ((level_m _ hx.meas).comp measurable_snd) V (fun _ i => v _ (b i))

theorem information_int (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel S Y) [IsMarkovKernel κ] (N : ℕ) (hx : Bounded x) (hy : Bounded y) :
    Integrable (fun s => information μ (κ s) N x y) P := by
  have total : Integrable (fun s => H (μ.prod (κ s)) N (plus x y)) P := by
    simpa only [Kernel.prod_apply,Kernel.const_apply] using
      H_int P ((Kernel.const S μ).prod κ) N (hx.plus hy)
  refine total.sub (Integrable.of_bound
    ((translate_sm μ N hx hy).integral_kernel (κ := κ)).aestronglyMeasurable
    (H μ N x+1) (ae_of_all _ fun s => ?_))
  have nn : 0 ≤ ∫ j, translate μ N x y j ∂κ s :=
    integral_nonneg fun j => ((hx.shift (y j)).limited N).nonneg
  rw [Real.norm_of_nonneg nn]
  exact translated hx hy

end CutOverlaps.GateGrowth.General
end

/-! Taking expectations over the random law. Only the increments, not the individual laws, obey a lower bound. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

variable {D : ℝ} {E : Finset ℕ}
    (P : Measure S) [IsProbabilityMeasure P] (κ : Kernel S Y) [IsMarkovKernel κ]

theorem average_charge (hx : Bounded x) (hy : Bounded y)
    (inc : ∀ m ∈ E, d*F ≤ ∫ s, H (κ s) (m+F) y - H (κ s) m y ∂P)
    (charge : ∀ s, ∑ m ∈ E, (H (κ s) (m+F) y - H (κ s) m y) ≤
      (E.card:ℝ)*3 + D * (information μ (κ s) N x y + 2)) :
    (E.card:ℝ)*(d*F-3) ≤ D * ((∫ s, information μ (κ s) N x y ∂P) + 2) := by
  have i (m : ℕ) (_ : m ∈ E) :
      Integrable (fun s => H (κ s) (m+F) y - H (κ s) m y) P :=
    (H_int P κ (m+F) hy).sub (H_int P κ m hy)
  have j := information_int P μ κ N hx hy
  have k : Integrable (fun s => D * (information μ (κ s) N x y + 2)) P :=
    (j.add (integrable_const _)).const_mul D
  have pay := integral_mono (integrable_finset_sum E i) ((integrable_const _).add k) charge
  simp only [Pi.add_apply,integral_finset_sum E i,integral_add (integrable_const _) k,
    integral_const_mul,integral_add j (integrable_const _),integral_const,
    probReal_univ,one_smul] at pay
  have low := Finset.sum_le_sum inc
  rw [Finset.sum_const,nsmul_eq_mul] at low
  linarith only [low,pay]

end CutOverlaps.GateGrowth.General
end

/-! Comparing exact and finite independent sums costs at most two bits. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

namespace Draw

variable (a : Draw x N) (b : Draw y N)

theorem cost (μ : Measure X) [IsProbabilityMeasure μ] (hx : Bounded x) :
    GroupGain.cost (a.law μ) a.code = H μ N x :=
  cost_mp (a.mp μ) _ (hx.limited N) (a.agree _ le_rfl)

theorem scale (ν : Measure Y) [IsProbabilityMeasure ν] (hy : Bounded y) (le : m ≤ N) :
    GroupGain.H (b.law ν) m b.rep = H ν m y :=
  cost_mp (b.mp ν) (fun u => bin m (b.rep u)) (hy.limited m) (b.agree m le)

theorem split (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    [IsProbabilityMeasure ν] (hx : Bounded x) (hy : Bounded y) :
    joined (a.law μ) (b.law ν) a.code b.code =
      price (μ.prod ν) (fun z => level N x z.1 + level N y z.2) := by
  apply cost_mp ((a.mp μ).prod (b.mp ν)) _ (hx.split hy N)
  intro z
  exact congrArg₂ (· + ·) (a.agree _ le_rfl z.1) (b.agree _ le_rfl z.2)

theorem compare_sum (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    [IsProbabilityMeasure ν] (hx : Bounded x) (hy : Bounded y) :
    joined (a.law μ) (b.law ν) a.code b.code - GroupGain.cost (a.law μ) a.code ≤
      information μ ν N x y + 2 := by
  rw [a.split b μ ν hx hy,a.cost μ hx]
  exact compare hx hy

end Draw

end CutOverlaps.GateGrowth.General
end

/-! A bounded support hypothesis is needed only up to null sets. Modifying the readings on a null set does not change the entropy of a quantized sum or the conditional average. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

variable {x' : X → ℝ} {y' : Y → ℝ}

omit [IsProbabilityMeasure μ] in
theorem H_congr (hx : x =ᵐ[μ] x') (m : ℕ) : H μ m x = H μ m x' := by
  unfold H price
  refine integral_congr_ae ?_
  filter_upwards [hx] with i hi
  have he : {u | level m x u = level m x i} =ᵐ[μ] {u | level m x' u = level m x' i} := by
    apply eventuallyEq_set.mpr
    filter_upwards [hx] with u hu
    simp only [level,hi,hu]
  rw [Measure.real,measure_congr he]
  rfl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem information_congr (hx : x =ᵐ[μ] x') (hy : y =ᵐ[ν] y') (m : ℕ) :
    information μ ν m x y = information μ ν m x' y' := by
  have he : plus x y =ᵐ[μ.prod ν] plus x' y' := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
      Measure.quasiMeasurePreserving_snd.ae hy] with z hz hw
    exact congrArg₂ (·+·) hz hw
  unfold information
  rw [H_congr he m]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hy] with j hj
  apply H_congr
  filter_upwards [hx] with i hi
  exact congrArg₂ (·+·) hi hj

theorem bounded_version (hx : Measurable x) (B : ℝ) :
    ∃ x' : X → ℝ, Bounded x' ∧ ∀ i, |x i| ≤ B → x i = x' i := by
  let x' := fun i => max (-|B|) (min |B| (x i))
  refine ⟨x',⟨measurable_const.max (measurable_const.min hx),|B|,fun i => ?_⟩,?_⟩
  · exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self (abs_nonneg _)) (min_le_left _ _)⟩
  intro i hi
  have h := abs_le.mp (hi.trans (le_abs_self B))
  exact (by rw [min_eq_right h.2,max_eq_right h.1] : x i = max (-|B|) (min |B| (x i)))

end CutOverlaps.GateGrowth.General
end

/-! Charge the selected scales simultaneously for each law. In particular no measurable selection of grids or payments is required. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

open DistinctPressure.PacketGain.Clock

variable {η : ℝ} {A e : ℕ} {U E : Finset ℕ}

theorem Draw.charge (a : Draw x N) (b : Draw y N) (hx : Bounded x) (hy : Bounded y)
    (M : Step.Margins (period F) 1 η 1) (pe : 0 < η) (fit : room M A e)
    (sub : U ⊆ Finset.range (N+1))
    (det : ∀ u ∈ U, M.K + A + 1 ≤ N-u ∧
      η ≤ Step.contrast (a.law μ) a.code (2^(N-u)))
    (ran : E ⊆ Finset.range N)
    (orig : ∀ m ∈ E, (J ≤ m ∧ m+F ≤ N) ∧ ∃ u ∈ U, m = u+A) :
    ∑ m ∈ E, (H ν (m+F) y - H ν m y) ≤
      (E.card:ℝ)*3 + multiplier 1 F M.gain * ((F+e:ℕ):ℝ) *
        (information μ ν N x y + 2) := by
  let pay := fun m => payment (a.law μ) (b.law ν) a.code b.rep N m (F+e)
  have each (m) (hm : m ∈ E) :
      H ν (m+F) y - H ν m y ≤ 3 + multiplier 1 F M.gain * pay m := by
    obtain ⟨⟨_,bound⟩,u,hu,rfl⟩ := orig m hm
    have := Finset.mem_range.mp (sub hu)
    obtain ⟨level,signal⟩ := det u hu
    rw [← b.scale ν hy bound,← b.scale ν hy (by omega : u+A ≤ N)]
    exact charged (a.law μ) (b.law ν) a.code b.rep M pe fit (by omega) (by omega) signal
  have h := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at h
  refine h.trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (multiplier_nn _ _ (M.gain_pos pe))
  calc
    ∑ m ∈ E, pay m ≤ ∑ m ∈ Finset.range N, pay m :=
      Finset.sum_le_sum_of_subset_of_nonneg ran (fun _ _ _ => payment_nn _ _ _ _ _ _ _)
    _ ≤ ((F+e:ℕ):ℝ) * (joined (a.law μ) (b.law ν) a.code b.code -
        GroupGain.cost (a.law μ) a.code) := payments _ _ _ b.rep N (F+e)
    _ ≤ _ := mul_le_mul_of_nonneg_left (a.compare_sum b μ ν hx hy) (by positivity)

end CutOverlaps.GateGrowth.General
end

/-! The constants survive arbitrary changes in the law, sample spaces and diameters after the terminal scale has been chosen. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

open DistinctPressure.PacketGain.Clock

theorem core (hd : 0 < d) (hb : 0 < δ) :
    ∀ᶠ F : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ J : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
        (P : Measure S) [IsProbabilityMeasure P] (κ : Kernel S Y) [IsMarkovKernel κ]
        (μ : Measure X) [IsProbabilityMeasure μ] (x : X → ℝ) (y : Y → ℝ),
        Bounded x → Bounded y →
        (∀ m : ℕ, J ≤ m → m ≤ N-F →
          d*F ≤ ∫ s, H (κ s) (m+F) y - H (κ s) m y ∂P) →
        H μ N x ≤ (1-δ)*N → c*N ≤ ∫ s, information μ (κ s) N x y ∂P := by
  obtain ⟨f,hf⟩ := exists_nat_gt (3/d)
  filter_upwards [eventually_ge_atTop f,eventually_ge_atTop 1] with F big live
  have pay : 0 < d*F-3 := by
    rw [sub_pos,mul_comm]
    exact (div_lt_iff₀ hd).mp (hf.trans_le (Nat.cast_le.mpr big))
  let η := δ * Real.log 2 / 4
  have pos : 0 < η := div_pos (mul_pos hb (Real.log_pos (by norm_num))) (by norm_num)
  obtain ⟨M⟩ := Step.margins (period_pos F) one_pos pos 1
  obtain ⟨A,e,fit⟩ := has_room M
  let D := multiplier 1 F M.gain * ((F+e:ℕ):ℝ)
  have dp : 0 < D := by
    unfold D multiplier
    have := Step.reward_pos one_pos (M.gain_pos pos)
    have : 0 < F := live
    positivity
  let c := η*(d*F-3)/(2*D)
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (2/c)
  refine ⟨c,cp,?_⟩
  intro J
  filter_upwards [allowance J F pos hd,Step.detected.{0} hb (M.K+A+1),
    eventually_ge_atTop n] with N budget detect big
  intro S X Y _ _ _ P _ κ _ μ _ x y hx hy inc low
  let a := hx.draw N
  let b := hy.draw N
  rw [← a.cost μ hx] at low
  obtain ⟨U,sub,many,det⟩ := detect (a.law μ) a.code low
  have budget' : (J:ℝ)+F ≤ η*N := by
    have nn : 0 ≤ 4*(η*d/8)/d*N := by positivity
    linarith only [budget,nn]
  obtain ⟨E,ran,card,orig⟩ := window budget' sub
    (by unfold η; linarith only [many]) (K := M.K) (A := A) (fun u hu => (det u hu).1)
  have tested (m : ℕ) (hm : m ∈ E) :
      d*F ≤ ∫ s, H (κ s) (m+F) y - H (κ s) m y ∂P := by
    obtain ⟨lo,hi⟩ := (orig _ hm).1
    exact inc _ lo (by omega)
  have gain := average_charge (μ := μ) (N := N) (D := D) P κ hx hy tested
    (fun _ => a.charge b hx hy M pos fit sub det ran orig)
  have paid := (mul_le_mul_of_nonneg_right card pay.le).trans gain
  have absorb : 2 ≤ c*N := by
    rw [mul_comm]
    exact ((div_lt_iff₀ cp).mp (hn.trans_le (Nat.cast_le.mpr big))).le
  have eq : 2*D*(c*N) = η*N*(d*F-3) := by unfold c; field_simp
  apply le_of_mul_le_mul_left _ dp
  linarith only [paid,eq,mul_le_mul_of_nonneg_left absorb dp.le]

end CutOverlaps.GateGrowth.General
end

/-! Lemma 4.6.2. A random probability law is a Markov kernel. The independent drawing of X is implemented by a product measure within each environment. The support bounds may depend on N. -/

noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CutOverlaps.GateGrowth.General
open Cells Phase GroupGain

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {P : Measure S} [IsProbabilityMeasure P]
  {x : X → ℝ} {y : Y → ℝ} {N F m J : ℕ} {d δ : ℝ}

theorem random_laws (hd : 0 < d) (hδ : 0 < δ) :
    ∀ᶠ F : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ J : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {S : Type*} [MeasurableSpace S]
        (P : Measure S) [IsProbabilityMeasure P] (β : Kernel S ℝ) [IsMarkovKernel β]
        (μ : Measure ℝ) [IsProbabilityMeasure μ],
        (∃ B : ℝ, ∀ᵐ x ∂μ, |x| ≤ B) →
        (∃ B : ℝ, ∀ᵐ s ∂P, ∀ᵐ y ∂β s, |y| ≤ B) →
        (∀ m : ℕ, J ≤ m → m ≤ N-F →
          d*F ≤ ∫ s, H (β s) (m+F) id - H (β s) m id ∂P) →
        H μ N id ≤ (1-δ)*N → c*N ≤ ∫ s, information μ (β s) N id id ∂P := by
  filter_upwards [core hd hδ] with F base
  obtain ⟨c,cp,run⟩ := base
  refine ⟨c,cp,?_⟩
  intro J
  filter_upwards [run J] with N ready
  intro S _ P _ β _ μ _ boundX boundY rich low
  obtain ⟨B,hB⟩ := boundX
  obtain ⟨C,hC⟩ := boundY
  obtain ⟨x,hx,ex⟩ := bounded_version (x := id) measurable_id B
  obtain ⟨y,hy,ey⟩ := bounded_version (x := id) measurable_id C
  have ax : id =ᵐ[μ] x := hB.mono ex
  have ay : ∀ᵐ s ∂P, id =ᵐ[β s] y := hC.mono fun _ h => h.mono ey
  have old (m : ℕ) (a : J ≤ m) (b : m ≤ N-F) :
      d*F ≤ ∫ s, H (β s) (m+F) y - H (β s) m y ∂P := by
    refine (rich _ a b).trans_eq (integral_congr_ae ?_)
    filter_upwards [ay] with s hs
    exact congrArg₂ (· - ·) (H_congr hs _) (H_congr hs _)
  rw [H_congr ax N] at low
  refine (ready P β μ x y hx hy old low).trans_eq (integral_congr_ae ?_)
  filter_upwards [ay] with s hs
  exact (information_congr ax hs N).symm

end CutOverlaps.GateGrowth.General
end
