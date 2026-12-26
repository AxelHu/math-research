import CutOverlaps.JunctionPacking
import CutOverlaps.JunctionSavings
import CutOverlaps.JunctionTestPrice
import CutOverlaps.RotationAnnulus
import CutOverlaps.RotationCopies
import CutOverlaps.RotationRecord

/-! Record both the multiplicities/rotation class and the
censored whole block at every slot of a word of length t*a. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor
variable {K : Type*} [Fintype K] {s : A → RatioMark K}

def slot (w : Word A (t*a)) (i : Fin t) : Word A a :=
  fun j => w (finProdFinEquiv (i,j))

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem slot_block (x : Path A) (i : Fin t) (a : ℕ) :
    slot (block 0 (t*a) x) i = block 0 a (shift ((i.val*a:ℕ):ℤ) x) := by
  funext j
  change x ((0:ℤ) + (↑(j.val + a*i.val : ℕ):ℤ)) =
    x ((0:ℤ) + j.val + (↑(i.val*a:ℕ):ℤ))
  congr 1
  push_cast
  ring

def summary (s : A → RatioMark K) (D : Finset (Word A a)) (w : Word A (t*a)) (i : Fin t) :=
  (key s (List.ofFn (slot w i)), mask D (slot w i))

def dropped (D : Finset (Word A a)) := censored (Scheme.raw A a) D

def initial (s : A → RatioMark K) (D : Finset (Word A a)) (t : ℕ) :=
  (Scheme.raw A (t*a)).post (summary (t := t) s D)

theorem initial_read (s : A → RatioMark K) (D : Finset (Word A a)) (t : ℕ)
    (x : Path A) (i : Fin t) :
    initial s D t x i = ((xi s a).pair (dropped D)) (shift ((i.val*a:ℕ):ℤ) x) := by
  change (key s (List.ofFn (slot (block 0 (t*a) x) i)),mask D (slot (block 0 (t*a) x) i)) =
    (key s (chunk a (shift ((i.val*a:ℕ):ℤ) x)),mask D (block 0 a (shift ((i.val*a:ℕ):ℤ) x)))
  rw [slot_block,Scheme.letters]

theorem raw_finite (c : FiniteCost p.μ (letter A)) (a : ℕ) :
    FiniteCost p.μ (Scheme.raw A a) := by
  refine (finer (Y := Scheme.raw A a) (WordInfo.finite c a) ?_).1
  filter_upwards with x
  filter_upwards with y
  intro e
  change chunk a y = chunk a x at e
  rw [←Scheme.letters,←Scheme.letters] at e
  exact List.ofFn_injective e

theorem dropped_zero (c : FiniteCost p.μ (letter A)) (a : ℕ) :
    Tendsto (fun D : Finset (Word A a) => H p.μ (dropped D)) atTop (𝓝 0) :=
  censor_limit (raw_finite c a)

end CutOverlaps.History.Junction.Ledger
end

/-! The sum of the single-block costs controls the whole history
even for arbitrarily dependent successive slots. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor
variable {K : Type*} [Fintype K] {s : A → RatioMark K}

def unit_cost (p : Law A) (s : A → RatioMark K) (D : Finset (Word A a)) :=
  H p.μ (xi s a) + H p.μ (dropped D)

theorem initial_cost (c : FiniteCost p.μ (letter A)) (s : A → RatioMark K)
    (D : Finset (Word A a)) (t : ℕ) :
    FiniteCost p.μ (initial s D t) ∧ H p.μ (initial s D t) ≤ t * unit_cost p s D := by
  let X := (xi s a).pair (dropped D)
  let F := fun i : Fin t => X.pull (p.moves (i.val*a)).measurable
  have b := combined (xi_finite c s a) (censor_finite (raw_finite c a) D)
  have e := vector_bound (μ := p.μ) (u := unit_cost p s D) F
    (fun i => cost_pull (p.moves (i.val*a)) b.1)
    (fun i => le_trans (h_pull (p.moves (i.val*a)) X).le b.2)
  have f := finer (Y := initial s D t) e.1 <| Eventually.of_forall fun x =>
    Eventually.of_forall fun y h => funext fun i =>
    (initial_read s D t y i).trans ((congrFun h i).trans (initial_read s D t x i).symm)
  exact ⟨f.1,f.2.trans e.2⟩

theorem unit_limit (c : FiniteCost p.μ (letter A)) (s : A → RatioMark K) (a : ℕ) :
    Tendsto (fun D : Finset (Word A a) => unit_cost p s D) atTop (𝓝 (H p.μ (xi s a))) := by
  simpa only [unit_cost,add_zero] using (dropped_zero c a).const_add (H p.μ (xi s a))

end CutOverlaps.History.Junction.Ledger
end

/-! Weighted entropy comparison in bits. The discarded law and
the retained law need not arise by restricting to measurable events. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {Ω Δ I J Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Report Ω I}
variable [Countable I]

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {P : ℝ}

omit [Countable I] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem component_finite (c : FiniteCost μ X)
    (pos : 0 < P) (h : ENNReal.ofReal P • ν ≤ μ) :
    Integrable (info μ X) ν :=
  (Integrable.smul_measure c ENNReal.ofReal_ne_top).mono_measure (Views.dominated pos h)

theorem component_cost (c : FiniteCost μ X)
    (pos : 0 < P) (h : ENNReal.ofReal P • ν ≤ μ) :
    FiniteCost ν X ∧ H ν X ≤ ∫ x, info μ X x ∂ν := by
  have ac : ν ≪ μ := (Measure.absolutelyContinuous_of_le (Views.dominated pos h)).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left _)
  have a : ∀ᵐ x ∂ν, 0 < mass μ X (X x) := ac.ae_le (live μ X)
  exact predict (nn μ X) (total μ X) (component_finite c pos h)
    (a.mono fun _ hx => ⟨hx,rfl⟩)

theorem weighted (c : FiniteCost μ X) (pos : 0 < P) (h : ENNReal.ofReal P • ν ≤ μ) :
    P * H ν X ≤ H μ X := by
  have e := integral_mono_measure (f := info μ X) h (ae_of_all _ fun _ => bits_nn μ X _) c
  rw [integral_smul_measure,ENNReal.toReal_ofReal pos.le,smul_eq_mul] at e
  exact (mul_le_mul_of_nonneg_left (component_cost c pos h).2 pos.le).trans e

end CutOverlaps.History.Junction.Ledger
end

/-! Rejoining a retained sample with the remainder costs at
most one bit. The retained fraction may depend on the whole word. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {Ω Δ I J Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Report Ω I}
variable [Countable I]

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {P : ℝ}

theorem component_upper (c : FiniteCost μ X)
    (pos : 0 < P) (h : ENNReal.ofReal P • ν ≤ μ) :
    (∫ x, info μ X x ∂ν) ≤ H ν X + bits P := by
  have b := component_cost c pos h
  have u : ∀ᵐ x ∂ν, info μ X x ≤ info ν X x + bits P := by
    filter_upwards [live ν X] with x hx
    have e := ENNReal.toReal_mono (measure_ne_top _ _) (h (X.fibre (X x)))
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal pos.le] at e
    rw [add_comm,info,info,←bits_mul pos hx]
    exact bits_le (mul_pos pos hx) e
  apply (integral_mono_ae (component_finite c pos h) (b.1.add (integrable_const _)) u).trans_eq
  rw [integral_add' b.1 (integrable_const _),integral_const,probReal_univ,one_smul]
  rfl

theorem flag_bound (pos : 0 ≤ P) (ub : P ≤ 1) :
    P * bits P + (1-P) * bits (1-P) ≤ 1 := by
  have h {x : ℝ} (nn : 0 ≤ x) (le : x ≤ 1) :
      x * bits x ≤ x + (1/2-x) / Real.log 2 := by
    have e := gibbs_atom nn le (by norm_num : (0:ℝ) ≤ 1/2) (fun _ => by norm_num)
    have b : bits (1/2) = 1 := by
      rw [bits,one_div,Real.log_inv,neg_neg,div_self log_two_pos.ne']
    rwa [show bits 1 = 0 by simp [bits],sub_zero,b,mul_one,one_mul] at e
  apply (add_le_add (h pos ub) (h (sub_nonneg.mpr ub) (sub_le_self _ pos))).trans_eq
  ring

variable {τ : Measure Ω} [IsProbabilityMeasure τ]

theorem join_price (c : FiniteCost μ X) (pos : 0 < P) (ub : P < 1)
    (eq : μ = ENNReal.ofReal P • ν + ENNReal.ofReal (1-P) • τ) :
    H μ X ≤ P * H ν X + (1-P) * H τ X + 1 := by
  have u : ENNReal.ofReal P • ν ≤ μ := by rw [eq]; exact Measure.le_add_right le_rfl
  have v : ENNReal.ofReal (1-P) • τ ≤ μ := by rw [eq]; exact Measure.le_add_left le_rfl
  have q := sub_pos.mpr ub
  have i := component_finite c pos u
  have j := component_finite c q v
  have e : H μ X = P * (∫ x, info μ X x ∂ν) + (1-P) * (∫ x, info μ X x ∂τ) := by
    unfold H
    conv_lhs => arg 1; rw [eq]
    rw [integral_add_measure (i.smul_measure ENNReal.ofReal_ne_top)
      (j.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal pos.le,ENNReal.toReal_ofReal q.le,smul_eq_mul,smul_eq_mul]
  rw [e]
  have a := mul_le_mul_of_nonneg_left (component_upper c pos u) pos.le
  have b := mul_le_mul_of_nonneg_left (component_upper c q v) q.le
  linarith only [a,b,flag_bound pos.le ub.le]

end CutOverlaps.History.Junction.Ledger
end

/-! Passing from countable reports to finite histories on
the retained sample, with the same bit normalization. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {Ω Δ I J Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Δ]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Report Ω I}
variable [Countable I]

omit [IsProbabilityMeasure μ] in
theorem finite_pull_iff {ν : Measure Δ} {f : Δ → Ω}
    (h : MeasurePreserving f ν μ) (X : Report Ω I) :
    FiniteCost ν (X.pull h.measurable) ↔ FiniteCost μ X := by
  rw [FiniteCost,show info ν (X.pull h.measurable) = info μ X ∘ f
    from funext (info_pull h X)]
  exact h.integrable_comp (info_m μ X).aestronglyMeasurable

def cells (X : Report Ω I) (h : (Set.range X.read).Finite) :=
  Cells.byLabel X.read X.row h

omit [Countable I] in
theorem cells_eq (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Report Ω I)
    (h : (Set.range X.read).Finite) :
    Cells.entropy μ univ (cells X h) (Cells.blank Ω) = H μ X := by
  rw [Cells.entropy,setIntegral_univ,H]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Cells.score,Cells.pointCost,Cells.pair_unit,Cells.blank_at,univ_inter,
    probReal_univ,show bits 1 = 0 by simp [bits],sub_zero]
  rfl

variable {ν : Measure Δ} [IsProbabilityMeasure ν] {f : Δ → Ω} {P : ℝ}

theorem transfer (c : FiniteCost μ X)
    (pos : 0 < P) (m : Measurable f) (h : (ENNReal.ofReal P • ν).map f ≤ μ) :
    P * H ν (X.pull m) ≤ H μ X := by
  haveI : IsProbabilityMeasure (ν.map f) := Measure.isProbabilityMeasure_map m.aemeasurable
  have hp : MeasurePreserving f ν (ν.map f) := ⟨m,rfl⟩
  rw [Measure.map_smul] at h
  rw [h_pull hp]
  exact weighted c pos h

end CutOverlaps.History.Junction.Ledger
end

/-! A finite sample may be obtained by arbitrary randomization.
Only its weighted marginal on the source words is used. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

open Layer
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {w : Ω → Word A n} {P : ℝ}

def readout (f : Word A n → I) : Report (Word A n) I where
  read := f
  row _ := (Set.to_countable _).measurableSet

def labels (m : Measurable w) (l : (Set.range w).Finite) (f : Word A n → I) :=
  cells ((readout f).pull m) (by
    change (Set.range (f ∘ w)).Finite
    rw [Set.range_comp]
    exact l.image f)

theorem labels_at (m : Measurable w) (l : (Set.range w).Finite) (f : Word A n → I) (x y : Ω) :
    y ∈ (labels m l f).atPoint x ↔ f (w y) = f (w x) := Iff.rfl

omit [MeasurableSingletonClass A] [Countable A] in
theorem source_map (p : Law A) (n : ℕ) : MeasurePreserving (block 0 n) p.μ (source p n) :=
  ⟨measurable_block 0 n,rfl⟩

variable [Countable I]

theorem labels_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : Measurable w) (l : (Set.range w).Finite) (f : Word A n → I) :
    Cells.entropy μ univ (labels m l f) (Cells.blank Ω) = H (μ.map w) (readout f) := by
  rw [labels,cells_eq]
  exact h_pull (show MeasurePreserving w μ (μ.map w) from ⟨m,rfl⟩) (readout f)

theorem retained (m : Measurable w) (l : (Set.range w).Finite)
    (pos : 0 < P) (h : (ENNReal.ofReal P • μ).map w ≤ source p n)
    {f : Word A n → I} (c : FiniteCost p.μ ((Scheme.raw A n).post f)) :
    P * Cells.entropy μ univ (labels m l f) (Cells.blank Ω) ≤
      H p.μ ((Scheme.raw A n).post f) := by
  have t := source_map p n
  have i := (finite_pull_iff t (readout f)).mp c
  rw [labels,cells_eq]
  exact (transfer i pos m h).trans_eq (h_pull t (readout f)).symm

end CutOverlaps.History.Junction.Ledger
end

/-! The root includes every exceptional slot verbatim.
Its weighted total cost is bounded before any sample restrictions
are imposed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Orbit Rotor
variable {K : Type*} [Fintype K] {s : A → RatioMark K}

open Layer Cells
variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {w : Ω → Word A (t*a)} {P : ℝ} {D : Finset (Word A a)}
variable {W R : Cells Ω} {X : J → Ω → ℝ}

theorem root_price (c : FiniteCost p.μ (letter A))
    (m : Measurable w) (l : (Set.range w).Finite)
    (pos : 0 < P) (h : (ENNReal.ofReal P • μ).map w ≤ source p (t*a))
    (s : A → RatioMark K) (D : Finset (Word A a)) :
    P * entropy μ univ (labels m l (summary s D)) (blank Ω) ≤ t * unit_cost p s D := by
  have b := initial_cost c s D t
  exact (retained m l pos h (f := summary s D) b.1).trans b.2

theorem keys_known {m : Measurable w} {l : (Set.range w).Finite}
    (given : R.refines (labels m l (summary s D))) (i : Fin t) (x y : Ω) (h : y ∈ R.atPoint x) :
    key s (List.ofFn (slot (w y) i)) = key s (List.ofFn (slot (w x) i)) :=
  congrArg Prod.fst (congrFun ((labels_at m l (summary s D) x y).mp (given x h)) i)

theorem masks_known {m : Measurable w} {l : (Set.range w).Finite}
    (given : R.refines (labels m l (summary s D))) (i : Fin t) (x y : Ω) (h : y ∈ R.atPoint x) :
    mask D (slot (w y) i) = mask D (slot (w x) i) :=
  congrArg Prod.snd (congrFun ((labels_at m l (summary s D) x y).mp (given x h)) i)

end CutOverlaps.History.Junction.Ledger
end

/-! Read the original spelling length under an arbitrary law on
words. The use of a path extension entails no constraint on the law. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {S : Similarities A E}

open Layer
variable (c : WordCode p S N) {ν : Measure (Word A n)} [IsProbabilityMeasure ν] {P : ℝ}

def spelling (A : Type*) [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (n : ℕ) := readout (List.ofFn (n := n) (α := A))

def count (n : ℕ) := (spelling A n).post fun l => (c.serial l).length

theorem report_ext {I Ω : Type*} [MeasurableSpace Ω] {X Y : Report Ω I}
    (e : ∀ x, X x = Y x) : X = Y := by
  cases X
  cases Y
  congr 1
  exact funext e

theorem spell_pull (A : Type*) [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (n : ℕ) :
    (spelling A n).pull (measurable_block 0 n) = reading A n :=
  report_ext (Scheme.letters n)

theorem count_pull (n : ℕ) :
    (count c n).pull (measurable_block 0 n) = c.size n :=
  report_ext fun x => congrArg (fun l => (c.serial l).length) (Scheme.letters n x)

theorem word_cost (cost : FiniteCost p.μ (letter A)) (n : ℕ) :
    FiniteCost (source p n) (spelling A n) := by
  rw [←finite_pull_iff (source_map p n),spell_pull]
  exact WordInfo.finite cost n

theorem spelling_finer (cost : FiniteCost ν (spelling A n))
    {I : Type*} [Countable I] (f : Word A n → I) :
    FiniteCost ν (readout f) ∧ H ν (readout f) ≤ H ν (spelling A n) :=
  finer cost <| Eventually.of_forall fun _ => Eventually.of_forall fun _ h =>
    congrArg f (List.ofFn_injective h)

theorem count_price (n : ℕ) :
    FiniteCost (source p n) (count c n) ∧ H (source p n) (count c n) * Real.log 2 ≤ c.cap n := by
  rw [←finite_pull_iff (source_map p n),←h_pull (source_map p n),count_pull]
  exact c.length_price n

end CutOverlaps.History.Junction.Ledger
end

/-! Once the exceptional value is known, a slot needs at most
one vector for each ordinary choice and one fallback vector.
No support bound on the input alphabet is required. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

open CutOverlaps.Dictionary.MetricCode
variable {Ω I J : Type*} [MeasurableSpace Ω] {R : Cells Ω}
variable {D : Finset I} {B : Ω → Fin t → I} {X : J → Ω → ℝ}

def pick (D : Finset I) (i : I) : Option D :=
  if h : i ∈ D then some ⟨i,h⟩ else none

def restore (x : I) : Option D → I
  | some i => i.val
  | none => x

theorem recover {x y : I} (e : mask D y = mask D x) :
    restore (D := D) x (pick D y) = y := by
  by_cases h : y ∈ D
  · simp [pick,h,restore]
  by_cases g : x ∈ D
  · simp [mask,g,h] at e
  simp [mask,g,h] at e
  simp [pick,h,restore,←e]

theorem choices_code
    (seen : ∀ i x y, y ∈ R.atPoint x → mask D (B y i) = mask D (B x i))
    (pay : ∀ x, ∃ g : Fin t → I → J → ℝ, ∀ y ∈ R.atPoint x,
      (fun j => X j y) = ∑ i, g i (B y i)) :
    Copies.coded R X (Fin t × Option D) := by
  intro C hc
  obtain ⟨x,rfl⟩ := R.represented hc
  obtain ⟨g,e⟩ := pay x
  refine ⟨fun j => g j.1 (restore (B x j.1) j.2),?_⟩
  intro y hy
  let f := fun i => (i,pick D (B y i))
  refine ⟨Finset.univ.image f,?_⟩
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  rw [Finset.sum_image inj.injOn,e y hy]
  exact Finset.sum_congr rfl fun i _ => congrArg (g i) (recover (seen i x y hy)).symm

theorem choices_number
    (h : Copies.coded R X (Fin t × Option D)) :
    Copies.coded R X (Fin (t * (D.card+1))) := by
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_coe]
    using Annulus.enumerate h

end CutOverlaps.History.Junction.Ledger
end

/-! The original spelling length has uniformly controlled average
on every sublaw of the word process. The deviation term is computed
under the full source, even for nonintegral thinning. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {S : Similarities A E}

open Layer
variable (c : WordCode p S N) {ν : Measure (Word A n)} [IsProbabilityMeasure ν] {P : ℝ}

def chars (n : ℕ) (w : Word A n) := (count c n w : ℝ)

theorem chars_at (x : Path A) (n : ℕ) :
    chars c n (block 0 n x) = (c.size n x : ℝ) := by
  change ((c.serial (List.ofFn (block 0 n x))).length : ℝ) =
    ((c.serial (chunk n x)).length : ℝ)
  rw [Scheme.letters]

theorem chars_integrable (n : ℕ) : Integrable (chars c n) (source p n) := by
  have m : Measurable (chars c n) := measurable_of_countable _
  have h : Integrable (chars c n ∘ block 0 n) p.μ :=
    (c.length_integrable n).congr (Eventually.of_forall fun x => (chars_at c x n).symm)
  exact ((source_map p n).integrable_comp m.aestronglyMeasurable).mp h

omit [IsProbabilityMeasure ν] in
theorem chars_dom (pos : 0 < P) (h : ENNReal.ofReal P • ν ≤ source p n) :
    Integrable (chars c n) ν :=
  ((chars_integrable c n).smul_measure ENNReal.ofReal_ne_top).mono_measure (Views.dominated pos h)

theorem chars_mean (pos : 0 < P) (h : ENNReal.ofReal P • ν ≤ source p n) :
    P * ((∫ x, chars c n x ∂ν) / n) ≤ P * c.mean + deviation c n := by
  let z := fun x => |chars c n x / n - c.mean|
  have zm : Measurable z := measurable_of_countable _
  have i := ((chars_integrable c n).div_const (n:ℝ)).sub (integrable_const c.mean)
  have h1 := integral_mono_measure (f := z) h (ae_of_all _ fun _ => abs_nonneg _) i.abs
  rw [integral_smul_measure,ENNReal.toReal_ofReal pos.le,smul_eq_mul,source,integral_map
    (measurable_block 0 n).aemeasurable zm.aestronglyMeasurable] at h1
  have e : (∫ x, z (block 0 n x) ∂p.μ) = deviation c n := by simp only [z,chars_at,deviation]
  rw [e] at h1
  have j := (chars_dom c pos h).div_const (n:ℝ)
  have k : Integrable z ν := (j.sub (integrable_const _)).abs
  have le (x) : chars c n x / n ≤ c.mean + z x := by
    unfold z
    linarith only [le_abs_self (chars c n x / n - c.mean)]
  have h2 := integral_mono j ((integrable_const c.mean).add k) le
  rw [integral_div,integral_add' (integrable_const _) k,integral_const,probReal_univ,one_smul] at h2
  exact (mul_le_mul_of_nonneg_left h2 pos.le).trans <| by
    rw [mul_add]
    exact add_le_add le_rfl h1

end CutOverlaps.History.Junction.Ledger
end

/-! A bound in terms of spelling length for any probability law
on length-n words. Only the law of those n letters matters. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {S : Similarities A E}

open Layer
variable (c : WordCode p S N) {ν : Measure (Word A n)} [IsProbabilityMeasure ν] {P : ℝ}

theorem spell_price (u : 0 < N) (i : Integrable (fun x => (count c n x : ℝ)) ν)
    (q : FiniteCost ν (count c n)) :
    H ν (spelling A n) * Real.log 2 ≤ H ν (count c n) * Real.log 2 +
      Real.log (2*N) * ∫ x, (count c n x : ℝ) ∂ν := by
  obtain ⟨x,_⟩ := (show ∀ᵐ _x ∂p.μ, True from Eventually.of_forall fun _ => trivial).exists
  letI : Nonempty A := ⟨x 0⟩
  let f : Word A n → Path A := extend
  let τ := ν.map f
  have m : Measurable f := measurable_of_countable _
  haveI : IsProbabilityMeasure τ := Measure.isProbabilityMeasure_map m.aemeasurable
  have b : MeasurePreserving (block 0 n) τ ν := by
    refine ⟨measurable_block _ _,?_⟩
    unfold τ
    rw [Measure.map_map (measurable_block _ _) m,show block 0 n ∘ f = id from
      funext fun w => read_extend w,Measure.map_id]
  have src : count c n ∘ block 0 n = fun x => c.size n x :=
    congrArg Report.read (count_pull c n)
  have im : Measurable (fun x => (count c n x : ℝ)) := measurable_of_countable _
  have ip : Integrable (fun x => (c.size n x:ℝ)) τ := by
    simpa only [Function.comp_def,show ∀ x, count c n (block 0 n x) = c.size n x
      from fun x => congrFun src x] using b.integrable_comp_of_integrable i
  have qp := cost_pull b q
  have es := h_pull b (spelling A n)
  have ec := h_pull b (count c n)
  rw [count_pull] at qp ec
  rw [spell_pull] at es
  have e : (∫ y, (count c n y : ℝ) ∂ν) = ∫ x, (c.size n x : ℝ) ∂τ := by
    have l := integral_map (μ := τ) b.measurable.aemeasurable im.aestronglyMeasurable
    rw [b.map_eq] at l
    simpa only [show ∀ x, count c n (block 0 n x) = c.size n x
      from fun x => congrFun src x] using l
  rw [←es,←ec,e]
  exact c.size_price u n ip qp

end CutOverlaps.History.Junction.Ledger
end

/-! Equality of initial keys controls the full constrained
action, without choosing coordinates in the normal space. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells
open scoped RealInnerProductSpace
variable {A K : Type*} [Fintype K] {s : A → RatioMark K}
variable {F : Plane K} {c : A → Space K}

def Still (s : A → RatioMark K) (F : Plane K) :=
  ∀ U ∈ CompactTurn.kernel s, ∀ z ∈ Fᗮ, U z = z

variable {x y : Path A}

def sameKey (s : A → RatioMark K) (a : ℕ) (x y : Path A) :=
  key s (List.ofFn (block 0 a x)) = key s (List.ofFn (block 0 a y))

theorem sameKey.ratio (h : sameKey s a x y) :
    (multiply s a x).ratio = (multiply s a y).ratio := by
  rw [←Shuffle.product_path,←Shuffle.product_path,Shuffle.ratio,Shuffle.ratio]
  exact ((key_iff.mp h).1.map _).prod_eq

theorem sameKey.turn (h : sameKey s a x y) (still : Still s F)
    {z : Space K} (hz : z ∈ Fᗮ) :
    (multiply s a x).unitaryPart z = (multiply s a y).unitaryPart z := by
  rw [←Shuffle.product_path,←Shuffle.product_path,Shuffle.turn,Shuffle.turn]
  let U := Shuffle.rotation s (List.ofFn (block 0 a x))
  let V := Shuffle.rotation s (List.ofFn (block 0 a y))
  have e : (U⁻¹ * V) z = z := still _ (key_iff.mp h).2 _ hz
  calc
    U z = U ((U⁻¹ * V) z) := congrArg U e.symm
    _ = (U * (U⁻¹ * V)) z := rfl
    _ = V z := by rw [mul_inv_cancel_left]

theorem visible_reads (v : invariant s F) (n : ℕ) (x : Path A)
    {z : Space K} (hz : z ∈ Fᗮ) :
    multiply (visible s F) n x z = (multiply s n x).unitaryPart z := by
  induction n generalizing z with
  | zero => exact (unitary_id z).symm
  | succ n ih =>
    have fix : perpendicular F z = z := Submodule.starProjection_eq_self_iff.mpr hz
    have e := split_plane F z
    rw [fix,add_eq_left] at e
    change multiply (visible s F) n x (visible s F (x n) z) =
      (multiply s n x * s (x n)).unitaryPart z
    rw [visible_apply,fix,e,add_zero,compose_unitary]
    exact ih (inv_orthogonal v _ z hz)

theorem sameKey.axis (h : sameKey s a x y) (v : invariant s F) (still : Still s F) :
    multiply (Record.axis s F) a x = multiply (Record.axis s F) a y := by
  apply AddMonoidHom.ext
  intro z
  have e (u : Path A) : multiply (Record.axis s F) a u z =
      (multiply s a u).ratio • multiply (visible s F) a u z := by
    rw [RatioMark.ratio_word]
    exact Similarity.action (fun i => (s i).ratio) (visible s F) a u z
  refine (e x).trans (Eq.trans ?_ (e y).symm)
  rw [h.ratio]
  have p : perpendicular F z ∈ Fᗮ := Fᗮ.starProjection_apply_mem z
  rw [←split_plane F z,map_add,map_add,visible_reads v a x p,visible_reads v a y p,
    visible_fixed _ a x (F.starProjection_apply_mem z),
    visible_fixed _ a y (F.starProjection_apply_mem z),h.turn still p]

end CutOverlaps.History.Junction.Ledger
end

/-! Uniform discard bound for a thinned word law. This includes
thinnings for which identical words are only partly discarded. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Ledger
open Report
variable {m n k a b t j N : ℕ} {u v ε δ : ℝ}

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
variable {p : Law A}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
variable {S : Similarities A E}

open Layer
variable (c : WordCode p S N) {ν : Measure (Word A n)} [IsProbabilityMeasure ν] {P : ℝ}

theorem thinned (u : 0 < N) (pos : 0 < P) (h : ENNReal.ofReal P • ν ≤ source p n) :
    P * H ν (spelling A n) / n ≤ P * waste c + overhead c n := by
  have b := count_price c n
  have e := spell_price c u (chars_dom c pos h) (component_cost b.1 pos h).1
  have l := (mul_le_mul_of_nonneg_right (weighted b.1 pos h) log_two_pos.le).trans b.2
  have m : P * H ν (spelling A n) * Real.log 2 ≤
      c.cap n + Real.log (2*N) * (P * ∫ x, chars c n x ∂ν) := by
    have k := mul_le_mul_of_nonneg_left e pos.le
    rw [mul_add,←mul_assoc,←mul_assoc,mul_left_comm P (Real.log _)] at k
    exact k.trans (add_le_add l le_rfl)
  have j := div_le_div_of_nonneg_right m (Nat.cast_nonneg n)
  rw [mul_div_right_comm,add_div,mul_div_assoc (Real.log (2*N)),mul_div_assoc P (∫ x, chars c n x ∂ν)] at j
  have r := j.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (chars_mean c pos h) (log_nn u)))
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  unfold waste overhead
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ log_two_pos.ne',div_mul_cancel₀ _ log_two_pos.ne']
  linarith only [r]

end CutOverlaps.History.Junction.Ledger
end
