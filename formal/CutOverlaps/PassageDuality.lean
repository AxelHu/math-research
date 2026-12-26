import CutOverlaps.JunctionTestPrice
import CutOverlaps.PassageFrequencies
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Spectral truncation at an explicit polynomial rank. The
ambient modulus only uses polynomial speed of representations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Whirl
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

theorem spectral_bound {C Y : ℝ} {e : ℕ}
    (pc : 0 < C) (le : C ≤ Y) (big : 16 ≤ Y) (pb : 0 < B) (b : B ≤ Y)
    {t : ℝ} (nt : 0 ≤ t) (small : t ≤ 2 / Y^(6+9*e)) :
    (4 / Y^6 + B^2 * (C*(Y^8+1)^e * t)^2)*B^2 ≤ (1/Y)^2 := by
  have y : 0 < Y := pc.trans_le le
  have top : Y^8+1 ≤ Y^9 := by
    have h : 1 ≤ Y^8 := one_le_pow₀ (by linarith)
    rw [show Y^9=Y^8*Y by ring]
    nlinarith only [h,big]
  have hit : C*(Y^8+1)^e * t ≤ 2/Y^5 := by
    calc
      _ ≤ Y*(Y^9)^e * (2 / Y^(6+9*e)) := by gcongr
      _ = _ := by rw [pow_add, pow_mul]; field_simp
  calc
    _ ≤ (4/Y^6 + Y^2 * (2/Y^5)^2)*Y^2 := by gcongr
    _ ≤ _ := by
      have h : 16 ≤ Y^2 := by nlinarith only [big]
      field_simp
      nlinarith only [h]

theorem quantitative {C : ℝ} {e : ℕ}
    (pc : 0 < C) (sp : ∀ m, Covar.Speeds Γ m (C*((m:ℝ)+1)^e))
    (N : ℕ) (le : C ≤ N) (big : 16 ≤ (N:ℝ)) (pb : 0 < B) (b : B ≤ N)
    (small : r ≤ 1 / (N:ℝ)^(6+9*e))
    (t : Γ) (near : dist t 1 ≤ 2*r) (f g : Γ → ℝ)
    (hf : Sieve.Test μ B r f) (hg : Sieve.Test μ B r g) :
    (∫ z, Sieve.diff t (coeff μ f g) z ^ 2 ∂μ) ≤ (1/(N:ℝ))^2 := by
  have y : 0 < (N:ℝ) := pc.trans_le le
  have rank : B^2 ≤ ((N^8:ℕ):ℝ) * (1/(N:ℝ)^6) := by
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ pb.le b 2).trans_eq
    field_simp
  have h := Covar.quantitative μ (Regular.strong μ) (sp (N^8)) _ _
    (by positivity : 0 < 1 / (N:ℝ)^6) rank
    (Regular.vec_bound μ hf.prob.cont pb hf.abs)
    (Regular.vec_bound μ hg.prob.cont pb hg.abs) t⁻¹
  have eq (z) : Sieve.diff t (coeff μ f g) z ^ 2 =
      (coeff μ f g (t*z) - coeff μ f g z)^2 := by unfold Sieve.diff; ring
  simp only [Regular.coeff_vec μ hf.prob.cont hg.prob.cont,
    Regular.coeff_simple μ hf.prob.cont hg.prob.cont, inv_inv, inv_one_dist,
    Nat.cast_pow, ←eq, ←mul_div_assoc, mul_one] at h
  exact h.trans (spectral_bound pc le big pb b dist_nonneg
    (by rw [show (2:ℝ)/(N:ℝ)^(6+9*e) = 2*(1/(N:ℝ)^(6+9*e)) by ring];
        exact near.trans (by gcongr)))

end Whirl
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform approximation on a countable sample space. Only the
target law is truncated. No restriction is placed on words which
may receive mass in a comparison law. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

open Layer

def Mixtures (S : Set (Measure X)) :=
  ∀ ν ∈ S, ∀ ρ ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
    ∃ σ ∈ S, ∀ T : Set X, σ.real T = a*ν.real T + b*ρ.real T

def Close (μ ν : Measure X) (δ : ℝ) := ∀ T : Set X, |ν.real T - μ.real T| ≤ δ

theorem truncate (μ : Measure X) [IsProbabilityMeasure μ] (pd : 0 < δ) :
    ∃ S : Finset X, μ.real (↑S : Set X)ᶜ ≤ δ := by
  let f : Finset X → Set X := fun S => ↑S
  have mono : Monotone f := fun _ _ h => Finset.coe_subset.mpr h
  have all : (⋃ S, f S) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨{x},Finset.mem_singleton_self x⟩
  have a := tendsto_measure_iUnion_atTop (μ := μ) mono
  rw [all,measure_univ] at a
  have b := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp a
  rw [ENNReal.toReal_one] at b
  obtain ⟨S,hs⟩ := (b.eventually_const_lt (sub_lt_self 1 pd)).exists
  refine ⟨S,?_⟩
  change 1-δ < μ.real (↑S) at hs
  rw [measureReal_compl (Layer.measurable _),probReal_univ]
  linarith

theorem minimax {S : Set (Measure X)} (prob : ∀ ν ∈ S, IsProbabilityMeasure ν)
    (mix : Mixtures S) (pd : 0 < δ)
    (choose : ∀ F : X → ℝ, UnitTest F → ∃ ν ∈ S, (∫ x, F x ∂ν) ≤ (∫ x, F x ∂μ) + δ) :
    ∃ ν ∈ S, Close μ ν (3*δ) := by
  obtain ⟨W,small⟩ := truncate μ pd
  let T : Set W → Set X := fun i => (Subtype.val '' i)ᶜ
  let V : Measure X → Set W → ℝ := fun ν i => ν.real (T i) - μ.real (T i)
  have cv : Convex ℝ (V '' S) := by
    rintro _ ⟨ν,hν,rfl⟩ _ ⟨ρ,hρ,rfl⟩ a b ha hb one
    obtain ⟨σ,hσ,e⟩ := mix ν hν ρ hρ a b ha hb one
    refine ⟨σ,hσ,?_⟩
    ext i
    simp only [V,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e]
    linarith only [congrArg (fun c : ℝ => c * μ.real (T i)) one]
  have response (a : Set W → ℝ) (law : Offer.law a) :
      ∃ v ∈ V '' S, Offer.mean a v ≤ δ := by
    let F x := ∑ i, a i * test (T i) x
    have h : UnitTest F := fun x =>
      ⟨law.mean_nn (F := fun i => test (T i) x) (fun i => (unit_test _ _).1),
       law.mean_le (F := fun i => test (T i) x) (fun i _ => (unit_test _ _).2)⟩
    have eq (q : Measure X) [IsProbabilityMeasure q] :
        (∫ x, F x ∂q) = ∑ i, a i*q.real (T i) := by
      unfold F
      rw [integral_finset_sum _ (fun i _ => ((unit_test _).integrable q).const_mul (a i))]
      simp only [integral_const_mul,test_mean]
    obtain ⟨ν,hν,le⟩ := choose _ h
    haveI := prob ν hν
    rw [eq,eq] at le
    refine ⟨V ν,⟨ν,hν,rfl⟩,?_⟩
    simp only [Offer.mean,V,mul_sub,Finset.sum_sub_distrib]
    linarith only [le]
  obtain ⟨_,⟨ν,hν,rfl⟩,le⟩ := separate cv pd response
  haveI := prob ν hν
  have lower (B : Set X) : μ.real B ≤ ν.real B + 3*δ := by
    let i := (Subtype.val : W → X) ⁻¹' B
    let U := Subtype.val '' i
    have sub : U ⊆ B := image_preimage_subset _ _
    have cover : B ⊆ U ∪ (↑W : Set X)ᶜ := by
      intro x hx
      by_cases hw : x ∈ W
      · exact Or.inl ⟨⟨x,hw⟩,hx,rfl⟩
      exact Or.inr hw
    have hit := le i
    change ν.real Uᶜ - μ.real Uᶜ ≤ 2*δ at hit
    rw [measureReal_compl (Layer.measurable _),measureReal_compl (Layer.measurable _),
      probReal_univ,probReal_univ] at hit
    apply (measureReal_mono (μ := μ) cover (measure_ne_top _ _)).trans
    apply (measureReal_union_le _ _).trans
    linarith only [hit,small,measureReal_mono (μ := ν) sub (measure_ne_top _ _)]
  refine ⟨ν,hν,fun B => abs_le.mpr ⟨by linarith only [lower B],?_⟩⟩
  have b := lower Bᶜ
  rw [measureReal_compl (Layer.measurable _),measureReal_compl (Layer.measurable _),
    probReal_univ,probReal_univ] at b
  linarith only [b]

end CutOverlaps.History.Junction.Whirl
end

/-! A single dyadic window supplies a longer step and at the same
time controls the additive variance error in the final step. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Whirl
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

def Sharp (μ : Measure Γ) (r s η : ℝ) :=
  ∃ B, Pool.Window μ r s B ∧ Sieve.Stable μ B η r

omit [IsTopologicalGroup Γ] [Bi Γ] [BorelSpace Γ] [CompactSpace Γ]
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem relax {η ε : ℝ} (h : Sieve.Stable μ B η r) (le : η ≤ ε) :
    Sieve.Stable μ B ε r := by
  obtain ⟨pr,pb,pe,t,D,pt,pd,small,dom,ok⟩ := h
  have pc := price_pos pd pt
  refine ⟨pr,pb,pe.trans_le le,t,D,pt,pd,small.trans (by gcongr),dom,?_⟩
  intro x hx f g hf hg
  exact (ok x hx f g hf hg).trans (by gcongr)

theorem gain (ratios : Ratios μ)
    (speed : ∃ (C : ℝ) (e : ℕ), 0 < C ∧ ∀ m, Covar.Speeds Γ m (C*((m:ℝ)+1)^e)) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ j : ℕ in atTop, ∀ r : ℝ, 0 < r → r ≤ 1 / ((2:ℝ)^j)^D →
      Sharp μ r (((2:ℝ)^j)⁻¹*r) ((2:ℝ)^j)⁻¹ := by
  obtain ⟨C,e,pc,sp⟩ := speed
  obtain ⟨d,hd⟩ := dyadic_price ratios
  let u := (d+2)*d
  let b := u+d+2
  refine ⟨b*(6+9*e),by unfold b; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop (max (1024:ℝ) C))] with j hj h
  obtain ⟨big,le⟩ := max_le_iff.mp h
  let X := (2:ℝ)^j
  let N := (2^j:ℕ)^b
  have xp : 0 < X := by unfold X; positivity
  change 1024 ≤ X at big
  have high : 2 ≤ X := by linarith
  have one : 1 ≤ X := (show (1:ℝ) ≤ 1024 by norm_num).trans big
  have n : (N:ℝ) = X^b := by simp [N,X]
  have xn : X ≤ (N:ℝ) := by
    rw [n]
    exact le_self_pow₀ one (by unfold b; omega)
  obtain ⟨D,pd,dom,cost⟩ := hd j hj
  obtain ⟨E,pe,dom',cost'⟩ := hd (j*(d+2)) (by nlinarith)
  rw [pow_mul (2:ℝ) j,←pow_mul X] at cost'
  rw [pow_mul] at dom'
  intro r pr hr
  have pt : 0 < X⁻¹ := by positivity
  have pt' : 0 < (X^(d+2))⁻¹ := by positivity
  let B := Sieve.price D X⁻¹
  let P := Sieve.price E (X^(d+2))⁻¹
  have pb : 0 < B := price_pos pd pt
  have pp : 0 < P := price_pos pe pt'
  have bN : B ≤ (N:ℝ) := cost.trans ((pow_le_pow_right₀ one (show d ≤ b by unfold b; omega)).trans_eq n.symm)
  have low : 1/(N:ℝ) ≤ X⁻¹/2/P := by
    have z : 2*X*P ≤ (N:ℝ) := by
      rw [n]
      calc
        _ ≤ X*X*X^u := mul_le_mul (by gcongr)
          cost' pp.le (by positivity)
        _ = X^(u+2) := by ring
        _ ≤ X^b := pow_le_pow_right₀ one (by unfold b; omega)
    have yn : 0 < (N:ℝ) := xp.trans_le xn
    field_simp
    linarith only [z]
  have sep : 2*B*(X^(d+2))⁻¹ ≤ X⁻¹/2 := by
    change B ≤ X^d at cost
    calc
      _ ≤ 2*X^d*(X^(d+2))⁻¹ := by gcongr
      _ ≤ _ := by rw [pow_add]; field_simp; linarith
  have st : Sieve.Stable μ B X⁻¹ r := by
    refine ⟨pr,pb,pt,_,_,pt',pe,sep,dom',?_⟩
    intro t near f g hf hg
    rw [pow_mul X,←n] at hr
    exact (quantitative pc sp N (le.trans xn) (by linarith) pb bN hr t near f g hf hg).trans
      (pow_le_pow_left₀ (by positivity) low 2)
  have cut : X⁻¹ ≤ 1/1024 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) big
  exact ⟨B,⟨relax st cut,X⁻¹,D,pt,pd,dom,rfl,rfl⟩,st⟩

end Whirl
end CutOverlaps.Dictionary.MetricCode
end

/-! A conditional Haar identity on the exact count-and-coset label,
expressed by bounded measurable tests. It is linear in the joint law.
Distances are controlled pointwise almost surely. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer

theorem bounded {X : Type*} [MeasurableSpace X] {F : X → ℝ}
    (m : Measurable F) (b : UnitTest F) (q : Measure X) [IsFiniteMeasure q] :
    Integrable F q :=
  Bridge.unit_int m (fun x => (abs_of_nonneg (b x).1).le.trans (b x).2)

theorem bounded_mean {X : Type*} [MeasurableSpace X] {F : X → ℝ}
    (m : Measurable F) (b : UnitTest F) (q : Measure X) [IsProbabilityMeasure q] :
    (∫ x, F x ∂q) ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg fun x => (b x).1,
   (integral_mono (bounded m b q) (integrable_const (1:ℝ)) (fun x => (b x).2)).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])⟩

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {u t ε δ : ℝ}

def turn (s : A → RatioMark K) (w : Word A n) : Turn K :=
  Shuffle.rotation s (List.ofFn w)

def label (s : A → RatioMark K) (w : Word A n) : List A :=
  Ledger.key s (List.ofFn w)

def average (μ : Measure (CompactTurn.kernel s)) (F : Word A n × Turn K → ℝ)
    (w : Word A n) := ∫ y, F (w,y.val * turn s w) ∂μ

structure Coupled (μ : Measure (CompactTurn.kernel s)) (δ : ℝ)
    (ρ : Measure (Word A n × Turn K)) : Prop where
  prob : IsProbabilityMeasure ρ
  near : ∀ᵐ z ∂ρ, dist (turn s z.1) z.2 ≤ δ
  haar : ∀ F : Word A n × Turn K → ℝ, Measurable F → UnitTest F →
    (∀ x y, label s x = label s y → ∀ g, F (x,g) = F (y,g)) →
    (∫ z, F z ∂ρ) = ∫ z, average μ F z.1 ∂ρ

def choices (μ : Measure (CompactTurn.kernel s)) (δ : ℝ) (n : ℕ) : Set (Measure (Word A n)) :=
  {ν | ∃ ρ, Coupled μ δ ρ ∧ ν = ρ.map Prod.fst}

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem label_iff (x y : Word A n) :
    label s x = label s y ↔ (List.ofFn x).Perm (List.ofFn y) ∧
      (turn s x)⁻¹ * turn s y ∈ CompactTurn.kernel s :=
  Ledger.key_iff

omit [Countable A] [MeasurableSingletonClass A] in
theorem average_unit {F : Word A n × Turn K → ℝ}
    (m : Measurable F) (h : UnitTest F) : UnitTest (average μ F) := by
  intro w
  exact bounded_mean (m.comp (measurable_const.prodMk
    (measurable_subtype_coe.mul measurable_const))) (fun _ => h _) μ

omit [IsProbabilityMeasure μ] [BorelSpace (Turn K)] [Countable A] [MeasurableSingletonClass A] in
theorem choice_prob (ν : Measure (Word A n)) (h : ν ∈ choices μ δ n) :
    IsProbabilityMeasure ν := by
  obtain ⟨ρ,r,rfl⟩ := h
  haveI := r.prob
  exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

end CutOverlaps.History.Junction.Whirl
end

/-! A dyadic gain of j bits costs at most D j bits of prior
resolution. Increasing j by its integer quotient by D preserves
that credit at the next step. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Whirl

def digits (a D : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => digits a D i + digits a D i / D

def balance (a D : ℕ) : ℕ → ℕ
  | 0 => D*a
  | i+1 => balance a D i + digits a D i

theorem digits_le (a D i : ℕ) : a ≤ digits a D i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [digits]; exact ih.trans (Nat.le_add_right _ _)

theorem covered (a D i : ℕ) : D * digits a D i ≤ balance a D i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [digits, balance, Nat.mul_add]
    exact Nat.add_le_add ih (Nat.mul_div_le _ _)

theorem expands {a D : ℕ} (pd : 0 < D) (h : D ≤ a) (i : ℕ) :
    (a:ℝ)*(1+1/(2*D:ℝ))^i ≤ digits a D i := by
  induction i with
  | zero => simp [digits]
  | succ i ih =>
    let j := digits a D i
    have p : 1 ≤ j / D := (Nat.le_div_iff_mul_le pd).2 (by simpa using h.trans (digits_le a D i))
    have u : j ≤ 2*D*(j/D) := by
      apply (Nat.lt_mul_div_succ j pd).le.trans
      nlinarith
    have v : (j:ℝ) ≤ 2*D*((j/D:ℕ):ℝ) := by exact_mod_cast u
    rw [digits,Nat.cast_add,pow_succ,←mul_assoc]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    rw [mul_add,mul_one]
    apply add_le_add le_rfl
    change (j:ℝ) * (1 / (2*D:ℝ)) ≤ _
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [v]

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

structure Schedule (μ : Measure Γ) (u : ℝ) (R η : ℕ → ℝ) : Prop where
  rate : 1 < u
  pos : ∀ i, 0 < R i
  small : ∀ i : ℕ, R i ≤ Real.exp (-(2*u^i))
  clears : Tendsto η atTop (𝓝 0)
  improve : ∀ i, Sharp μ (R i) (R (i+1)) (η i)

theorem schedule (ratios : Ratios μ)
    (speed : ∃ (C : ℝ) (e : ℕ), 0 < C ∧ ∀ m, Covar.Speeds Γ m (C*((m:ℝ)+1)^e)) :
    ∃ (u : ℝ) (R η : ℕ → ℝ), Schedule μ u R η := by
  obtain ⟨D,pd,hg⟩ := gain ratios speed
  obtain ⟨N,hn⟩ := eventually_atTop.mp hg
  have log : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨m,pm⟩ := exists_nat_gt (2/Real.log 2)
  let a := m+D+N
  let u := 1+1/(2*D:ℝ)
  have pu : 1 < u := lt_add_of_pos_right _ (by positivity)
  have pa : 0 < a := by unfold a; omega
  have hit : 2 ≤ (a:ℝ)*Real.log 2 :=
    (div_le_iff₀ log).mp (pm.le.trans (Nat.cast_le.mpr (by unfold a; omega)))
  let R (i : ℕ) := ((2:ℝ)^balance a D i)⁻¹
  let η (i : ℕ) := ((2:ℝ)^digits a D i)⁻¹
  have high (i : ℕ) : (a:ℝ)*u^i ≤ digits a D i :=
    expands pd (by unfold a; omega) i
  have pr (i : ℕ) : 0 < R i := by unfold R; positivity
  refine ⟨u,R,η,pu,pr,?_,?_,?_⟩
  · intro i
    have le : (digits a D i:ℝ) ≤ balance a D i :=
      Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ pd).trans (covered a D i))
    have ok : 2*u^i ≤ (balance a D i:ℝ)*Real.log 2 := by
      calc
        _ ≤ ((a:ℝ)*Real.log 2)*u^i := mul_le_mul_of_nonneg_right hit (pow_nonneg (by linarith) _)
        _ = ((a:ℝ)*u^i)*Real.log 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((high i).trans le) log.le
    exact (show R i = Real.exp (-((balance a D i:ℝ)*Real.log 2)) by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num)]).le.trans
        (Real.exp_le_exp.mpr (neg_le_neg ok))
  · have hi := (tendsto_pow_atTop_atTop_of_one_lt pu).const_mul_atTop
      (show (0:ℝ)<a by positivity)
    have hd : Tendsto (digits a D) atTop atTop := by
      apply tendsto_atTop.2
      intro n
      filter_upwards [hi.eventually (eventually_ge_atTop (n:ℝ))] with i h
      exact Nat.cast_le.mp (h.trans (high i))
    exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hd).inv_tendsto_atTop
  intro i
  have le : R i ≤ 1 / ((2:ℝ)^digits a D i)^D := by
    rw [←pow_mul,Nat.mul_comm]
    unfold R
    rw [←one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (covered _ _ _))
  have next : R (i+1) = η i*R i := by
    unfold R η
    rw [balance,pow_add,mul_inv_rev]
  rw [next]
  exact hn (digits a D i) ((show N ≤ a by unfold a; omega).trans (digits_le _ _ _)) _ (pr i) le

end Whirl
end CutOverlaps.Dictionary.MetricCode
end

/-! Keep the variable error across the spread slots. At the last
step the number of slots may depend on the desired accuracy. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Whirl
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

open Pool

variable {I : Type*} [Fintype I] {f : Γ → ℝ} {η ε : ℝ}
    {n l : ℕ} {U : (Γ → ℝ) → Γ → ℝ} [PreconnectedSpace Γ]

theorem variance_bound (steps : Pool.Steps μ r I n U) (win : Pool.Window μ r s B)
    (st : Sieve.Stable μ B η r) (y : Γ) (l : ℕ) (enough : l+2 ≤ n) :
    variance μ (U (cone μ s y)) ≤ 2 * (3/4:ℝ)^l + 8*η := by
  have pe := st.2.2.1
  induction steps generalizing l with
  | empty => omega
  | @fixed n U a _ ih =>
    change variance μ (Pool.trans a (U (cone μ s y))) ≤ _
    rw [trans_var]
    exact ih l enough
  | @random n U q p h tail ih =>
    have ok := (tail.state win y).smooth (by omega)
    cases l with
    | zero =>
      exact (initial st h ok).trans (by norm_num; linarith)
    | succ l =>
      apply (improve st h ok).trans
      rw [pow_succ]
      linarith only [ih l (by omega)]

theorem mixed (steps : Pool.Steps μ r I n U) (win : Pool.Window μ r s B)
    (st : Sieve.Stable μ B η r) (pe : 0 < ε)
    (small : 2 * (2 * (3/4:ℝ)^l + 8*η) ≤ ε^2)
    (enough : l+3 ≤ n) (hf : Sieve.Test μ B r f) (y : Γ) :
    |(∫ z, f z * U (cone μ s y) z ∂μ) - 1| ≤ ε := by
  induction steps generalizing f with
  | empty => omega
  | @fixed n U a _ ih =>
    have h := ih enough (trans_test a⁻¹ hf)
    rw [←transpose μ f (U (cone μ s y)) a] at h
    exact h
  | @random n U q p good tail _ =>
    have hg := (tail.state win y).smooth (by omega)
    have left := hf.act_test good.prob (fun i => (p i)⁻¹)
    have lv : variance μ (act q (fun i => (p i)⁻¹) f) ≤ 2 :=
      (initial win.stable good.inverse hf).trans (by norm_num)
    have rv := variance_bound tail win st y l (by omega)
    rw [reverse μ _ _ hf.prob.cont hg.prob.cont]
    have hi := (left.prob.covariance hg.prob).trans
      (mul_le_mul lv rv (variance_nonneg _ _) (by norm_num))
    apply le_of_sq_le_sq _ pe.le
    rw [sq_abs]
    exact hi.trans small

theorem uniform (steps : Pool.Steps μ r I n U) (win : Pool.Window μ r s B)
    (st : Sieve.Stable μ B η r) (pe : 0 < ε)
    (small : 2 * (2 * (3/4:ℝ)^l + 8*η) ≤ ε^2)
    (enough : l+4 ≤ n) (x y : Γ) : |U (double μ s y) x - 1| ≤ ε := by
  induction steps generalizing x with
  | empty => omega
  | fixed a _ ih => exact ih enough (x*a)
  | @random n U q p good tail _ =>
    change |act q p (U (double μ s y)) x - 1| ≤ ε
    rw [tail.pair s x y q p]
    exact mixed tail win st pe small (by omega) (win.first (good.pre x)) y

theorem smooth (sharp : Sharp μ r s η) (pe : 0 < ε)
    (small : 2 * (2 * (3/4:ℝ)^l + 8*η) ≤ ε^2) {k : ℕ}
    (q : Fin k → I → ℝ) (p : Fin k → I → Γ) (V : Finset (Fin k))
    (many : l+4 ≤ V.card) (marked : ∀ i ∈ V, Spread μ r (q i) (p i))
    (fixed : ∀ i, i ∉ V → ∃ t, q i = Offer.point t) (y : Γ) :
    |broad μ s (Offer.product q) (Pool.read p) y - 1| ≤ ε := by
  obtain ⟨B,win,st⟩ := sharp
  let c (i : Fin k) : ℕ := if i ∈ V then 1 else 0
  have flags (i) : (c i = 1 ∧ Spread μ r (q i) (p i)) ∨
      (c i = 0 ∧ ∃ t, q i = Offer.point t) := by
    by_cases mem : i ∈ V
    · exact Or.inl ⟨if_pos mem,marked i mem⟩
    exact Or.inr ⟨if_neg mem,fixed i mem⟩
  have size : (∑ i, c i) = V.card := by
    simp [c]
  have hit := uniform (steps_of_sum q p c flags) win st pe small (many.trans_eq size.symm) 1 y
  simp only [march,one_mul] at hit
  simpa only [broad,double_symm μ s y] using hit

end Whirl
end CutOverlaps.Dictionary.MetricCode
end

/-! A kernel depending on the original word can be tested after
patching by integrating the original exterior conditional law. This
formula includes the zero-mass word fibres. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open Layer Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}

variable {S : Set (Path A)}

def chance (S : Set (Path A)) (q : Word A n → Measure (Word A n)) (x : Path A) :=
  ∫ v, bit S (replaceWord 0 v x) ∂q (block 0 n x)

def expected (p : Law A) (S : Set (Path A)) (q : Word A n → Measure (Word A n))
    (w : Word A n) := ∫ v, outside p w (restore v ⁻¹' S) ∂q w

theorem chance_unit (S : Set (Path A)) (q : Word A n → Measure (Word A n))
    [∀ w, IsProbabilityMeasure (q w)] : UnitTest (chance S q) :=
  fun x => UnitTest.mean (F := fun v => bit S (replaceWord 0 v x)) (fun _ => bit_range _ _) _

theorem expected_unit (p : Law A) (S : Set (Path A)) (q : Word A n → Measure (Word A n))
    [∀ w, IsProbabilityMeasure (q w)] : UnitTest (expected p S q) :=
  fun w => UnitTest.mean (F := fun v => outside p w (restore v ⁻¹' S)) (fun _ => outside_range _ _ _) _

theorem chance_m (ms : MeasurableSet S) (q : Word A n → Measure (Word A n))
    [∀ w, IsProbabilityMeasure (q w)] : Measurable (chance S q) := by
  have m : Measurable fun z : Path A × Word A n => bit S (replaceWord 0 z.2 z.1) :=
    (bit_m ms).comp patch_m
  have h : Measurable fun z : Word A n × Path A =>
      ∫ v, bit S (replaceWord 0 v z.2) ∂q z.1 :=
    measurable_from_prod_countable_right fun w =>
      (m.stronglyMeasurable.integral_prod_right' (ν := q w)).measurable
  exact h.comp ((measurable_block _ _).prodMk measurable_id)

omit [MeasurableSingletonClass A] [Countable A] in
theorem cell_cost (p : Law A) (ms : MeasurableSet S) (w : Word A n)
    (v : Word A n) :
    (∫ x in {x | block 0 n x = w}, bit S (replaceWord 0 v x) ∂p.μ) =
      mass p w * outside p w (restore v ⁻¹' S) := by
  let T := exterior n ⁻¹' (restore v ⁻¹' S)
  have m : MeasurableSet T := exterior_m _ (restore_m v ms)
  have eq : (fun x => bit S (replaceWord 0 v x)) = bit T := by
    funext x
    simp only [bit,T,indicator,mem_preimage,restore_exterior,Pi.one_apply]
  rw [eq,mass_mul_outside,bit,integral_indicator m,Measure.restrict_restrict m,inter_comm]
  simp [T]

theorem evaluate (p : Law A) (ms : MeasurableSet S)
    (q : Word A n → Measure (Word A n)) [∀ w, IsProbabilityMeasure (q w)] :
    (∫ x, chance S q x ∂p.μ) = ∫ x, expected p S q (block 0 n x) ∂p.μ := by
  let L := fun v : Word A n => {x | block 0 n x = v}
  have m : ∀ v, MeasurableSet (L v) := letters_m
  have cover : (⋃ v, L v) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨block 0 n x,rfl⟩
  have pair : Pairwise (Function.onFun Disjoint L) := by
    intro a b ne
    exact disjoint_left.mpr fun x ha hb => ne ((show block 0 n x = a from ha).symm.trans hb)
  have i := bounded (chance_m ms q) (chance_unit S q) p.μ
  have j := bounded (F := fun x => expected p S q (block 0 n x))
    ((measurable_of_countable (expected p S q)).comp (measurable_block _ _))
    (fun x => expected_unit p S q _) p.μ
  rw [← setIntegral_univ,← setIntegral_univ (μ := p.μ)
    (f := fun x => expected p S q (block 0 n x)),←cover,
    integral_iUnion m pair i.integrableOn,integral_iUnion m pair j.integrableOn]
  apply tsum_congr
  intro w
  have e : EqOn (fun x => expected p S q (block 0 n x))
      (fun _ => expected p S q w) (L w) := fun _ h => congrArg (expected p S q) h
  have z : EqOn (chance S q)
      (fun x => ∫ v, bit S (replaceWord 0 v x) ∂q w) (L w) := by
    intro x hx
    rw [chance,show block 0 n x = w from hx]
  have mf : Measurable (Function.uncurry (fun x (v : Word A n) => bit S (replaceWord 0 v x))) :=
    (bit_m ms).comp patch_m
  have a := bounded mf (fun _ => bit_range _ _) ((p.μ.restrict (L w)).prod (q w))
  rw [setIntegral_congr_fun (m w) z,setIntegral_congr_fun (m w) e,setIntegral_const,
    smul_eq_mul,integral_integral_swap a]
  change _ = mass p w * (∫ v, outside p w (restore v ⁻¹' S) ∂q w)
  rw [←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (cell_cost p ms w))

end CutOverlaps.History.Junction.Whirl
end

/-! Finite randomization over a measurable base, with both the
integral identity and the almost sure support available. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer

variable {X I Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {p : Measure X} [IsProbabilityMeasure p] {q : X → I → ℝ}

omit [MeasurableSingletonClass I] in
def table (q : X → I → ℝ) (meas : ∀ i, Measurable (fun x => q x i)) :
    ProbabilityTheory.Kernel X I :=
  ⟨fun x => Offer.measure (q x),by
    apply Measure.measurable_of_measurable_coe
    intro T ht
    simp only [Offer.measure,Measure.sum_apply _ ht,tsum_fintype,Measure.smul_apply,smul_eq_mul]
    exact Finset.measurable_sum _ (fun i _ => (meas i).ennreal_ofReal.mul measurable_const)⟩

variable (meas : ∀ i, Measurable (fun x => q x i)) (law : ∀ x, Offer.law (q x))

omit [MeasurableSingletonClass I] in
include law in
theorem table_markov : IsMarkovKernel (table q meas) := ⟨fun x => (law x).prob⟩

include law in
theorem table_live (P : X × I → Prop) (hm : MeasurableSet {z | P z})
    (ok : ∀ x i, q x i ≠ 0 → P (x,i)) : ∀ᵐ z ∂p ⊗ₘ table q meas, P z := by
  haveI := table_markov meas law
  apply (Measure.ae_compProd_iff hm).mpr
  apply Eventually.of_forall
  intro x
  apply ae_iff_of_countable.mpr
  intro i e
  apply ok x i
  intro h
  apply e
  change Offer.measure (q x) {i} = 0
  rw [Offer.single,h,ENNReal.ofReal_zero]

include law in
theorem table_mean {f : X × I → Y} (mf : Measurable f) {F : Y → ℝ}
    (m : Measurable F) (b : UnitTest F) :
    (∫ z, F z ∂(p ⊗ₘ table q meas).map f) =
      ∫ x, Offer.mean (q x) (fun i => F (f (x,i))) ∂p := by
  haveI := table_markov meas law
  rw [integral_map mf.aemeasurable m.aestronglyMeasurable,
    Measure.integral_compProd (bounded (F := fun x => F (f x)) (m.comp mf) (fun _ => b _) _)]
  exact integral_congr_ae (Eventually.of_forall fun x => (law x).integral _)

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem constant_mean {a F : I → ℝ} (h : Offer.law a) {v : ℝ}
    (eq : ∀ i, a i ≠ 0 → F i = v) : Offer.mean a F = v := by
  unfold Offer.mean
  rw [show (∑ i, a i * F i) = ∑ i, a i * v from
    Finset.sum_congr rfl (fun i _ => by
      by_cases h : a i = 0
      · simp [h]
      rw [eq i h]),←Finset.sum_mul,h.2,one_mul]

end CutOverlaps.History.Junction.Whirl
end
