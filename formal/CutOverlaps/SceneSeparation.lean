import CutOverlaps.JunctionFocus
import CutOverlaps.JunctionSignal
import CutOverlaps.PassageCoupling

/-! Two finer packets with a fixed positive radius constant. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer
open Similarities Flight Contact
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g : ℕ} {B C D δ κ a r t β : ℝ}

def rate (κ : ℝ) := κ * Real.log 2 / 64

theorem rate_pos (pk : 0 < κ) : 0 < rate κ :=
  div_pos (mul_pos pk (Real.log_pos (by norm_num))) (by norm_num)

theorem half_margin (ea : a = κ*((h+h:ℕ):ℝ)) (pa : 0 ≤ a) (pC : 0 ≤ C)
    (early : C * tolerance (a+a) ≤ 1)
    (room : (a+a)+(a+a)+2 ≤ δ/4*h) (small : (a+a)+(a+a)+2 ≤ (h:ℝ)+h) :
    tolerance (δ/4*h) + 2 * (C * period (h+h)) ≤
      Real.exp (-128 * rate κ * ((h+h:ℕ):ℝ)) := by
  have e : tolerance ((a+a)+(a+a)+2) = tolerance (a+a) * tolerance (a+a)/4 := by
    rw [Grid.tolerance_add,Grid.tolerance_add (a+a) (a+a),
      show tolerance 2 = 1/4 by norm_cast; norm_num [tolerance]]
    ring
  have cost := (tolerance_anti room).trans_eq e
  have tiny : period (h+h) ≤ tolerance (a+a) * tolerance (a+a)/4 := by
    rw [period,Nat.cast_add]
    exact (tolerance_anti small).trans_eq e
  have t := tolerance_pos (a+a)
  have u : tolerance (a+a) ≤ 1 := by
    rw [ArcTest.tol_exp,Real.exp_le_one_iff]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact neg_nonpos.mpr (by positivity)
  rw [show -128 * rate κ * ((h+h:ℕ):ℝ) = -((a+a)*Real.log 2) by rw [ea,rate]; ring,
    ←ArcTest.tol_exp]
  linarith only [cost,mul_le_mul_of_nonneg_left tiny pC,
    mul_le_mul_of_nonneg_right early t.le,mul_le_mul_of_nonneg_left u t.le,t]

theorem distinguish {x y u v τ : ℝ}
    (first : (4:ℝ)^(j+h)*|x-u| ≤ C) (second : (4:ℝ)^(j+h)*|y-v| ≤ C)
    (far : Real.exp (-128*τ*((h+h:ℕ):ℝ)) < 4^j*|u-v|)
    (margin : tolerance (δ/4*h) + 2 * (C * period (h+h)) ≤
      Real.exp (-128*τ*((h+h:ℕ):ℝ))) :
    tolerance (δ/4*h) ≤ 4^j*|x-y| := by
  have bnd := dist_triangle4 u x y v
  rw [dist_comm u x] at bnd
  simp only [Real.dist_eq] at bnd
  have f := mul_le_mul_of_nonneg_left bnd (by positivity : 0 ≤ (4:ℝ)^j)
  linarith only [margin,Aim.packet first,Aim.packet second,far,f]
end Mission
end CutOverlaps.History.Junction
end

/-! The pointwise Frobenius comparison controls operator distance. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind
open Whirl
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [Nonempty A] {n m : ℕ} {p : Law A}
variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {ρ : Measure (Path A × Turn K)} [IsProbabilityMeasure ρ]
    {t ε δ η : ℝ} {f : Word A n → ℝ}

omit [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem energy_bound (X : Endo K) : ‖X‖ ≤ Real.sqrt (Speed.energy X) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  let v := EuclideanSpace.basisFun K ℝ
  have e := Speed.energy_basis (ContinuousLinearMap.adjoint X) v
  rw [ContinuousLinearMap.adjoint_adjoint] at e
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Speed.energy_nn _),← v.sum_sq_norm_inner_right (X x),← e,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  erw [← ContinuousLinearMap.adjoint_inner_left X x (v i),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℝ) _ _) _

omit [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem dist_bound (V U : Turn K) :
    dist V U ≤ Dictionary.MetricCode.Whirl.frobenius V U := by
  change dist (Rotor.matrix V) (Rotor.matrix U) ≤ _
  rw [dist_eq_norm]
  exact energy_bound _

end Mission
end CutOverlaps.History.Junction
end

/-! A measurable envelope for a test given the count and coset class. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind Offer Regular
open scoped Layer.Plant
open Whirl
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [Nonempty A] {n m : ℕ} {p : Law A}
variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {ρ : Measure (Path A × Turn K)} [IsProbabilityMeasure ρ]
    {t ε δ η : ℝ} {f : Word A n → ℝ}

def hit (s : A → RatioMark K) (t : ℝ) (f : Word A n → ℝ) (w : Word A n)
    (z : List A × Turn K) : ℝ :=
  if Whirl.label s w = z.1 ∧ dist (Whirl.turn s w) z.2⁻¹ ≤ t then max (f w) 0 else 0

def cover (s : A → RatioMark K) (t : ℝ) (f : Word A n → ℝ)
    (z : List A × Turn K) := ⨆ w, hit s t f w z

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem cover_m (s : A → RatioMark K) (t : ℝ) (f : Word A n → ℝ) :
    Measurable (cover s t f) := by
  apply Measurable.iSup
  intro w
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurableSet_eq_fun measurable_const measurable_fst).inter
    (measurableSet_le (measurable_const.dist measurable_snd.inv) measurable_const)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem bounded (hf : ∀ w, |f w| ≤ 1) (s : A → RatioMark K) (t : ℝ)
    (z : List A × Turn K) : BddAbove (range fun w => hit s t f w z) ∧
    |cover s t f z| ≤ 1 := by
  have lo (w) : 0 ≤ hit s t f w z := by
    unfold hit
    split
    · exact le_max_right _ _
    exact le_rfl
  have hi (w) : hit s t f w z ≤ 1 := by
    unfold hit
    split
    · exact max_le (le_trans (le_abs_self _) (hf w)) zero_le_one
    exact zero_le_one
  have b : BddAbove (range fun w => hit s t f w z) := ⟨1,forall_mem_range.mpr hi⟩
  have nn : 0 ≤ cover s t f z :=
    (lo (Classical.arbitrary _)).trans (le_ciSup b _)
  exact ⟨b,by rw [abs_of_nonneg nn]; exact ciSup_le hi⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] [Nonempty A]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem factor_eq {w v : Word A n} (e : Whirl.label s w = Whirl.label s v) :
    (readWord s w).ratio = (readWord s v).ratio := by
  rw [readWord,readWord,Shuffle.ratio,Shuffle.ratio]
  exact (((Whirl.label_iff _ _).mp e).1.map _).prod_eq

end Mission
end CutOverlaps.History.Junction
end

/-! Every positive power of the auxiliary word length beats the logarithmic test horizon. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer
open Similarities Flight Contact
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g : ℕ} {B C D δ κ a r t β : ℝ}

def size (n : ℕ) := ⌈Real.sqrt n⌉₊

def window (B : ℝ) (n : ℕ) := B * (1 + Real.log (n + 3))

theorem size_large : Tendsto size atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem log_size (n : ℕ) (hn : 0 < n) :
    Real.log (n + 3) ≤ Real.log 4 + 2 * Real.log (size n) := by
  have h : Real.sqrt n ≤ size n := Nat.le_ceil _
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have q : (0:ℝ) < size n := (Real.sqrt_pos.2 p).trans_le h
  have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt p.le] at e
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a : (n:ℝ)+3 ≤ 4 * (size n:ℝ)^2 := by linarith
  apply (Real.log_le_log (by positivity) a).trans_eq
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num

theorem horizon (pB : 0 < B) (pβ : 0 < β) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, window B n + D ≤ (size n:ℝ)^β := by
  have large : Tendsto (fun n => (size n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp size_large
  have l := (isLittleO_log_rpow_atTop pβ).bound
    (show 0 < 1/(4*B) by positivity)
  filter_upwards [large.eventually l, eventually_gt_atTop 0,
    ((tendsto_rpow_atTop pβ).comp large).eventually (eventually_ge_atTop
      (2*(B*(1+Real.log 4)+D)))] with n hn pn enough
  change 2*(B*(1+Real.log 4)+D) ≤ (size n:ℝ)^β at enough
  have nn : 0 ≤ (size n:ℝ)^β := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg nn,one_div,inv_mul_eq_div] at hn
  have fine := (le_div_iff₀ (by positivity : 0 < 4*B)).mp ((le_abs_self _).trans hn)
  unfold window
  linarith only [enough,fine,mul_le_mul_of_nonneg_left (log_size n pn) pB.le]
end Mission
end CutOverlaps.History.Junction
end

/-! Packet separation is witnessed by one moving coordinate of a pair of members. Membership need not be restricted to the retained set. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer
open Similarities Flight Contact
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g : ℕ} {B C D δ κ a r t β : ℝ}

def close (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (o : E)
    (C : ℝ) (j : ℕ) (x y : Word A n) :=
  Signal.near S p W o C j (List.ofFn x) (List.ofFn y)

def moving (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (i : K × Option K) (x : Word A n) :=
  Ledger.moving S p W e o (Aim.plane S e W) id i x

def Apart (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (C τ : ℝ) (j h : ℕ) (x y : Word A n) :=
  ∃ u v, close S p W o C (j+h) u x ∧ close S p W o C (j+h) v y ∧
    ∃ i, Real.exp (-128*τ*((h+h:ℕ):ℝ)) <
      (4:ℝ)^j * |moving S p W e o i u - moving S p W e o i v|

variable {x y : Word A n}

theorem near_move (c : close S p W o C j x y) (e : E ≃ₗᵢ[ℝ] Space K) (i : K × Option K) :
    (4:ℝ)^j * |moving S p W e o i y - moving S p W e o i x| ≤ C := by
  rw [abs_sub_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (4:ℝ)^j)) c.2
  exact (Aim.motion_bound id x y i S p W e o (Aim.plane S e W)).trans (Aim.test_le ..)

theorem visible {τ : ℝ} (far : Apart S p W e o C τ j h x y)
    (margin : tolerance (δ/4*h) + 2 * (C * period (h+h)) ≤
      Real.exp (-128*τ*((h+h:ℕ):ℝ))) :
    Signal.visible S p W e o δ j h (List.ofFn x) (List.ofFn y) := by
  obtain ⟨u,v,l,r,i,w⟩ := far
  exact (distinguish (near_move l e i) (near_move r e i) w margin).trans
    (mul_le_mul_of_nonneg_left (Aim.motion_bound id x y i S p W e o (Aim.plane S e W))
      (by positivity))
end Mission
end CutOverlaps.History.Junction
end

/-! Converting the binary resolution into simultaneous bounds for count, false positives and separation. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer
open Similarities Flight Contact
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g : ℕ} {B C D δ κ a r t β : ℝ}

theorem count (pk : 0 < κ) {z : ℝ}
    (small : z ≤ Real.exp (16*rate κ*((h+h:ℕ):ℝ))) :
    z * tolerance (κ*((h+h:ℕ):ℝ)) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_right small (tolerance_pos _).le) ?_
  rw [ArcTest.tol_exp,←Real.exp_add,Real.exp_le_one_iff,rate]
  have q : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith only [show 0 ≤ κ*Real.log 2*((h+h:ℕ):ℝ) by positivity]

theorem cost (pk : 0 < κ) (h : ℕ) :
    let a := κ*((h+h:ℕ):ℝ)
    tolerance (a+a) ≤ Real.exp (-32*rate κ*((h+h:ℕ):ℝ)) := by
  dsimp only
  rw [ArcTest.tol_exp,Real.exp_le_exp,rate]
  have q : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith only [show 0 ≤ κ*Real.log 2*((h+h:ℕ):ℝ) by positivity]

theorem fixed_width (pk : 0 < κ) (C : ℝ) :
    ∀ᶠ h : ℕ in atTop, let a := κ*((h+h:ℕ):ℝ)
      C * tolerance (a+a) ≤ 1 := by
  filter_upwards [(Book.decay (by positivity : 0 < 4*κ) C).eventually_lt_const zero_lt_one]
    with h hh
  dsimp only
  rw [Nat.cast_add,show κ*((h:ℝ)+h) + κ*((h:ℝ)+h) = 4*κ*h by ring]
  exact hh.le
end Mission
end CutOverlaps.History.Junction
end

/-! From pointwise accuracy to a measurable majorant depending only on label and comparison turn. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind Offer Regular
open scoped Layer.Plant
open Whirl
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [Nonempty A] {n m : ℕ} {p : Law A}
variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {ρ : Measure (Path A × Turn K)} [IsProbabilityMeasure ρ]
    {t ε δ η : ℝ} {f : Word A n → ℝ}

def packet (s : A → RatioMark K) (n : ℕ) (z : Path A × Turn K) :=
  (Whirl.key s n z.1,z.2⁻¹)

omit [Nonempty A] in
theorem packet_m (s : A → RatioMark K) (n : ℕ) : Measurable (packet s n) :=
  (((measurable_of_countable (Whirl.label s)).comp (measurable_block _ _)).comp
    measurable_fst).prodMk measurable_snd.inv

theorem lower (hf : ∀ w, |f w| ≤ 1)
    (acc : ∀ᵐ z ∂ρ, Whirl.error s n Inv.inv z ≤ t) :
    (∫ w, f w ∂Whirl.words ρ n) ≤ ∫ z, cover s t f z ∂ρ.map (packet s n) := by
  have mf : Measurable f := measurable_of_countable _
  rw [Whirl.words,Measure.map_map (measurable_block _ _) measurable_fst,
    integral_map ((measurable_block _ _).comp measurable_fst).aemeasurable mf.aestronglyMeasurable,
    integral_map (packet_m s n).aemeasurable (cover_m s t f).aestronglyMeasurable]
  apply integral_mono_ae
  · exact Bridge.unit_int (mf.comp ((measurable_block _ _).comp measurable_fst))
      (fun _ => hf _)
  · exact Bridge.unit_int ((cover_m s t f).comp (packet_m s n))
      (fun z => (bounded hf s t _).2)
  filter_upwards [acc] with z hz
  let w := block 0 n z.1
  refine le_trans ?_ (le_ciSup (bounded hf s t (packet s n z)).1 w)
  have d : dist (Whirl.turn s w) z.2 ≤ t := by
    rw [← Dictionary.MetricCode.Whirl.inv_metric]
    exact (dist_bound _ _).trans hz
  have h : Whirl.label s w = (packet s n z).1 ∧
      dist (Whirl.turn s w) (packet s n z).2⁻¹ ≤ t := by
    refine ⟨rfl,?_⟩
    simpa only [packet,inv_inv] using d
  rw [hit,if_pos h]
  exact le_max_left _ _
end Mission
end CutOverlaps.History.Junction
end

/-! Averaging the envelope costs exactly the arc price. No smoothing loss is needed. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind Offer Regular
open scoped Layer.Plant
open Whirl
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [Nonempty A] {n m : ℕ} {p : Law A}
variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {ρ : Measure (Path A × Turn K)} [IsProbabilityMeasure ρ]
    {t ε δ η : ℝ} {f : Word A n → ℝ}

variable [μ.IsHaarMeasure]
def shifted (s : A → RatioMark K) (t : ℝ) (f : Word A n → ℝ) (v : Word A n)
    (x : CompactTurn.kernel s) :=
  cover s t f (Whirl.label s v,(x.val * Whirl.turn s v)⁻¹)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem shift_average (hf : ∀ w, |f w| ≤ 1) (hp : ArcTest.ArcPrice s t η f)
    (v : Word A n) : (∫ x, shifted s t f v x ∂μ) ≤ η ∧ 0 ≤ η := by
  let F := shifted s t f v
  have mf : Measurable F := (cover_m s t f).comp (measurable_const.prodMk
    (measurable_subtype_coe.mul measurable_const).inv)
  obtain ⟨m,h,hm,cap⟩ := hp (readWord s v).ratio (Whirl.turn s v)
    (Shuffle.rotation_mem _ _)
  let g (j : Fin m) (x : CompactTurn.kernel s) := F ((h j)⁻¹*x)
  have ig (j) (_ : j ∈ Finset.univ) : Integrable (g j) μ :=
    (integrable_const (1:ℝ)).mono'
      (mf.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact (bounded hf s t _).2)
  have bd (x : CompactTurn.kernel s) : ∑ j, g j x ≤ m * η := by
    obtain ⟨b,nn,high,env⟩ := cap x
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) high
    apply ciSup_le
    intro w
    unfold hit
    split
    · rename_i e
      refine max_le (env w (factor_eq e.1) j ?_) (nn j)
      rw [readWord,Shuffle.turn]
      simpa only [Whirl.turn,inv_inv] using e.2
    exact nn j
  have a := integral_mono (μ := μ) (integrable_finset_sum _ ig) (integrable_const _) bd
  rw [integral_finset_sum _ ig,integral_const,probReal_univ,one_smul] at a
  have eq (j) : (∫ x, g j x ∂μ) = ∫ x, F x ∂μ :=
    integral_mul_left_eq_self F (h j)⁻¹
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨b,nn,high,_⟩ := cap 1
  have ne := (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => nn i).trans high
  refine ⟨le_of_mul_le_mul_left a pm,?_⟩
  exact nonneg_of_mul_nonneg_right ne pm
end Mission
end CutOverlaps.History.Junction
end

/-! One measurable event for the whole list and every choice of the three connecting words. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer
open Similarities Flight Contact
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g : ℕ} {B C D δ κ a r t β : ℝ}

open Aim
variable {Q : Finset (Tag A)} {ν : Measure (Word A g)}

def Fees (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (Q : Finset (Tag A)) (ν : Measure (Word A g))
    (C τ r : ℝ) (n h : ℕ) :=
  ∀ (j : ℕ) (x : Word A n) (T : Finset (Word A n)),
    T.card ≤ Real.exp (16*τ*((h+h:ℕ):ℝ)) →
    (∀ y ∈ T, close S p W o C j x y) →
    ∃ U : Set (Signal.SeenPoint A E), Signal.readable U ∧
      (∀ z, close S p W o C (j+h) z x → ∀ q ∈ Q,
        Signal.fee p ν S W j (List.ofFn z) q Uᶜ ≤ r) ∧
      ∀ y ∈ T, Apart S p W e o C τ j h x y →
        ∀ z, close S p W o C (j+h) z y → ∀ q ∈ Q,
          Signal.fee p ν S W j (List.ofFn z) q U ≤ r * Real.exp (-32*τ*((h+h:ℕ):ℝ))

theorem fees (n : ℕ) (pk : 0 < κ) (pr : 0 < r)
    (work : Signal.Works p S W e o Q ν C δ (κ*((h+h:ℕ):ℝ)) r h)
    (margin : tolerance (δ/4*h) + 2 * (C * period (h+h)) ≤
      Real.exp (-128*rate κ*((h+h:ℕ):ℝ))) :
    Fees p S W e o Q ν C (rate κ) r n h := by
  intro j x T small near
  let far := fun y => Apart S p W e o C (rate κ) j h x y
  let R := (T.filter far).image List.ofFn
  have le : R.card ≤ T.card := Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have cap := count pk ((Nat.cast_le.mpr le).trans small)
  have all (s : List A) (hs : s ∈ R) : Signal.near S p W o C j (List.ofFn x) s ∧
      Signal.visible S p W e o δ j h (List.ofFn x) s := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hy
    exact ⟨near _ a,visible b margin⟩
  obtain ⟨U,m,valid⟩ := work j (List.ofFn x) R cap all
  refine ⟨U,m,fun _ a _ b => (valid _ b).1 _ a,?_⟩
  intro y hy dist z hz q hq
  have mem : List.ofFn y ∈ R := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,dist⟩)
  exact ((valid q hq).2 _ mem _ hz).trans (mul_le_mul_of_nonneg_left (cost pk h) pr.le)
end Mission
end CutOverlaps.History.Junction
end

/-! Average in a single fibre. Inverting the observed turn places Haar multiplication on the required side. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind Offer Regular
open scoped Layer.Plant
open Whirl
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [Nonempty A] {n m : ℕ} {p : Law A}
variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {ρ : Measure (Path A × Turn K)} [IsProbabilityMeasure ρ]
    {t ε δ η : ℝ} {f : Word A n → ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem cover_unit (hf : ∀ w, |f w| ≤ 1) (s : A → RatioMark K) (t : ℝ) :
    Layer.UnitTest (cover s t f) := by
  intro z
  obtain ⟨b,h⟩ := bounded hf s t z
  refine ⟨le_trans ?_ (le_ciSup b (Classical.arbitrary _)), (le_abs_self _).trans h⟩
  unfold hit
  split
  · exact le_max_right _ _
  exact le_rfl

def direct (s : A → RatioMark K) (n : ℕ)
    (z : (Path A × Turn K) × CompactTurn.kernel s) : List A × Turn K :=
  (Whirl.key s n z.1.1,(Whirl.turn s (block 0 n z.1.1))⁻¹ * z.2.val)

omit [Nonempty A] in
theorem direct_m (s : A → RatioMark K) (n : ℕ) : Measurable (direct s n) := by
  have mf : Measurable (fun z : (Path A × Turn K) × CompactTurn.kernel s =>
      block 0 n z.1.1) := (measurable_block _ _).comp (measurable_fst.comp measurable_fst)
  exact ((measurable_of_countable (Whirl.label s)).comp mf).prodMk
    (((measurable_of_countable (Whirl.turn s)).comp mf).inv.mul
      (measurable_subtype_coe.comp measurable_snd))

variable [μ.IsHaarMeasure]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem upper (hf : ∀ w, |f w| ≤ 1) (hp : ArcTest.ArcPrice s t η f) (z : Path A × Turn K) :
    (∫ x, cover s t f (direct s n (z,x)) ∂μ) ≤ η := by
  let v := block 0 n z.1
  let F := fun u : Turn K => cover s t f (Whirl.label s v,u)
  have m : Measurable F := (cover_m s t f).comp (measurable_const.prodMk measurable_id)
  have e := Whirl.backward (μ:=μ) (Whirl.turn s v) (Shuffle.rotation_mem _ _)
    F m (fun u => cover_unit hf s t _)
  exact e.symm.trans_le (shift_average (μ:=μ) hf hp v).1
end Mission
end CutOverlaps.History.Junction
end

/-! The inverse rotation certificate alone gives every admissible arc estimate in its original normalization. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind Offer Regular
open scoped Layer.Plant
open Whirl
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [Nonempty A] {n m : ℕ} {p : Law A}
variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {ρ : Measure (Path A × Turn K)} [IsProbabilityMeasure ρ]
    {t ε δ η : ℝ} {f : Word A n → ℝ}

variable [μ.IsHaarMeasure]

theorem arc (h : Whirl.Comparison μ n t ρ Inv.inv (Whirl.key s n))
    (hf : ∀ w, |f w| ≤ 1) (hp : ArcTest.ArcPrice s t η f) :
    (∫ w, f w ∂Whirl.words ρ n) ≤ η := by
  refine (lower hf h.pointwise).trans ?_
  have e : ρ.map (packet s n) = (ρ.prod μ).map (direct s n) := h.exactLaw
  rw [e, integral_map (direct_m s n).aemeasurable (cover_m s t f).aestronglyMeasurable]
  have i : Integrable (fun z => cover s t f (direct s n z)) (ρ.prod μ) :=
    Whirl.bounded ((cover_m s t f).comp (direct_m s n)) (fun _ => cover_unit hf _ _ _) _
  rw [integral_prod _ i]
  apply le_trans (integral_mono i.integral_prod_left (integrable_const η)
    (fun z => upper (μ:=μ) hf hp z))
  rw [integral_const,probReal_univ,one_smul]

theorem tests (h : Whirl.Certificate μ n t ρ) :
    ArcTest.Tests s t (Whirl.words ρ n) := by
  intro f hf η hp
  have nn := (shift_average (μ:=μ) hf hp (Classical.arbitrary _)).2
  exact (arc h.inverse hf hp).trans (le_mul_of_one_le_left nn (by norm_num))
end Mission
end CutOverlaps.History.Junction
end

/-! One choice of the laws at all lengths comes before the testing scales. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind Offer Regular
open scoped Layer.Plant
open Whirl
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [Nonempty A] {n m : ℕ} {p : Law A}
variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {ρ : Measure (Path A × Turn K)} [IsProbabilityMeasure ρ]
    {t ε δ η : ℝ} {f : Word A n → ℝ}

structure Series (p : Law A) (s : A → RatioMark K) (β : ℝ)
    (ν : ∀ g, Measure (Word A g)) : Prop where
  positive : 0 < β
  prob : ∀ g, IsProbabilityMeasure (ν g)
  variation : ∀ ε : ℝ, 0 < ε → ∀ᶠ g : ℕ in atTop, Whirl.Close (Layer.source p g) (ν g) ε
  arc : ∀ᶠ g : ℕ in atTop, ArcTest.Tests s (Real.exp (-((g:ℝ)^β))) (ν g)

omit [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem series (s : A → RatioMark K)
    (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p) :
    ∃ β : ℝ, ∃ ν : ∀ g, Measure (Word A g), Series p s β ν := by
  letI : MeasurableSpace (Turn K) := borel _
  letI : BorelSpace (Turn K) := ⟨rfl⟩
  obtain ⟨μ,β,q,m,h,r⟩ := Whirl.rotate s tr pos
  refine ⟨β,fun g => Whirl.words (q g) g,r.positive,r.marginal,r.blocks,?_⟩
  filter_upwards [r.comparison] with g c
  haveI := r.prob g
  exact tests c
end Mission
end CutOverlaps.History.Junction
end

/-! All sufficiently long source blocks support the full requested horizon. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer
open Similarities Flight Contact
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g : ℕ} {B C D δ κ a r t β : ℝ}

variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A] [Nonempty A]

def Fits (S : Similarities A E) (e : E ≃ₗᵢ[ℝ] Space K) (D B : ℝ)
    (n : ℕ) (ν : Measure (Word A (size n))) :=
  ∀ h : ℕ, ((h+h:ℕ):ℝ) ≤ window B n → h ≤ size n ∧
    (∀ x : Path A, Trip.factor S.ρ (chunk (size n) x) ≤ period (h+h)) ∧
    ∃ τ : ℝ, ArcTest.Tests (marker S e) τ ν ∧ 0 ≤ τ ∧ τ * D ≤ period (h+h)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem timing (d : IntegrableWords p S)
    {ν : ∀ g, Measure (Word A g)} (law : Series p (marker S e) β ν)
    (pD : 0 < D) (pB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, Fits S e D B n (ν (size n)) := by
  obtain ⟨α,pa,base⟩ := d.loss_floor
  have l := (ladders pa base).1
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [size_large.eventually law.arc, horizon pB zero_lt_one 0,
    horizon (show 0 < B*Real.log 2/α by positivity) zero_lt_one 0,
    horizon (show 0 < B*Real.log 2 by positivity) law.positive (Real.log D)]
    with n hd len pilot large
  simp only [Real.rpow_one,add_zero] at len pilot
  intro h hh
  have enough := hh.trans len
  have u := mul_le_mul_of_nonneg_right hh lp.le
  rw [window,Nat.cast_add] at u
  rw [window,div_mul_eq_mul_div] at pilot
  rw [window] at large
  refine ⟨(Nat.le_add_right h h).trans (by exact_mod_cast enough),?_,_,hd,
    (Real.exp_pos _).le,?_⟩
  · intro x
    have ll := l.lower (size n) x
    unfold front spanCost at ll
    rw [← ArcTest.depth_two,←Real.log_le_iff_le_exp (Trip.factor_pos S.pos _)]
    unfold ArcTest.depth
    linarith only [ll,(div_le_iff₀ pa).mp pilot,u]
  · rw [← ArcTest.depth_two,←Real.exp_log pD,←Real.exp_add,Real.exp_le_exp]
    unfold ArcTest.depth
    linarith only [u,large]
end Mission
end CutOverlaps.History.Junction
end
