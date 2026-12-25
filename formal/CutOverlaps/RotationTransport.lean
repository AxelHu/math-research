import CutOverlaps.RotationOrbit

/-! Compare two word tests through a coupling. Nothing is required
of the functions outside the support except measurability and the
unit bounds. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Transport
open Windows Book Orbit
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → ℝ} {R : Ω → Ω → Prop} {a : ℝ}

def coupling (ν : Measure Ω) (R : Ω → Ω → Prop) (a : ℝ) :=
  ∃ Q : Measure (Ω × Ω), IsProbabilityMeasure Q ∧ Q.map Prod.fst = ν ∧
    Q.map Prod.snd = ν ∧ Q.real {w | ¬ R w.1 w.2} ≤ a

theorem compare (h : coupling ν R a) (it : Integrable f ν) (jt : Integrable g ν)
    (mf : Measurable f) (mg : Measurable g)
    (upper : ∀ x, f x ≤ 1) (lower : ∀ y, 0 ≤ g y)
    (ok : ∀ x y, R x y → f x ≤ g y) :
    (∫ x, f x ∂ν) ≤ (∫ y, g y ∂ν) + a := by
  obtain ⟨Q,prob,left,right,small⟩ := h
  let E := {w : Ω × Ω | g w.2 < f w.1}
  have meas : MeasurableSet E := measurableSet_lt (mg.comp measurable_snd) (mf.comp measurable_fst)
  have le : Q.real E ≤ a := by
    refine (measureReal_mono ?_ (measure_ne_top Q _)).trans small
    exact fun w hw hit => (not_lt.mpr (ok w.1 w.2 hit)) hw
  have h₁ := integral_map (μ:=Q) measurable_fst.aemeasurable mf.aestronglyMeasurable
  have h₂ := integral_map (μ:=Q) measurable_snd.aemeasurable mg.aestronglyMeasurable
  rw [left] at h₁
  rw [right] at h₂
  rw [h₁,h₂]
  have fi : Integrable (fun w : Ω × Ω => f w.1) Q :=
    (show Integrable f (Q.map Prod.fst) from left.symm ▸ it).comp_measurable measurable_fst
  have gi : Integrable (fun w : Ω × Ω => g w.2) Q :=
    (show Integrable g (Q.map Prod.snd) from right.symm ▸ jt).comp_measurable measurable_snd
  have ic : Integrable (E.indicator (fun _ => (1:ℝ))) Q := (integrable_const _).indicator meas
  have cost := integral_mono fi (gi.add ic) (show ∀ w : Ω × Ω,
      f w.1 ≤ g w.2 + E.indicator (fun _ => (1:ℝ)) w from by
    intro w
    by_cases he : w ∈ E
    · rw [indicator_of_mem he]
      exact (upper _).trans (le_add_of_nonneg_left (lower _))
    rw [indicator_of_notMem he,add_zero]
    exact not_lt.mp he)
  simp only [Pi.add_apply] at cost
  rw [integral_add gi ic,integral_indicator meas,setIntegral_const,smul_eq_mul,mul_one] at cost
  exact cost.trans (add_le_add le_rfl le)


end Transport
end CutOverlaps.Dictionary.MetricCode
end

/-! Round any relative loss to a coarser integer label within
a factor two. A rotation error of order 2^(-3h) then costs at most
one additional fine mesh. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Transport
open Windows Book Orbit

def level (l : ℝ) := ⌈bits l⌉₊

theorem levels {l : ℝ} (live : 0 < l) (ok : l ≤ 1) :
    period (level l) ≤ l ∧ l ≤ 2*period (level l) := by
  have h : ↑(level l) < bits l + 1 := Nat.ceil_lt_add_one (bits_nonneg live.le ok)
  constructor
  · apply (Ball.order (period_pos _) live).mp
    rw [period,Angles.bits_tolerance]
    exact Nat.le_ceil _
  have eq : 2*period (level l) = tolerance ((level l:ℝ)-1) := by
    simpa only [period,pow_one,Nat.cast_one] using tolerance_cost 1 (level l)
  rw [eq]
  apply (Ball.order live (tolerance_pos _)).mp
  rw [Angles.bits_tolerance]
  linarith only [h]

theorem safe {h : ℕ} (ph : 0 < h) : 2*period (3*h) ≤ period (h+h) := by
  have le : period (3*h) ≤ period (h+h+1) :=
    tolerance_anti (Nat.cast_le.mpr (by omega : h+h+1 ≤ 3*h))
  have one : period 1 = 1/2 := by rw [period,tolerance_nat,pow_one]
  rw [Orbit.mesh,one] at le
  linarith only [le]

variable {K : Type*} [Fintype K] {h j : ℕ} {x y : Space K} {l : ℝ}

theorem scaled (ph : 0 < h) (live : 0 < l) (hi : l ≤ 2*period j)
    (near : dist x y ≤ period (3*h)) :
    dist (l • x) (l • y) ≤ period (j+(h+h)) := by
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg live.le,←dist_eq_norm,Orbit.mesh]
  refine (mul_le_mul hi near dist_nonneg (mul_pos (by norm_num) (period_pos _)).le).trans ?_
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (safe ph) (period_pos _).le


end Transport
end CutOverlaps.Dictionary.MetricCode
end

/-! Read the rounded scale from the scalar product alone. The
rotation affects only the translation of the actual point. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Transport
open Windows Book Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} {M : Set (Turn K)} {m j h w : ℕ} {B D ε γ a : ℝ}
    {θ : Space K} {U : Turn K} {G : ℕ → Set (Path A)}
    {l : ℝ → ℝ} {x y : Path A} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

def angle (s : A → RatioMark K) (m : ℕ) (x : Path A) :=
  (multiply s m x).unitaryPart.symm

def event (T : Finset (Axis K)) (D ε : ℝ) (G : ℕ → Set (Path A))
    (m h w : ℕ) (l : ℝ → ℝ) (θ : Space K) (x : Path A) :=
  let b := l (multiply s m x).ratio
  G (level b) ∩ shifted r norm p T (level b) (h+h) (Arc.threshold D ε h) w
    (placed (angle s m x) b θ)

def score (T : Finset (Axis K)) (D ε : ℝ) (G : ℕ → Set (Path A))
    (m h w : ℕ) (l : ℝ → ℝ) (θ : Space K) (x : Path A) :=
  p.law.real (event r norm p T D ε G m h w l θ x)

theorem known (T : Finset (Axis K)) (D ε : ℝ) (G : ℕ → Set (Path A))
    (m h w : ℕ) (l : ℝ → ℝ) (θ : Space K) :
    (words A m).Known (score r norm p T D ε G m h w l θ) := by
  intro x y hy
  simp only [score,event,angle,multiply_depends s m (show block 0 m y = block 0 m x from hy)]

theorem event_meas (g : ∀ i, MeasurableSet (G i)) (θ : Space K) (x : Path A) :
    MeasurableSet (event r norm p T D ε G m h w l θ x) :=
  (g _).inter (measurable_shifted _ _ _ _ _ _ _ _ _)

theorem score_le (θ : Space K) (x : Path A) :
    score r norm p T D ε G m h w l θ x ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

def matching (s : A → RatioMark K) (m h : ℕ) (U : Turn K) (θ : Space K) (x y : Path A) :=
  (multiply s m x).ratio = (multiply s m y).ratio ∧
    dist (angle s m x θ) (angle s m y (U θ)) ≤ period (3*h)

def stable (s : A → RatioMark K) (V : Plane K) (M : Set (Turn K))
    (ν : Measure (Path A)) (m h : ℕ) (B : ℝ) :=
  ∀ θ ∈ Vᗮ, ‖θ‖ ≤ B → ∀ U ∈ M, coupling ν (matching s m h U θ) (period (3*h))


end Transport
end CutOverlaps.Dictionary.MetricCode
end

/-! A transport with small rotation error increases the target
radius by just one final mesh. The common restriction is preserved
because the transported words have exactly the same scalar. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Transport
open Windows Book Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} {M : Set (Turn K)} {m j h w : ℕ} {B D ε γ a : ℝ}
    {θ : Space K} {U : Turn K} {G : ℕ → Set (Path A)}
    {l : ℝ → ℝ} {x y : Path A} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

theorem shift_mono {u v : Space K} {t : ℝ} (close : dist u v ≤ period (j+(h+h))) :
    shifted r norm p T j (h+h) t w u ⊆ shifted r norm p T j (h+h) t (w+1) v := by
  rintro x ⟨y,hy,hit⟩
  refine ⟨y,hy,(dist_triangle _ (Natural.code r norm x+u) _).trans_lt ?_⟩
  rw [dist_add_left,dist_comm v u,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm ((w:ℝ)*_)]
  exact add_lt_add_of_le_of_lt close hit

theorem pass (ph : 0 < h) (ok : ∀ z, l (multiply s m z).ratio ∈ Ioc (0:ℝ) 1)
    (same : matching s m h U θ x y) :
    score r norm p T D ε G m h w l θ x ≤ score r norm p T D ε G m h (w+1) l (U θ) y := by
  have lo := ok y
  have hi := (levels lo.1 lo.2).2
  simp only [score,event,same.1]
  refine measureReal_mono ?_ (measure_ne_top p.law _)
  exact inter_subset_inter Subset.rfl (shift_mono r norm p (scaled ph lo.1 hi same.2))

theorem transport (ph : 0 < h) (ok : ∀ z, l (multiply s m z).ratio ∈ Ioc (0:ℝ) 1)
    (input : coupling ν (matching s m h U θ) (period (3*h))) :
    (∫ x, score r norm p T D ε G m h w l θ x ∂ν) ≤
    (∫ x, score r norm p T D ε G m h (w+1) l (U θ) x ∂ν) + period (3*h) := by
  have f := known r norm p T D ε G m h w l θ
  have g := known r norm p T D ε G m h (w+1) l (U θ)
  exact compare input (f.integrable ν) (g.integrable ν) f.measurable g.measurable
    (score_le _ _ _ _) (fun _ => measureReal_nonneg)
    (fun _ _ same => pass r norm p ph ok same)


end Transport
end CutOverlaps.Dictionary.MetricCode
end

/-! Interchange the finite family of sampled rotations with the
intervening word. The empirical probability per word is already
bounded, before performing the transport. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Transport
open Windows Book Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} {M : Set (Turn K)} {m j h w : ℕ} {B D ε γ a : ℝ}
    {θ : Space K} {U : Turn K} {G : ℕ → Set (Path A)}
    {l : ℝ → ℝ} {x y : Path A} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

theorem finite {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b t : ℝ} (f : I → Ω → ℝ)
    (it : ∀ i, Integrable (f i) μ)
    (bound : ∀ x, ∑ i, f i x ≤ Fintype.card I * a)
    (price : ∀ i, t ≤ (∫ x, f i x ∂μ) + b) : t ≤ a+b := by
  have le := integral_mono (integrable_finset_sum _ (fun i _ => it i))
    (integrable_const _) bound
  rw [integral_finset_sum _ (fun i _ => it i),integral_const,probReal_univ,one_smul] at le
  have low := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => price i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,nsmul_eq_mul] at low
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α:=I)) : (0:ℝ) < _)
  rw [mul_add]
  exact low.trans (add_le_add le le_rfl)

theorem tested (ph : 0 < h) (ok : ∀ z, l (multiply s m z).ratio ∈ Ioc (0:ℝ) 1)
    (input : stable s V M ν m h B) (onV : θ ∈ Vᗮ) (cap : ‖θ‖ ≤ B)
    (U : Fin (steps ε h) → Turn K) (allowed : ∀ i, U i ∈ M)
    (averaged : ∀ (Q : Turn K) (j : ℕ) (d : ℝ), period j ≤ d → d ≤ 2*period j →
      (∑ i, p.law.real (G j ∩ shifted r norm p T j (h+h) (Arc.threshold D ε h)
        (w+1) (placed Q d (U i θ)))) ≤ steps ε h * tolerance (a*h)) :
    (∫ x, score r norm p T D ε G m h w l θ x ∂ν) ≤ tolerance (a*h) + period (3*h) := by
  have live : 0 < steps ε h := Nat.ceil_pos.mpr (inv_pos.mpr (tolerance_pos _))
  letI : Nonempty (Fin (steps ε h)) := ⟨⟨0,live⟩⟩
  let f i := score r norm p T D ε G m h (w+1) l (U i θ)
  refine finite (μ:=ν) f (fun _ => (known r norm p _ _ _ _ _ _ _ _ _).integrable ν) ?_
    (fun i => transport r norm p ph ok (input θ onV cap _ (allowed i)))
  intro x
  rw [Fintype.card_fin]
  have h₁ := levels (ok x).1 (ok x).2
  exact averaged (angle s m x) _ _ h₁.1 h₁.2


end Transport
end CutOverlaps.Dictionary.MetricCode
end

/-! The high list cannot be hit often by a transported moving
vector. One common restriction works for every admissible word
law, scalar function and moving vector. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Transport
open Windows Book Orbit
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    {V F L : Plane K}
variable (r : ClockRange s) (norm : Layout.normalized s c)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] (p : Process A)
variable {T : Finset (Axis K)} {M : Set (Turn K)} {m j h w : ℕ} {B D ε γ a : ℝ}
    {θ : Space K} {U : Turn K} {G : ℕ → Set (Path A)}
    {l : ℝ → ℝ} {x y : Path A} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

def Hit (T : Finset (Axis K)) (V F : Plane K) (M : Set (Turn K))
    (D ε γ B a : ℝ) (h w : ℕ) :=
  ∃ G : ℕ → Set (Path A), (∀ j : ℕ, MeasurableSet (G j) ∧ p.law.real (G j)ᶜ ≤ γ) ∧
    ∀ (m : ℕ) (ν : Measure (Path A)), IsProbabilityMeasure ν → stable s V M ν m h B →
      ∀ l : ℝ → ℝ, (∀ z, l (multiply s m z).ratio ∈ Ioc (0:ℝ) 1) →
      ∀ θ ∈ Vᗮ, ‖θ‖ ≤ B → tolerance (ε/2*h) ≤ ‖active F θ‖ →
        (∫ x, score r norm p T D ε G m h w l θ x ∂ν) ≤ tolerance (a*h)

theorem hits (input : tangent V F M) (data : Arc.Lists r norm p T D ε)
    (pb : 0 < B) (pe : 0 < ε) (pg : 0 < γ) :
    ∃ b : ℕ, 0 < b ∧ ∀ w : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop,
      Hit r norm p T V F M D ε γ B a (b*N) w := by
  obtain ⟨b,live,use⟩ := experiments r norm p input data pb pe pg
  refine ⟨b,live,fun w => ?_⟩
  obtain ⟨c,pc,base⟩ := use (w+1)
  obtain ⟨a,pa,cheap⟩ := Arc.shrink pc (by norm_num : (0:ℝ)<3) 1
  obtain ⟨n,hn⟩ := eventually_atTop.mp cheap
  refine ⟨a,pa,?_⟩
  filter_upwards [base,eventually_ge_atTop n,eventually_gt_atTop 0] with N ready big pn
  obtain ⟨G,good,draw⟩ := ready
  refine ⟨G,good,fun m ν prob stable l ok θ hv cap far => ?_⟩
  obtain ⟨U,allowed,low⟩ := draw θ hv cap far
  refine (tested r norm p (Nat.mul_pos live pn) ok stable hv cap U allowed low).trans ?_
  have bill := hn (b*N) (big.trans (Nat.le_mul_of_pos_left N live))
  rw [period,Nat.cast_mul (3:ℕ),Nat.cast_ofNat]
  linarith only [bill,tolerance_pos (c*↑(b*N))]


end Transport
end CutOverlaps.Dictionary.MetricCode
end
