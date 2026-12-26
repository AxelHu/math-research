import CutOverlaps.ConformalDecay
import CutOverlaps.FirstReport
import CutOverlaps.RatioRate
import MobiusOverlaps.Transfer

/-! Distinct-map pressure sums. All ambient maps over one restriction
have the same actual derivative supremum. Summing masses over the
fibre therefore preserves scale and introduces exactly the weight
loss bounded in the finite refinement theorem. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Classical
open MobiusOverlaps.Small

theorem bucket_sum {A X Y : Type*} [Fintype A] (u : A → X) (v : X → Y) (w : X → ℝ) :
    (∑ y : range (v ∘ u), ∑ x ∈ bucket u (v ∘ u) y.val, w x) =
    ∑ x ∈ Finset.univ.image u, w x := by
  let S := Finset.univ.image u
  let T := Finset.univ.image (v ∘ u)
  have inT (y : Y) : y ∈ T ↔ y ∈ range (v ∘ u) := by simp [T,mem_range]
  have maps : ∀ x ∈ S, v x ∈ T := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact (inT _).mpr (mem_range_self _)
  have eq (y : Y) : bucket u (v ∘ u) y = S.filter (fun x => v x = y) := by
    ext x
    rw [mem_bucket,Finset.mem_filter]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨Finset.mem_image_of_mem u (Finset.mem_univ _),ha⟩
    rintro ⟨hx,h⟩
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨a,h,rfl⟩
  rw [←Finset.sum_subtype T inT (fun y => ∑ x ∈ bucket u (v ∘ u) y, w x)]
  simp only [eq]
  exact Finset.sum_fiberwise_of_maps_to maps w

abbrev Ambient (E : Type*) := Option E → Option E

def cut (K : Set E) (X : Ambient E) (x : sphere (hull K)) := X x

variable {A : Type*} {K : Set E} (f : A → Lift E)

abbrev Maps (K : Set E) (n : ℕ) :=
  range ((cut K) ∘ (full (n := n) f))

def sizeOn (K : Set E) {n : ℕ} (y : Maps f K n) :=
  size K (full f y.property.choose)

def massOn (K : Set E) {n : ℕ} (p : Ambient E → ℝ) (y : Maps f K n) [Fintype A] :=
  ∑ X ∈ bucket (full (n := n) f) ((cut K) ∘ full f) y.val, p X

variable [Nontrivial E] [FiniteDimensional ℝ E] (inv : ∀ i, (f i).forward K)
    (rich : Rich K) (compact : IsCompact K)

include inv rich compact in
theorem sizeOn_pos {n : ℕ} (y : Maps f K n) : 0 < sizeOn f K y :=
  word_positive f inv y.property.choose rich.1 compact

include inv rich in
theorem sizeOn_eq {n : ℕ} (y : Maps f K n) (w : Fin n → A)
    (eq : cut K (full f w) = y.val) : sizeOn f K y = size K (full f w) :=
  word_size f inv y.property.choose w rich (y.property.choose_spec.trans eq.symm)

variable [Fintype A]

def ambientSum (K : Set E) (p : Ambient E → ℝ) (n : ℕ) (r s : ℝ) :=
  ∑ X ∈ Finset.univ.image (full (n := n) f), (p X)^r * (size K X)^s

def intrinsicSum (K : Set E) (p : Ambient E → ℝ) (n : ℕ) (r s : ℝ) :=
  ∑ y : Maps f K n, (massOn f K p y)^r * (sizeOn f K y)^s

include inv rich in
theorem fine_expression (p : Ambient E → ℝ) (n : ℕ) (r s : ℝ) :
    (∑ y : Maps f K n, ∑ X ∈ bucket (full (n := n) f) (cut K ∘ full f) y.val,
      (p X)^r * (sizeOn f K y)^s) = ambientSum f K p n r s := by
  rw [ambientSum,←bucket_sum (full (n := n) f) (cut K) (fun X => (p X)^r * (size K X)^s)]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl ?_)
  intro X hx
  obtain ⟨w,hw,rfl⟩ := mem_bucket.mp hx
  rw [sizeOn_eq f inv rich y w hw]

end CutOverlaps.Lorentz
end

/-! At most two normal coordinates contribute no asymptotic entropy.
The finite bound on the conditional entropy is uniform in the law;
in particular no independence or letter positivity is required. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts
open scoped Classical
variable [FiniteDimensional ℝ E] {A : Type*} {K : Set E}
    (f : A → Lift E) (inv : ∀ i, (f i).forward K)

open Cells Filter Topology MeasureTheory MobiusOverlaps.Small

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [Fintype A]

theorem refinement (n : ℕ) :
    (productLabel (ambient f) n).refines (productLabel (intrinsic f inv) n) := by
  intro x y h
  have same := (product_eq _ _ _ _).mp h
  apply (product_eq _ _ _ _).mpr
  funext z
  apply Subtype.ext
  rw [intrinsic_read,intrinsic_read,←ambient_read,←ambient_read,same]

theorem short_lists (n N : ℕ)
    (bound : ∀ base : sphere (hull K) → Option E, fibre f n base ≤ N) :
    Lists (productLabel (ambient f) n) (productLabel (intrinsic f inv) n) N := by
  intro x
  let base := restricted (K := K) f (block 0 n x)
  let S := full f '' {w : Fin n → A | restricted (K := K) f w = base}
  have finite : S.Finite := (Set.toFinite _).image _
  let cell (T : Option E → Option E) := {w : Path A | full f (block 0 n w) = T}
  have small : finite.toFinset.card ≤ N := by
    rw [←Set.ncard_eq_toFinset_card S finite]
    exact bound base
  refine ⟨finite.toFinset.image cell,Finset.card_image_le.trans small,?_⟩
  intro y hy
  have eq := (intrinsic_eq f inv n y x).mp ((product_eq _ _ _ _).mp hy)
  refine Finset.mem_image.mpr ⟨full f (block 0 n y),
    finite.mem_toFinset.mpr ⟨_,eq,rfl⟩,?_⟩
  ext w
  rw [product_eq,ambient_eq]
  rfl

theorem budget_bound (m n : ℕ) (hn : 0 < n) : MobiusOverlaps.Small.budget m n ≤ (n+1)^(2*m+1) := by
  rw [MobiusOverlaps.Small.budget,pow_succ,pow_mul, mul_comm _ (n+1)]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by nlinarith) _)

variable (rich : Rich K) (cod : codimension K ≤ 2) (p : Process A)

include rich cod in
theorem entropy_price {n : ℕ} (hn : 0 < n) :
    entropyOf p (productLabel (ambient f) n) ≤
      entropyOf p (productLabel (intrinsic f inv) n) +
        ((2*Fintype.card A+1:ℕ):ℝ) * (Real.log (n+1)/Real.log 2) := by
  have lists := short_lists f inv n ((n+1)^(2*Fintype.card A+1))
    (fun base => (polynomial_fibre f inv rich n base cod).trans (budget_bound _ _ hn))
  have price := lists.price p.law (by positivity) MeasurableSet.univ
  rw [probReal_univ,one_mul,bits,Nat.cast_pow,Nat.cast_add,Nat.cast_one,one_div,
    Real.log_inv,neg_neg,Real.log_pow,mul_div_assoc] at price
  have eq := swap_cost p (productLabel (ambient f) n) (productLabel (intrinsic f inv) n)
  have nn := entropy_nonneg p.law MeasurableSet.univ (productLabel (intrinsic f inv) n)
    (productLabel (ambient f) n)
  exact (le_add_of_nonneg_right nn).trans (eq.le.trans (add_le_add le_rfl price))

include rich cod in
theorem rate_eq : rateOf (ambient f) p = rateOf (intrinsic f inv) p := by
  have base := rate_limit (intrinsic f inv) p
  have high := rate_limit (ambient f) p
  have upper := base.add (Dictionary.Similarity.negligible (2*Fintype.card A+1:ℕ))
  rw [add_zero] at upper
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto high upper ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [←add_div]
    exact div_le_div_of_nonneg_right (entropy_price f inv rich cod p hn) (Nat.cast_nonneg _)
  exact le_of_tendsto_of_tendsto base high (Eventually.of_forall fun n =>
    div_le_div_of_nonneg_right (Components.entropy_refinement p (refinement f inv n))
      (Nat.cast_nonneg _))

end CutOverlaps.Lorentz
end

/-! Equality of the full and restricted pressure limits in
codimension at most two. Both sums count each distinct map exactly
once. At r = 0 this is ordinary pressure, with no law required. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Small Filter Topology
open scoped Classical

theorem binary_limit (u : ℕ → ℝ) (t : ℝ) :
    Tendsto (fun n : ℕ => Real.log (u n) / Real.log 2 / n) atTop (𝓝 t) ↔
      Tendsto (fun n : ℕ => Real.log (u n) / n) atTop (𝓝 (t * Real.log 2)) := by
  have nz : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  constructor
  · intro lim
    apply (lim.mul_const (Real.log 2)).congr
    intro n
    rw [div_right_comm,div_mul_cancel₀ _ nz]
  intro lim
  have h := lim.div_const (Real.log 2)
  rw [mul_div_cancel_right₀ _ nz] at h
  exact h.congr fun _ => div_right_comm _ _ _

variable [Nontrivial E] [FiniteDimensional ℝ E] {A : Type*} [Fintype A] [Nonempty A]
    {K : Set E} (f : A → Lift E) (inv : ∀ i, (f i).forward K)
    (rich : Rich K) (compact : IsCompact K) (cod : codimension K ≤ 2)

include inv rich compact cod

theorem pressure_iff (p : ℕ → Ambient E → ℝ)
    (hp : ∀ n, ∀ w : Fin n → A, 0 < p n (full f w)) {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1)
    (s t : ℝ) :
    Tendsto (fun n : ℕ => Real.log (intrinsicSum f K (p n) n r s) / Real.log 2 / n)
      atTop (𝓝 t) ↔
    Tendsto (fun n : ℕ => Real.log (ambientSum f K (p n) n r s) / Real.log 2 / n)
      atTop (𝓝 t) := by
  let F (n : ℕ) : Fibres (Ambient E) (Maps f K n) (MobiusOverlaps.Small.budget (Fintype.card A) n) :=
    ofWords (full (n := n) f) (cut K) (p n) (hp n) (polynomial_fibre f inv rich n · cod)
  let w (n : ℕ) (y : Maps f K n) := (sizeOn f K y)^s
  have hw : ∀ n y, 0 < w n y := fun _ y =>
    Real.rpow_pos_of_pos (sizeOn_pos f inv rich compact y) _
  have fine (n : ℕ) : (F n).fineSum r (w n) = ambientSum f K (p n) n r s :=
    fine_expression f inv rich _ _ _ _
  have coarse (n : ℕ) : (F n).coarseSum r (w n) = intrinsicSum f K (p n) n r s := rfl
  have equiv := pressure_rate_iff F (subexp_budget _) lo hi hw (s := t * Real.log 2)
  rw [binary_limit,binary_limit]
  simpa only [fine,coarse] using equiv

theorem ordinary_iff (s t : ℝ) :
    Tendsto (fun n : ℕ => Real.log (∑ y : Maps f K n, (sizeOn f K y)^s) / Real.log 2 / n)
      atTop (𝓝 t) ↔
    Tendsto (fun n : ℕ => Real.log (∑ X ∈ Finset.univ.image (full (n := n) f),
      (size K X)^s) / Real.log 2 / n) atTop (𝓝 t) := by
  simpa only [intrinsicSum,ambientSum,Real.rpow_zero,one_mul] using
    pressure_iff f inv rich compact cod (fun _ _ => 1) (fun _ _ => one_pos)
      (le_refl 0) zero_le_one s t

end CutOverlaps.Lorentz
end

/-! Every orbit from the original domain is in the core after the
innermost letter. The diameter estimate is uniform in the starting
point even for unbounded domains. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

namespace Lift
variable (F G : Lift E)

theorem land_eval {J : Set E} (h : F.lands Ω J) {x : E} (hx : x ∈ Ω) :
    evaluate F.act x ∈ J ∧ F.act (some x) = some (evaluate F.act x) := by
  obtain ⟨y,hy,e⟩ := h _ hx
  rw [evaluate,e]
  exact ⟨hy,rfl⟩

theorem eval_mem (h : F.forward Ω) {x : E} (hx : x ∈ Ω) : evaluate F.act x ∈ Ω :=
  (F.land_eval h hx).1

theorem eval_eq (h : F.forward Ω) {x : E} (hx : x ∈ Ω) :
    F.act (some x) = some (evaluate F.act x) := (F.land_eval h hx).2

theorem eval_mul (h : G.forward Ω) {x : E} (hx : x ∈ Ω) :
    evaluate (F*G).act x = evaluate F.act (evaluate G.act x) := by
  unfold evaluate
  rw [act_mul,G.eval_eq h hx]
  rfl

theorem eval_cont [FiniteDimensional ℝ E] (h : F.forward Ω) {x : E} (hx : x ∈ Ω) :
    ContinuousAt (evaluate F.act) x :=
  (F.value_smooth (F.regular h hx)).continuousAt.congr (F.germ h hx).symm

end Lift

namespace Core
variable (q : Core Ω f)

def error (n : ℕ) := q.c.constant * q.c.ratio ^ n * q.c.M

theorem small : Tendsto q.error atTop (𝓝 0) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one q.c.ratio_pos.le q.c.ratio_lt
  simpa only [error,mul_zero,zero_mul] using (decay.const_mul q.c.constant).mul_const q.c.M

include q in
theorem path_forward (n : ℕ) (w : Path A) : (multiply f n w).forward Ω := by
  rw [←product_path]
  exact product_forward f q.global _

theorem close (n : ℕ) (w : Path A) {x y : E} (hx : x ∈ q.I) (hy : y ∈ q.I) :
    dist (evaluate (multiply f n w).act x) (evaluate (multiply f n w).act y) ≤ q.error n := by
  rw [←product_path]
  have h := product_forward f q.acts (List.ofFn (block 0 n w))
  have bound := q.c.shrink f q.inner _ hx hy (Lift.eval_eq _ h hx) (Lift.eval_eq _ h hy)
  rw [List.length_ofFn] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (q.c.length _ hx _ hy)
    (mul_nonneg q.c.constant_pos.le (pow_nonneg q.c.ratio_pos.le _)))

theorem close_domain (n : ℕ) (w : Path A) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    dist (evaluate (multiply f (n+1) w).act x)
      (evaluate (multiply f (n+1) w).act y) ≤ q.error n := by
  rw [multiply,Lift.eval_mul _ _ (q.global _) hx,Lift.eval_mul _ _ (q.global _) hy]
  exact q.close n w (Lift.land_eval _ (q.lands _) hx).1 (Lift.land_eval _ (q.lands _) hy).1

end Core

end CutOverlaps.Lorentz
end

/-! Interfaces in terms of the actual Möbius maps. No normal factor,
lifting data, or identification of coincident products is supplied by
the caller. An infinite forward-invariant compact set suffices. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Small Module Filter Topology
open MobiusOverlaps.Cuts (Process)
open scoped Classical

variable [FiniteDimensional ℝ E] {K : Set E} {A : Type*}
    (g : A → Ambient E) (mob : ∀ i, Mobius (g i))
    (inv : ∀ i, MapsTo (g i) (some '' K) (some '' K))
    (infinite : K.Infinite) (compact : IsCompact K)

/- The linear lifting never changes the actual functions, even on
the point at infinity. -/
omit [FiniteDimensional ℝ E] in
theorem full_word (f : A → Lift E) (eq : ∀ i, ⇑(f i).act = g i)
    {n : ℕ} (w : Fin n → A) : full f w = MobiusOverlaps.Small.word g w := by
  have e : (fun i => ⇑(f i).act) = g := funext eq
  unfold full MobiusOverlaps.Small.word
  rw [product_act,e]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem has_points (live : K.Infinite) : Nontrivial E := by
  obtain ⟨x,hx⟩ := live.nonempty
  obtain ⟨y,_,_,_,ne,_⟩ := (rich_infinite live).2 _ hx
  exact ⟨x,y,ne⟩

include mob inv infinite in
theorem geometry :
    (1 ≤ dimension K ∧ dimension K ≤ finrank ℝ E) ∧
    (∀ i, g i '' sphere (hull K) = sphere (hull K)) ∧
    ∀ {n m : ℕ} (w : Fin n → A) (v : Fin m → A),
      ((∀ x ∈ K, MobiusOverlaps.Small.word g w (some x) = MobiusOverlaps.Small.word g v (some x)) ↔
        EqOn (MobiusOverlaps.Small.word g w) (MobiusOverlaps.Small.word g v) (sphere (hull K))) ∧
      (EqOn (MobiusOverlaps.Small.word g w) (MobiusOverlaps.Small.word g v) (sphere (hull K)) →
        (∀ x ∈ K, ‖fderiv ℝ (evaluate (MobiusOverlaps.Small.word g w)) x‖ =
          ‖fderiv ℝ (evaluate (MobiusOverlaps.Small.word g v)) x‖) ∧
        size K (MobiusOverlaps.Small.word g w) = size K (MobiusOverlaps.Small.word g v)) := by
  letI : Nontrivial E := has_points infinite
  obtain ⟨f,eq,hf⟩ := Mobius.family g mob inv
  have rich := rich_infinite infinite
  refine ⟨dimension_range rich,?_,?_⟩
  · intro i
    rw [←eq i]
    exact (f i).sphere_onto (hf i)
  intro n m w v
  rw [←full_word g f eq w,←full_word g f eq v]
  let X := product f (List.ofFn w)
  let Y := product f (List.ofFn v)
  have px : X.forward K := product_forward f hf _
  have py : Y.forward K := product_forward f hf _
  refine ⟨X.restriction_iff Y rich,fun h => ⟨?_,X.size_eq px Y py rich h⟩⟩
  intro x hx
  change ‖fderiv ℝ (evaluate X.act) x‖ = ‖fderiv ℝ (evaluate Y.act) x‖
  rw [X.factor px hx,Y.factor py hx]
  exact X.scale_eq Y rich h (in_hull hx)

include mob inv infinite compact in
theorem word_maximum {n : ℕ} (w : Fin n → A) :
    0 < size K (MobiusOverlaps.Small.word g w) ∧ ∃ x ∈ K,
      size K (MobiusOverlaps.Small.word g w) = ‖fderiv ℝ (evaluate (MobiusOverlaps.Small.word g w)) x‖ := by
  letI : Nontrivial E := has_points infinite
  obtain ⟨f,eq,hf⟩ := Mobius.family g mob inv
  rw [←full_word g f eq w]
  let X := product f (List.ofFn w)
  have px : X.forward K := product_forward f hf _
  obtain ⟨x,hx,max⟩ := X.maximum px infinite.nonempty compact
  exact ⟨X.size_pos px infinite.nonempty compact,x,hx,max.trans (X.factor px hx).symm⟩

def action (i : A) : Function.End (Option E) := g i

variable [Fintype A] (cod : codimension K ≤ 2)
include mob inv infinite cod

theorem full_multiplicity (n : ℕ) (X : sphere (hull K) → Option E) :
    (MobiusOverlaps.Small.word g '' {w : Fin n → A | cut K (MobiusOverlaps.Small.word g w) = X}).ncard ≤ MobiusOverlaps.Small.budget (Fintype.card A) n := by
  obtain ⟨f,eq,hf⟩ := Mobius.family g mob inv
  have e : (MobiusOverlaps.Small.word (n := n) g) = full f := funext fun w => (full_word g f eq w).symm
  rw [e]
  exact polynomial_fibre f hf (rich_infinite infinite) n X cod

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem entropy :
    ∃ h : A → Function.End (sphere (hull K)),
      (∀ i x, (h i x).val = g i x) ∧
      ∀ p : Process A, rateOf (action g) p = rateOf h p := by
  obtain ⟨f,eq,hf⟩ := Mobius.family g mob inv
  refine ⟨intrinsic f hf,fun i x => congrFun (eq i) x,?_⟩
  intro p
  have e : (action g) = ambient f :=
    funext fun i => funext fun x => (congrFun (eq i) x).symm
  rw [e]
  exact rate_eq f hf (rich_infinite infinite) cod p

end CutOverlaps.Lorentz
end
