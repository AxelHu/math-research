import CutOverlaps.AngleCosts
import CutOverlaps.ConformalRestrictions
import CutOverlaps.Peak

/-! A pole outside the domain gives one distortion bound for all
products, including those that fix infinity. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

theorem Lift.pole_weight (F : Lift E) {p x y : E}
    (pole : F.act (some p) = none) (finite : F.act (some x) = some y) :
    F.weight (some x) * F.weight (some p) = dist x p ^ 2 / 2 := by
  have eq := F.rays (some x) (some p)
  rw [finite,pole,pair_infty,pair_finite] at eq
  linarith only [eq]

namespace Collar

variable {I U : Set E} (c : Collar I U) {x y p : E}

def distortion := (1 + c.M / c.δ) ^ 2

omit [InnerProductSpace ℝ E] in
theorem distortion_ge : 1 ≤ c.distortion :=
  one_le_pow₀ (le_add_of_nonneg_right (div_pos c.radius c.margin).le)

omit [InnerProductSpace ℝ E] in
theorem distortion_pos : 0 < c.distortion := one_pos.trans_le c.distortion_ge

omit [InnerProductSpace ℝ E] in
theorem pole_distance (hx : x ∈ I) (hy : y ∈ I) (hp : p ∉ U) :
    dist y p ≤ (1 + c.M / c.δ) * dist x p := by
  have far := c.far x hx p hp
  rw [dist_comm p x] at far
  calc
    _ ≤ dist y x + dist x p := dist_triangle _ _ _
    _ ≤ c.M + dist x p := add_le_add_left (c.length _ hy _ hx) _
    _ ≤ _ := by
      rw [add_mul,one_mul,add_comm]
      apply add_le_add le_rfl
      exact (div_mul_cancel₀ c.M c.margin.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left far (div_pos c.radius c.margin).le)

theorem compare (F : Lift E) (h : F.forward U) (hx : x ∈ I) (hy : y ∈ I) :
    F.scale (some x) ≤ c.distortion * F.scale (some y) := by
  have ex := F.eval_eq h (c.sub hx)
  have ey := F.eval_eq h (c.sub hy)
  obtain ⟨p,hp⟩ := F.act.surjective none
  cases p with
  | none =>
    rw [F.at_infty hp ex,F.at_infty hp ey]
    exact le_mul_of_one_le_left (F.pos _).le c.distortion_ge
  | some p =>
    have out : p ∉ U := by
      intro hmem
      rw [F.eval_eq h hmem] at hp
      contradiction
    rw [Lift.scale,Lift.scale,←div_eq_mul_inv,le_div_iff₀ (F.pos _),inv_mul_le_iff₀ (F.pos _)]
    apply le_of_mul_le_mul_right _ (F.pos (some p))
    rw [mul_comm (F.weight (some x)),mul_assoc,F.pole_weight hp ex,F.pole_weight hp ey]
    have bd := pow_le_pow_left₀ dist_nonneg (c.pole_distance hx hy out) 2
    rw [mul_pow] at bd
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right bd zero_le_two

end Collar

end CutOverlaps.Lorentz
end

/-! The actual one-sided coding on the two-sided ambient paths.
All seeds in the original domain have the same limit. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

namespace Core

def point (f : A → Lift E) (o : E) (w : Path A) :=
  limUnder atTop (fun n => evaluate (multiply f n w).act o)

variable [FiniteDimensional ℝ E] (q : Core Ω f) {o : E} (ho : o ∈ Ω)

include q ho

theorem tends (w : Path A) :
    Tendsto (fun n => evaluate (multiply f n w).act o) atTop (𝓝 (point f o w)) := by
  letI := FiniteDimensional.complete ℝ E
  have cauchy : CauchySeq (fun n => evaluate (multiply f n w).act o) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε pos
    obtain ⟨n,small⟩ := (q.small.eventually (gt_mem_nhds pos)).exists
    refine ⟨n+1,?_⟩
    intro k hk
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
    have tail := q.path_forward m (shift (n+1 : ℕ) w)
    rw [multiply_add,Lift.eval_mul _ _ tail ho]
    exact (q.close_domain n w (Lift.eval_mem _ tail ho) ho).trans_lt small
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cauchy
  rwa [point,hx.limUnder_eq]

theorem same {z : E} (hz : z ∈ Ω) (w : Path A) : point f o w = point f z w := by
  have lim := ((q.tends ho w).dist (q.tends hz w)).comp (tendsto_add_atTop_nat 1)
  have bd := le_of_tendsto_of_tendsto' lim q.small fun n => q.close_domain n w ho hz
  exact dist_le_zero.mp bd

theorem member (w : Path A) : point f o w ∈ q.I := by
  apply q.compact.isClosed.mem_of_tendsto ((q.tends ho w).comp (tendsto_add_atTop_nat 1))
  filter_upwards with n
  have tail := q.path_forward n (shift (1:ℕ) w)
  change evaluate (multiply f (n+1) w).act o ∈ q.I
  rw [Nat.add_comm,multiply_add,Lift.eval_mul _ _ tail ho]
  simp only [multiply,Nat.cast_zero,one_mul]
  exact (Lift.land_eval _ (q.lands _) (Lift.eval_mem _ tail ho)).1

theorem prefix_point (n : ℕ) (w : Path A) :
    evaluate (multiply f n w).act (point f o (shift n w)) = point f o w := by
  have lim := (Lift.eval_cont _ (q.path_forward n w)
    (q.inside (q.member ho (shift n w)))).tendsto.comp (q.tends ho (shift n w))
  refine tendsto_nhds_unique lim ?_
  apply ((q.tends ho w).comp (tendsto_add_atTop_nat n)).congr'
  filter_upwards with m
  simp only [Function.comp_apply]
  rw [Nat.add_comm,multiply_add,Lift.eval_mul _ _ (q.path_forward _ _) ho]

theorem step_point (w : Path A) :
    evaluate (f (w 0)).act (point f o (shift 1 w)) = point f o w := by
  simpa only [multiply,Nat.cast_zero,Nat.cast_one,one_mul] using q.prefix_point ho 1 w

end Core

end CutOverlaps.Lorentz
end

/-! A lower exponential bound from the minimum one-letter scale,
and comparison to the maximum on any compact invariant subset. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

namespace Core

variable (q : Core Ω f)

theorem inside_U (i : A) : (f i).forward q.U := by
  intro x hx
  obtain ⟨y,hy,e⟩ := q.inner i x hx
  exact ⟨y,q.c.sub hy,e⟩

theorem compare (w : List A) {x y : E} (hx : x ∈ q.I) (hy : y ∈ q.I) :
    (product f w).scale (some x) ≤ q.c.distortion * (product f w).scale (some y) :=
  q.c.compare _ (product_forward f q.inside_U w) hx hy

variable [FiniteDimensional ℝ E]

theorem lower [Finite A] [Nonempty A] :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ w : List A, ∀ x ∈ q.I,
      b ^ w.length ≤ (product f w).scale (some x) := by
  letI := Fintype.ofFinite A
  have cont (i : A) : ContinuousOn (fun x => (f i).scale (some x)) q.I :=
    fun x hx => ((f i).scale_cont ((f i).regular (q.acts _) hx)).continuousWithinAt
  choose x hx low using fun i => q.compact.exists_isMinOn q.live (cont i)
  let a (i : A) := (f i).scale (some (x i))
  obtain ⟨i,_,minimal⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  let b := min (a i) (1/2)
  have pos : 0 < b := lt_min ((f i).scale_pos _) (by norm_num)
  refine ⟨b,pos,lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro w z hz
  induction w with
  | nil =>
    change b ^ 0 ≤ (1:ℝ)⁻¹
    rw [pow_zero,inv_one]
  | cons j w ih =>
    obtain ⟨y,hy,e⟩ := product_forward f q.acts w _ hz
    have step : b ≤ (f j).scale (some y) :=
      (min_le_left _ _).trans ((minimal j (Finset.mem_univ _)).trans (low j hy))
    rw [List.length_cons,pow_succ',product,Lift.scale_mul,e]
    exact mul_le_mul step ih (pow_nonneg pos.le _) ((f j).scale_pos _).le

end Core

variable [FiniteDimensional ℝ E] [Nontrivial E] {K : Set E}

theorem Lift.le_size (F : Lift E) (inv : F.forward K) (compact : IsCompact K)
    {x : E} (hx : x ∈ K) : F.scale (some x) ≤ size K F.act := by
  have cont : ContinuousOn (fun z => ‖fderiv ℝ (evaluate F.act) z‖) K := by
    have hc : ContinuousOn (fun z => F.scale (some z)) K :=
      fun z hz => (F.scale_cont (F.regular inv hz)).continuousWithinAt
    exact hc.congr (fun z hz => F.factor inv hz)
  exact le_csSup (compact.image_of_continuousOn cont).bddAbove ⟨x,hx,F.factor inv hx⟩

theorem Lift.size_mul (F G : Lift E) (hF : F.forward K) (hG : G.forward K)
    (live : K.Nonempty) (compact : IsCompact K) :
    size K (F*G).act ≤ size K F.act * size K G.act := by
  obtain ⟨x,hx,eq⟩ := (F*G).maximum (F.forward_mul hF hG) live compact
  obtain ⟨y,hy,e⟩ := hG x hx
  rw [eq,Lift.scale_mul,e]
  exact mul_le_mul (F.le_size hF compact hy) (G.le_size hG compact hx)
    (G.scale_pos _).le (F.size_pos hF live compact).le

end CutOverlaps.Lorentz
end

/-! Compactness and the exact set equation, including the coding
law on the two-sided shift. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

namespace Core
variable [FiniteDimensional ℝ E] (q : Core Ω f) {o : E} (ho : o ∈ Ω)

omit [FiniteDimensional ℝ E] in
theorem future (w v : Path A) (agree : ∀ i, 0 ≤ i → w i = v i) :
    point f o w = point f o v := by
  unfold point
  congr 1
  funext n
  have e : block 0 n w = block 0 n v := by
    funext i
    exact agree (0 + (i.val:ℤ)) (by omega)
  rw [multiply_depends f n e]

include q ho

theorem prefix_close {n : ℕ} {w v : Path A} (agree : block 0 n w = block 0 n v) :
    dist (point f o w) (point f o v) ≤ q.error n := by
  have bound := q.close n w (q.member ho (shift n w)) (q.member ho (shift n v))
  rw [q.prefix_point ho,multiply_depends f n agree,q.prefix_point ho] at bound
  exact bound

theorem continuous_point [TopologicalSpace A] [DiscreteTopology A] :
    Continuous (point f o) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨n,small⟩ := (q.small.eventually (gt_mem_nhds pos)).exists
  have cont : Continuous (block 0 n : Path A → Word A n) :=
    continuous_pi fun i => continuous_apply _
  have nb : ∀ᶠ v in 𝓝 w, block 0 n v = block 0 n w :=
    cont.continuousAt (isOpen_discrete {block 0 n w} |>.mem_nhds (mem_singleton _))
  filter_upwards [nb] with v hv
  exact (q.prefix_close ho hv).trans_lt small

theorem compact_range [Finite A] : IsCompact (range (point f o)) := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  exact isCompact_range (q.continuous_point ho)

theorem point_measurable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [MeasurableSpace E] [BorelSpace E] : Measurable (point f o) := by
  let u : ℕ → Path A → E := fun n w => evaluate (multiply f n w).act o
  apply measurable_of_tendsto_metrizable (f := u)
  · intro n S _
    have eq : u n ⁻¹' S = prefixEvent
        (fun w : Word A n => evaluate (product f (List.ofFn w)).act o ∈ S) := by
      ext w
      change evaluate (multiply f n w).act o ∈ S ↔
        evaluate (product f (List.ofFn (block 0 n w))).act o ∈ S
      rw [product_path]
    rw [eq]
    exact prefix_measurable _
  exact tendsto_pi_nhds.mpr (q.tends ho)

theorem range_inside : range (point f o) ⊆ q.I := by
  rintro _ ⟨w,rfl⟩
  exact q.member ho w

theorem letter_point (i : A) (w : Path A) :
    evaluate (f i).act (point f o w) ∈ range (point f o) := by
  let v : Path A := fun j => if j = 0 then i else w (j-1)
  have eq : point f o (shift 1 v) = point f o w := by
    apply future
    intro j hj
    simp [shift,v,show j+1 ≠ 0 by omega]
  refine ⟨v,?_⟩
  rw [←q.step_point ho v,eq,show v 0 = i by simp [v]]

theorem range_forward (i : A) : (f i).forward (range (point f o)) := by
  rintro _ ⟨w,rfl⟩
  exact ⟨_,q.letter_point ho i w,Lift.eval_eq _ (q.acts i) (q.member ho w)⟩

theorem invariant : range (point f o) = ⋃ i, evaluate (f i).act '' range (point f o) := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact mem_iUnion.mpr ⟨w 0,_,mem_range_self _,q.step_point ho w⟩
  · intro hx
    obtain ⟨i,_,⟨w,rfl⟩,rfl⟩ := mem_iUnion.mp hx
    exact q.letter_point ho i w

end Core

end CutOverlaps.Lorentz
end

/-! Positivity, exponential bounds, and the product law for the actual
operator norm supremum on any compact invariant subset of the core. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

namespace Core

variable [FiniteDimensional ℝ E] [Nontrivial E] (q : Core Ω f)
    {K : Set E} (live : K.Nonempty) (compact : IsCompact K) (sub : K ⊆ q.I)
    (inv : ∀ i, (f i).forward K)

include live compact inv

theorem size_positive (w : List A) : 0 < size K (product f w).act :=
  (product f w).size_pos (product_forward _ inv w) live compact

theorem submultiplicative (u v : List A) : size K (product f (u ++ v)).act ≤
    size K (product f u).act * size K (product f v).act := by
  rw [product_append]
  exact Lift.size_mul _ _ (product_forward f inv u) (product_forward f inv v) live compact

include q sub

theorem size_upper (w : List A) : size K (product f w).act ≤ q.c.constant * q.c.ratio ^ w.length := by
  obtain ⟨x,hx,e⟩ := Lift.maximum _ (product_forward f inv w) live compact
  exact e.trans_le (q.decay w (sub hx))

theorem size_lower [Finite A] [Nonempty A] :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ w : List A, b ^ w.length ≤ size K (product f w).act := by
  obtain ⟨b,hb,small,low⟩ := q.lower
  refine ⟨b,hb,small,fun w => ?_⟩
  obtain ⟨x,hx,e⟩ := Lift.maximum _ (product_forward f inv w) live compact
  exact (low w _ (sub hx)).trans_eq e.symm

theorem size_compare (w : List A) {x : E} (hx : x ∈ q.I) :
    size K (product f w).act ≤ q.c.distortion * (product f w).scale (some x) := by
  obtain ⟨y,hy,e⟩ := Lift.maximum _ (product_forward f inv w) live compact
  exact e.trans_le (q.compare w (sub hy) hx)

theorem reverse_product (u v : List A) :
    size K (product f u).act * size K (product f v).act ≤
      q.c.distortion * size K (product f (u ++ v)).act := by
  obtain ⟨x,hx,e⟩ := Lift.maximum _ (product_forward f inv v) live compact
  obtain ⟨y,hy,ey⟩ := product_forward f inv v x hx
  have le := Lift.le_size _ (product_forward f inv (u ++ v)) compact hx
  rw [product_append,Lift.scale_mul,ey] at le
  rw [product_append,e]
  calc
    _ ≤ q.c.distortion * (product f u).scale (some y) * (product f v).scale (some x) :=
      mul_le_mul_of_nonneg_right (q.size_compare live compact sub inv u (sub hy))
        ((product f v).scale_pos _).le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left le q.c.distortion_pos.le

end Core

end CutOverlaps.Lorentz
end

/-! A finite invariant compactum would be permuted by each prefix.
Uniform contraction then leaves at most one point. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

theorem Lift.onto_finite (F : Lift E) {K : Set E} (h : F.forward K) (fin : K.Finite) :
    SurjOn (evaluate F.act) K K := by
  letI := fin.to_subtype
  let T : K → K := fun x => ⟨_,F.eval_mem h x.property⟩
  have inj : Function.Injective T := by
    intro x y eq
    apply Subtype.ext
    apply Option.some.inj
    apply F.act.injective
    rw [F.eval_eq h x.property,F.eval_eq h y.property]
    exact congrArg some (congrArg Subtype.val eq)
  intro x hx
  obtain ⟨y,eq⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
  exact ⟨y,y.property,congrArg Subtype.val eq⟩

namespace Core
variable (q : Core Ω f)

include q in
theorem finite_subsingleton [Nonempty A] {K : Set E} (sub : K ⊆ Ω)
    (inv : ∀ i, (f i).forward K) (fin : K.Finite) : K.Subsingleton := by
  intro x hx y hy
  by_contra ne
  obtain ⟨n,small⟩ := (q.small.eventually (gt_mem_nhds (dist_pos.mpr ne))).exists
  let w : Path A := Classical.arbitrary _
  have h : (multiply f (n+1) w).forward K := by
    rw [←product_path]
    exact product_forward _ inv _
  obtain ⟨u,hu,rfl⟩ := Lift.onto_finite _ h fin hx
  obtain ⟨v,hv,rfl⟩ := Lift.onto_finite _ h fin hy
  exact small.not_ge (q.close_domain n w (sub hu) (sub hv))

include q in
theorem infinite [FiniteDimensional ℝ E] [Nonempty A] {o : E} (ho : o ∈ Ω)
    (moves : ¬ ∃ x ∈ Ω, ∀ i, (f i).act (some x) = some x) :
    (range (point f o)).Infinite := by
  intro fin
  have sub := (q.range_inside ho).trans q.inside
  have only := q.finite_subsingleton sub (q.range_forward ho) fin
  obtain ⟨x,hx⟩ := range_nonempty (point f o)
  refine moves ⟨x,sub hx,fun i => ?_⟩
  obtain ⟨y,hy,e⟩ := q.range_forward ho i x hx
  exact e.trans (congrArg some (only hy hx))

end Core

end CutOverlaps.Lorentz
end

/-! The coded image is the unique nonempty compact solution of the
set equation on the original domain. The two inclusions are separate:
closed forward-invariant sets contain it, and every point admitting
an infinite backward orbit in the domain is coded. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

namespace Core
variable [FiniteDimensional ℝ E] (q : Core Ω f) {o : E} (ho : o ∈ Ω)

variable {K : Set E}
include q ho

theorem minimal (closed : IsClosed K) (live : K.Nonempty) (sub : K ⊆ Ω)
    (inv : ∀ i, (f i).forward K) : range (point f o) ⊆ K := by
  obtain ⟨z,hz⟩ := live
  rintro _ ⟨w,rfl⟩
  rw [q.same ho (sub hz)]
  apply closed.mem_of_tendsto (q.tends (sub hz) w)
  filter_upwards with n
  rw [←product_path]
  exact Lift.eval_mem _ (product_forward f inv _) hz

theorem maximal (sub : K ⊆ Ω)
    (back : ∀ x ∈ K, ∃ i, ∃ y ∈ K, evaluate (f i).act y = x) :
    K ⊆ range (point f o) := by
  have lift (x : K) : ∃ i, ∃ y : K, evaluate (f i).act y = x.val := by
    obtain ⟨i,y,hy,e⟩ := back x x.property
    exact ⟨i,⟨y,hy⟩,e⟩
  choose a t eq using lift
  intro x hx
  let s : ℕ → K := fun n => (t^[n]) ⟨x,hx⟩
  let w : Path A := fun j => a (s j.toNat)
  have atTime (n : ℕ) : evaluate (multiply f n w).act (s n) = x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have letter : w n = a (s n) := by simp [w]
      have tail : s (n+1) = t (s n) := Function.iterate_succ_apply' _ _ _
      rw [multiply,Lift.eval_mul _ _ (q.global _) (sub (s _).property),letter,tail,eq]
      exact ih
  refine ⟨w,?_⟩
  by_contra ne
  obtain ⟨n,small⟩ := (q.small.eventually (gt_mem_nhds (dist_pos.mpr ne))).exists
  have close := q.close_domain n w (q.inside (q.member ho (shift (n+1:ℕ) w)))
    (sub (s (n+1)).property)
  rw [q.prefix_point ho,atTime] at close
  exact small.not_ge close

theorem unique (closed : IsClosed K) (live : K.Nonempty) (sub : K ⊆ Ω)
    (inv : K = ⋃ i, evaluate (f i).act '' K) : K = range (point f o) := by
  refine Subset.antisymm (q.maximal ho sub ?_) (q.minimal ho closed live sub ?_)
  · intro x hx
    rw [inv] at hx
    exact mem_iUnion.mp hx
  · intro i x hx
    refine ⟨_,?_,Lift.eval_eq _ (q.global i) (sub hx)⟩
    exact inv.symm ▸ (mem_iUnion.mpr ⟨i,x,hx,rfl⟩ :
      evaluate (f i).act x ∈ ⋃ j, evaluate (f j).act '' K)

end Core

end CutOverlaps.Lorentz
end

/-! Uniform defects and linear bounds in binary logarithms. The
defect holds for arbitrary products, including exact collisions. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cost (K : Set E) (X : Option E → Option E) := bits (size K X)

theorem log_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bits (a*b) = bits a + bits b := by
  rw [bits,bits,bits,Real.log_mul ha.ne' hb.ne',neg_add,add_div]

theorem log_power (a : ℝ) (n : ℕ) : bits (a ^ n) = n * bits a := by
  rw [bits,bits,Real.log_pow]
  ring

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

namespace Core

variable [FiniteDimensional ℝ E] [Nontrivial E] (q : Core Ω f)
    {K : Set E} (live : K.Nonempty) (compact : IsCompact K) (sub : K ⊆ q.I)
    (inv : ∀ i, (f i).forward K)

include q sub live compact inv

theorem log_bounds (w : List A) :
    bits q.c.constant + w.length * bits q.c.ratio ≤ cost K (product f w).act := by
  have h := Angles.bits_mono (size_positive live compact inv w) (q.size_upper live compact sub inv w)
  rwa [log_product q.c.constant_pos (pow_pos q.c.ratio_pos _),log_power] at h

theorem log_upper [Finite A] [Nonempty A] :
    ∃ B : ℝ, 0 < B ∧ ∀ w : List A, cost K (product f w).act ≤ w.length * B := by
  obtain ⟨b,hb,small,h⟩ := q.size_lower live compact sub inv
  refine ⟨bits b,div_pos (neg_pos.mpr (Real.log_neg hb small)) log_two_pos,fun w => ?_⟩
  exact (Angles.bits_mono (pow_pos hb _) (h w)).trans_eq (log_power _ _)

theorem defect (u v : List A) :
    cost K (product f (u ++ v)).act - cost K (product f u).act - cost K (product f v).act ∈
      Icc 0 (-bits q.c.distortion) := by
  have left := size_positive live compact inv u
  have right := size_positive live compact inv v
  have total := size_positive live compact inv (u ++ v)
  have lo := Angles.bits_mono total (submultiplicative live compact inv u v)
  have hi := Angles.bits_mono (mul_pos left right) (q.reverse_product live compact sub inv u v)
  rw [log_product left right] at lo hi
  rw [log_product q.c.distortion_pos total] at hi
  unfold cost
  constructor <;> linarith only [lo,hi]

theorem approx (w : List A) {x : E} (hx : x ∈ K) :
    bits ((product f w).scale (some x)) ∈
      Icc (cost K (product f w).act) (cost K (product f w).act - bits q.c.distortion) := by
  have pos := (product f w).scale_pos (some x)
  have hi := Angles.bits_mono (size_positive live compact inv w)
    (q.size_compare live compact sub inv w (sub hx))
  rw [log_product q.c.distortion_pos pos] at hi
  refine ⟨Angles.bits_mono pos (Lift.le_size _ (product_forward f inv w) compact hx),?_⟩
  unfold cost
  linarith only [hi]

end Core

end CutOverlaps.Lorentz
end

/-! The one-letter cost is evaluated at the coded tail. Its partial
sums are exact logarithmic derivatives before taking a supremum. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

namespace Core
variable [FiniteDimensional ℝ E] (q : Core Ω f) {o : E} (ho : o ∈ Ω)

open MeasureTheory

def speed (f : A → Lift E) (o : E) (w : Path A) :=
  bits ((f (w 0)).scale (some (point f o (shift 1 w))))

def exponent [MeasurableSpace A] (f : A → Lift E) (o : E) (p : Process A) :=
  ∫ w, speed f o w ∂p.law

include q ho

theorem speed_derivative [Nontrivial E] (w : Path A) :
    speed f o w = bits ‖fderiv ℝ (evaluate (f (w 0)).act) (point f o (shift 1 w))‖ := by
  rw [speed,Lift.factor _ (q.acts _) (q.member ho _)]

theorem exact_sum (w : Path A) (n : ℕ) :
    bits ((multiply f n w).scale (some (point f o (shift n w)))) =
      ∑ j ∈ Finset.range n, speed f o (shift j w) := by
  induction n with
  | zero =>
    change bits ((1:ℝ)⁻¹) = _
    simp [bits]
  | succ n ih =>
    have first : shift n w 0 = w n := by simp [shift]
    have next : shift 1 (shift n w) = shift ((n+1:ℕ):ℤ) w := by
      funext i
      simp only [shift]
      congr 1
      omega
    have step := q.step_point ho (shift n w)
    rw [first,next] at step
    have act := (f (w n)).eval_eq (q.acts _) (q.member ho (shift ((n+1:ℕ):ℤ) w))
    rw [step] at act
    rw [Finset.sum_range_succ,←ih,multiply,Lift.scale_mul,act,
      log_product (Lift.scale_pos _ _) (Lift.scale_pos _ _),speed,first,next]

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem speed_integrable (p : Process A) : Integrable (speed f o) p.law := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let m : E × A → ℝ := fun z => (f z.2).den z.1
  have hm : Measurable m := measurable_from_prod_countable_left fun i =>
    (continuous_iff_continuousAt.mpr fun z => ((f i).den_smooth z).continuousAt).measurable
  have tail := (q.point_measurable ho).comp (measurable_shift 1)
  have read := hm.comp (tail.prodMk (measurable_pi_apply 0))
  have meas : Measurable (speed f o) := by
    convert (read.inv.log.neg.div_const (Real.log 2)) using 1
    funext w
    symm
    change bits (((f (w 0)).den (point f o (shift 1 w)))⁻¹) = _
    rw [Lift.den_eq _ (Lift.eval_eq _ (q.acts _) (q.member ho _))]
    rfl
  let h (i : A) (x : E) := bits ((f i).scale (some x))
  have cont (i : A) : ContinuousOn (h i) q.I := by
    have s : ContinuousOn (fun x => (f i).scale (some x)) q.I :=
      fun x hx => ((f i).scale_cont ((f i).regular (q.acts _) hx)).continuousWithinAt
    exact (s.log fun x _ => ((f i).scale_pos _).ne').neg.div_const _
  have compact := isCompact_iUnion fun i => q.compact.image_of_continuousOn (cont i)
  obtain ⟨M,bd⟩ := isBounded_iff_forall_norm_le.mp compact.isBounded
  exact Integrable.of_bound meas.aestronglyMeasurable M <| ae_of_all _ fun w =>
    bd _ (mem_iUnion.mpr ⟨w 0,mem_image_of_mem _ (q.member ho (shift 1 w))⟩)

theorem expected_sum (p : Process A) (n : ℕ) :
    (∫ w, ∑ j ∈ Finset.range n, speed f o (shift j w) ∂p.law) = n * exponent f o p := by
  have hi := q.speed_integrable ho p
  have it (j : ℕ) : Integrable (fun w => speed f o (shift j w)) p.law :=
    (shift_preserving p j).integrable_comp_of_integrable hi
  rw [integral_finset_sum (Finset.range n) (fun j _ => it j)]
  simp only [mean_preserved (shift_preserving p _) hi,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,exponent]

end Core

end CutOverlaps.Lorentz
end

/-! The stationary mean of the logarithmic derivative is the limit
of the averaged log supremum. The two finite readings have bounded
difference for every path and at every length. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

namespace Core
variable [FiniteDimensional ℝ E] (q : Core Ω f) {o : E} (ho : o ∈ Ω)

open MeasureTheory

def reading (f : A → Lift E) (o : E) (n : ℕ) (w : Path A) :=
  cost (range (point f o)) (multiply f n w).act

def average [MeasurableSpace A] (f : A → Lift E) (o : E) (p : Process A) (n : ℕ) :=
  ∫ w, reading f o n w ∂p.law

variable [Nontrivial E] [Nonempty A] [Fintype A]
include q ho

theorem path_estimate (w : Path A) (n : ℕ) :
    (∑ j ∈ Finset.range n, speed f o (shift j w)) ∈
      Icc (reading f o n w) (reading f o n w - bits q.c.distortion) := by
  rw [← q.exact_sum ho,reading,← product_path]
  exact q.approx (range_nonempty _) (q.compact_range ho) (q.range_inside ho)
    (q.range_forward ho) _ (mem_range_self _)

theorem linear (w : Path A) (n : ℕ) :
    bits q.c.constant + n * bits q.c.ratio ≤ reading f o n w := by
  have h := q.log_bounds (range_nonempty _) (q.compact_range ho) (q.range_inside ho)
    (q.range_forward ho) (List.ofFn (block 0 n w))
  rwa [List.length_ofFn,product_path] at h

variable [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)

omit q ho [FiniteDimensional ℝ E] [Nontrivial E] in
theorem reading_integrable (n : ℕ) : Integrable (reading f o n) p.law := by
  have h : Depends n (reading f o n) := by
    intro x y eq
    rw [reading,reading,multiply_depends f n eq]
  exact h.integrable p.law

theorem mean_estimate (n : ℕ) : n * exponent f o p ∈
    Icc (average f o p n) (average f o p n - bits q.c.distortion) := by
  have it (j : ℕ) : Integrable (fun w => speed f o (shift j w)) p.law :=
    (shift_preserving p j).integrable_comp_of_integrable (q.speed_integrable ho p)
  have total := integrable_finset_sum (Finset.range n) (fun j _ => it j)
  have meas := reading_integrable (f := f) (o := o) p n
  rw [←q.expected_sum ho]
  refine ⟨integral_mono meas total (fun w => (q.path_estimate ho w n).1),?_⟩
  have bd := integral_mono total (meas.sub (integrable_const (bits q.c.distortion)))
    (fun w => (q.path_estimate ho w n).2)
  simp only [Pi.sub_apply] at bd
  rw [integral_sub meas (integrable_const _),integral_const,probReal_univ,one_smul] at bd
  exact bd

omit q ho in
theorem affine_limit (a b : ℝ) :
    Tendsto (fun n : ℕ => (a+n*b)/n) atTop (𝓝 b) := by
  have h : Tendsto (fun n : ℕ => a/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := h.add_const b
  rw [zero_add] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [add_div,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem limit :
    Tendsto (fun n : ℕ => average f o p n / n) atTop (𝓝 (exponent f o p)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (affine_limit (bits q.c.distortion) _) (affine_limit 0 _) ?_ ?_
  · intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := (q.mean_estimate ho p n).2
    linarith only [h]
  · intro n
    simp only [zero_add]
    exact div_le_div_of_nonneg_right (q.mean_estimate ho p n).1 (Nat.cast_nonneg _)

theorem positive : 0 < exponent f o p := by
  have h : 0 < bits q.c.ratio :=
    div_pos (neg_pos.mpr (Real.log_neg q.c.ratio_pos q.c.ratio_lt)) log_two_pos
  apply h.trans_le
  apply le_of_tendsto_of_tendsto' (affine_limit (bits q.c.constant) _) (q.limit ho p)
  intro n
  have bd := integral_mono (integrable_const _) (reading_integrable (f := f) (o := o) p n)
    (fun w => q.linear ho w n)
  rw [integral_const,probReal_univ,one_smul] at bd
  exact div_le_div_of_nonneg_right bd (Nat.cast_nonneg _)

end Core

end CutOverlaps.Lorentz
end

/-! Coding and the attractor under the original compact-containment
hypothesis, without prescribing the compactum or the lifts. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

open MeasureTheory
variable {g : A → Option E → Option E} {o : E}

def code (g : A → Option E → Option E) (o : E) (w : Path A) :=
  limUnder atTop (fun n => evaluate (MobiusOverlaps.Small.word g (block 0 n w)) o)

def attractor (g : A → Option E → Option E) (o : E) := range (code g o)

theorem prefix_eq (eq : ∀ i, ⇑(f i).act = g i) (n : ℕ) (w : Path A) :
    MobiusOverlaps.Small.word g (block 0 n w) = ⇑(multiply f n w).act := by
  rw [←full_word g f eq,full,product_path]

theorem code_eq (eq : ∀ i, ⇑(f i).act = g i) (x : E) :
    code g x = Core.point f x := by
  funext w
  simp only [code,Core.point,prefix_eq eq]

namespace OpenFamily
variable [Nontrivial E] [Finite A] (family : OpenFamily Ω g) (ho : o ∈ Ω)
include family

theorem realize : ∃ f : A → Lift E, (∀ i, ⇑(f i).act = g i) ∧ Nonempty (Core Ω f) := by
  obtain ⟨f,eq,q,_⟩ := family.core isCompact_empty (empty_subset _)
  exact ⟨f,eq,⟨q⟩⟩

variable [FiniteDimensional ℝ E]
include ho

theorem converges (w : Path A) :
    Tendsto (fun n => evaluate (MobiusOverlaps.Small.word g (block 0 n w)) o)
      atTop (𝓝 (code g o w)) := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  simp only [prefix_eq eq,code_eq eq]
  exact q.tends ho w

theorem independent {z : E} (hz : z ∈ Ω) : code g o = code g z := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  rw [code_eq eq,code_eq eq]
  exact funext (q.same ho hz)

theorem continuous_code [TopologicalSpace A] [DiscreteTopology A] :
    Continuous (code g o) := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  rw [code_eq eq]
  exact q.continuous_point ho

theorem forward (i : A) :
    MapsTo (g i) (some '' attractor g o) (some '' attractor g o) := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  rw [attractor,code_eq eq,←eq i]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,e⟩ := q.range_forward ho i x hx
  exact ⟨y,hy,e.symm⟩

variable [Nonempty A]

theorem solution : (attractor g o).Nonempty ∧ IsCompact (attractor g o) ∧
    attractor g o ⊆ Ω ∧ attractor g o = ⋃ i, evaluate (g i) '' attractor g o := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  rw [attractor,code_eq eq]
  refine ⟨range_nonempty _,q.compact_range ho,(q.range_inside ho).trans q.inside,?_⟩
  exact (q.invariant ho).trans (by simp only [eq])

omit [Nonempty A] in
theorem unique {K : Set E} (closed : IsClosed K) (live : K.Nonempty) (sub : K ⊆ Ω)
    (inv : K = ⋃ i, evaluate (g i) '' K) : K = attractor g o := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  rw [attractor,code_eq eq]
  apply q.unique ho closed live sub
  simpa only [eq] using inv

theorem infinite (moves : ¬ ∃ x ∈ Ω, ∀ i, g i (some x) = some x) :
    (attractor g o).Infinite := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  rw [attractor,code_eq eq]
  apply q.infinite ho
  simpa only [eq] using moves

end OpenFamily

end CutOverlaps.Lorentz
end

/-! A positive Lyapunov exponent on the original domain, with the
bounded error in the expected prefix costs. No independence or cut
comparison is used in these estimates. -/

noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MobiusOverlaps.Cuts Filter Topology
variable {A : Type*} {Ω : Set E} {f : A → Lift E}

open MeasureTheory
variable {g : A → Option E → Option E} {o : E}

variable [MeasurableSpace A]

def lyapunov (g : A → Option E → Option E) (o : E) (p : Process A) :=
  ∫ w, bits ‖fderiv ℝ (evaluate (g (w 0))) (code g o (shift 1 w))‖ ∂p.law

def meanCost (g : A → Option E → Option E) (o : E) (p : Process A) (n : ℕ) :=
  ∫ w, cost (attractor g o) (MobiusOverlaps.Small.word g (block 0 n w)) ∂p.law

variable [Nontrivial E] [FiniteDimensional ℝ E]

theorem Core.lyapunov_eq (q : Core Ω f) (eq : ∀ i, ⇑(f i).act = g i)
    (ho : o ∈ Ω) (p : Process A) : lyapunov g o p = Core.exponent f o p := by
  unfold lyapunov Core.exponent
  rw [code_eq eq]
  congr 1
  funext w
  rw [q.speed_derivative ho,eq]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem meanCost_eq (eq : ∀ i, ⇑(f i).act = g i) (p : Process A) (n : ℕ) :
    meanCost g o p n = Core.average f o p n := by
  simp only [meanCost,Core.average,Core.reading,attractor,code_eq eq,prefix_eq eq]

namespace OpenFamily
variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    (family : OpenFamily Ω g) (ho : o ∈ Ω)

include family ho

omit [Nonempty A] in
theorem measurable_code [MeasurableSpace E] [BorelSpace E] :
    Measurable (code g o) := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  rw [code_eq eq]
  exact q.point_measurable ho

theorem lyapunov_limit (p : Process A) : 0 < lyapunov g o p ∧
    Tendsto (fun n : ℕ => meanCost g o p n / n) atTop (𝓝 (lyapunov g o p)) := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  simp only [meanCost_eq eq,q.lyapunov_eq eq ho]
  exact ⟨q.positive ho p,q.limit ho p⟩

theorem mean_error : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Process A, ∀ n : ℕ,
    n * lyapunov g o p - meanCost g o p n ∈ Icc 0 C := by
  obtain ⟨f,eq,⟨q⟩⟩ := family.realize
  refine ⟨-bits q.c.distortion,?_,?_⟩
  · rw [bits,neg_div,neg_neg]
    exact div_nonneg (Real.log_nonneg q.c.distortion_ge) log_two_pos.le
  intro p n
  obtain ⟨lo,hi⟩ := q.mean_estimate ho p n
  rw [q.lyapunov_eq eq ho,meanCost_eq eq]
  constructor <;> linarith only [lo,hi]

end OpenFamily

end CutOverlaps.Lorentz
end
