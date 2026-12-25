import CutOverlaps.PairCosetPlanar
import CutOverlaps.PairMetricSimilarity
import CutOverlaps.PairNormalCriterion
import CutOverlaps.PairNormalOrthogonal
import CutOverlaps.PairResidualControl

/-! Replace all rotations inside a discarded kernel by the identity.
The action on the quotient is unchanged, as are all larger quotients. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable (v : invariant s V) (contract : ∀ a, (s a).ratio < 1)


def visible (s : A → RatioMark K) (V : Plane K) (a : A) : Module.End ℝ (Space K) :=
  ((s a).unitaryPart.toLinearEquiv.toLinearMap.comp (perpendicular V).toLinearMap) +
    V.starProjection.toLinearMap

theorem visible_apply (a : A) (x : Space K) :
    visible s V a x = (s a).unitaryPart (perpendicular V x) + V.starProjection x := rfl

include v in
theorem visible_norm (a : A) (x : Space K) : ‖visible s V a x‖ = ‖x‖ := by
  have hw := V.starProjection_apply_mem x
  have hn := Vᗮ.starProjection_apply_mem x
  have hx := norm_add_sq_eq_norm_sq_add_norm_sq_real (Submodule.inner_left_of_mem_orthogonal hw hn)
  have hy := norm_add_sq_eq_norm_sq_add_norm_sq_real
    (Submodule.inner_left_of_mem_orthogonal hw (inv_orthogonal v a _ hn))
  simp only [←sq] at hx hy
  change ‖perpendicular V x + V.starProjection x‖ ^ 2 =
    ‖perpendicular V x‖ ^ 2 + ‖V.starProjection x‖ ^ 2 at hx
  rw [split_plane] at hx
  rw [LinearIsometryEquiv.norm_map] at hy
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hy.trans hx.symm)

def retained (v : invariant s V) (contract : ∀ a, (s a).ratio < 1) : A → RatioMark K :=
  RatioMark.maps (fun a => (s a).ratio) (visible s V) (fun a => (s a).pos) contract
    (visible_norm v)

theorem retained_apply (a : A) (x : Space K) :
    (retained v contract a).unitaryPart x =
      (s a).unitaryPart (perpendicular V x) + V.starProjection x :=
  action_eq _ _ (visible_norm v) a x

theorem retained_inv (le : V ≤ W) :
    invariant (retained v contract) W ↔ invariant s W := by
  have base (x : Space K) := le (V.starProjection_apply_mem x)
  constructor
  · intro w a x hx
    have h := w a x hx
    rw [retained_apply] at h
    have g := (W.add_mem_iff_left (base x)).mp h
    have e := W.add_mem g (le (v a _ (V.starProjection_apply_mem x)))
    rwa [←map_add,split_plane] at e
  intro w a x hx
  rw [retained_apply]
  have g : perpendicular V x ∈ W :=
    (W.add_mem_iff_left (base x)).mp ((split_plane V x).symm ▸ hx)
  exact W.add_mem (w a _ g) (base x)


end CutOverlaps.Dictionary.MetricCode
end

/-! The discarded rotation does not appear in any larger quotient.
The conclusion holds for the generator maps themselves. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable (v : invariant s V) (contract : ∀ a, (s a).ratio < 1)


theorem same_step (le : V ≤ W) (a : A) (x : Space K) :
    perpendicular W (Affine.letter (RatioMark.linear (retained v contract)) c a x) =
      perpendicular W (Affine.letter (RatioMark.linear s) c a x) := by
  change perpendicular W (c a + (retained v contract a).act x) =
    perpendicular W (c a + (s a).act x)
  rw [map_add,map_add,RatioMark.act_unitary,RatioMark.act_unitary,retained_apply,map_smul,
    map_smul,map_add,kills W (le (V.starProjection_apply_mem x)),add_zero,
    ←rotate_plane _ _ (v a),perpendicular_right le]
  rfl

theorem same_induced (le : V ≤ W) :
    induced (retained v contract) c W = induced s c W := by
  funext a z
  rw [induced,induced,coset]
  exact same_step v contract le a _

theorem same_part (w : invariant s W) (le : V ≤ W) (n : ℕ) (x : Path A) (z : Space K) :
    perpendicular W (multiply (Affine.letter (RatioMark.linear (retained v contract)) c) n x z) =
    perpendicular W (multiply (Affine.letter (RatioMark.linear s) c) n x z) := by
  rw [←coset,←induced_product ((retained_inv v contract le).mpr w),
    ←induced_product w,same_induced v contract le]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


theorem same_scores (le : V ≤ W) :
    scores (retained v contract) c p W = scores s c p W := by
  ext z
  constructor
  · rintro ⟨T,hi,t,rfl⟩
    refine ⟨T,hi,(retained_inv v contract (le.trans hi)).mp t,?_⟩
    rw [same_induced v contract (le.trans hi)]
    rfl
  rintro ⟨T,hi,t,rfl⟩
  refine ⟨T,hi,(retained_inv v contract (le.trans hi)).mpr t,?_⟩
  rw [same_induced v contract (le.trans hi)]
  rfl

theorem same_projected (h : Report s c p) (h' : Report (retained v contract) c p)
    (w : invariant s W) (le : V ≤ W) :
    projected (retained v contract) c p W = projected s c p W := by
  have e : perpendicular W ∘ coding (retained v contract) c = perpendicular W ∘ coding s c := by
    funext x
    apply tendsto_nhds_unique ((perpendicular W).continuous.continuousAt.tendsto.comp (h'.tends x 0))
    exact ((perpendicular W).continuous.continuousAt.tendsto.comp (h.tends x 0)).congr
      (fun n => (same_part v contract w le n x 0).symm)
  rw [projected,projected,law,law,
    Measure.map_map (perpendicular W).continuous.measurable h'.measurable,
    Measure.map_map (perpendicular W).continuous.measurable h.measurable,e]


end CutOverlaps.Dictionary.MetricCode
end

/-! The visible orthogonal product and the actual restriction to the
orthogonal complement have identical dictionary cells. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable (v : invariant s V) (contract : ∀ a, (s a).ratio < 1)


theorem visible_fixed (s : A → RatioMark K) (n : ℕ) (w : Path A)
    {x : Space K} (hx : x ∈ V) : multiply (visible s V) n w x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change multiply (visible s V) n w (visible s V (w n) x) = _
    rw [visible_apply,kills V hx,map_zero,zero_add,Submodule.starProjection_eq_self_iff.mpr hx]
    exact ih

theorem visible_normal (n : ℕ) (w : Path A) (x : ↥Vᗮ) :
    multiply (visible s V) n w x.val = (multiply (normalRotation v) n w x).val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have fix : perpendicular V x.val = x.val :=
      Submodule.starProjection_eq_self_iff.mpr x.property
    have e := split_plane V x.val
    rw [fix,add_eq_left] at e
    change multiply (visible s V) n w (visible s V (w n) x.val) = _
    rw [visible_apply,fix,e,add_zero]
    exact ih (normalRotation v (w n) x)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


theorem visible_labels (n : ℕ) :
    productLabel (visible s V) n = productLabel (normalRotation v) n := by
  apply Cells.ext
  intro x
  ext y
  rw [product_eq,product_eq]
  constructor
  · intro eq
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    rw [←visible_normal,←visible_normal,eq]
  intro eq
  apply LinearMap.ext
  intro z
  let a : ↥Vᗮ := ⟨perpendicular V z,Vᗮ.starProjection_apply_mem z⟩
  have same := (visible_normal v n y a).trans ((congrArg
    (fun g : Module.End ℝ (↥Vᗮ) => (g a).val) eq).trans (visible_normal v n x a).symm)
  change multiply (visible s V) n y (perpendicular V z) =
    multiply (visible s V) n x (perpendicular V z) at same
  conv_lhs => rw [←split_plane V z,map_add,same,visible_fixed _ n y (V.starProjection_apply_mem z)]
  conv_rhs => rw [←split_plane V z,map_add,visible_fixed _ n x (V.starProjection_apply_mem z)]

theorem visible_rate : rateOf (visible s V) p = rateOf (normalRotation v) p := by
  have lim := rate_limit (normalRotation v) p
  simp only [←visible_labels v] at lim
  exact tendsto_nhds_unique (rate_limit _ p) lim


end CutOverlaps.Dictionary.MetricCode
end

/-! The dimension bound concerns only the retained coordinates, and
does not constrain the dimension or rate of the discarded rotations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable (v : invariant s V) (contract : ∀ a, (s a).ratio < 1)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


theorem normal_zero (dim : finrank ℝ (↥Vᗮ) ≤ 2) : rateOf (normalRotation v) p = 0 := by
  by_cases two : finrank ℝ (↥Vᗮ) = 2
  · let b := (stdOrthonormalBasis ℝ (↥Vᗮ)).reindex (finCongr two)
    let e : (↥Vᗮ) ≃ₗᵢ[ℝ] ℂ := b.repr.trans Complex.orthonormalBasisOneI.repr.symm
    have iso (a : A) (x : ↥Vᗮ) : ‖normalRotation v a x‖ = ‖x‖ :=
      (s a).unitaryPart.norm_map x.val
    exact (PlaneRotation.steps e (normalRotation v) iso).zero p
  exact (lineSteps (normalRotation v) (by omega)).zero p

theorem visible_positive (pos : 0 < rateOf (normalRotation v) p) : 3 ≤ finrank ℝ (↥Vᗮ) := by
  by_contra! small
  exact pos.ne' (normal_zero v p (by omega))


end CutOverlaps.Dictionary.MetricCode
end

/-! Only strict quotients of dimension at least three with positive
rotation-entropy rate can be counterexamples. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable (v : invariant s V) (contract : ∀ a, (s a).ratio < 1)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


include contract in
theorem quiet_quotient (hp : p.Positive) (zero : rateOf (normalRotation v) p = 0)
    (c : A → Space K) (w : invariant s W) (le : V ≤ W) :
    IsLeast (scores s c p W) (projected s c p W) := by
  have rate : rateOf (visible s V) p = 0 := (visible_rate v p).trans zero
  obtain ⟨h',all⟩ : Report (retained v contract) c p ∧ ordinary (retained v contract) c p :=
    zero_formula (fun a => (s a).pos) contract (visible_norm v) p hp rate c
  have h := report (b := c) p hp contract
  rw [←same_scores v contract p le,←same_projected v contract p h h' w le]
  exact all W ((retained_inv v contract le).mpr w)

include v contract in
theorem small_quotient (hp : p.Positive) (dim : finrank ℝ (↥Vᗮ) ≤ 2) (c : A → Space K) :
    IsLeast (scores s c p V) (projected s c p V) :=
  quiet_quotient v contract p hp (normal_zero v p dim) c v le_rfl

def isolated (s : A → RatioMark K) (c : A → Space K) (p : Process A) (V : Plane K) :=
  ∀ W, V < W → invariant s W → projected s c p V <
    (finrank ℝ W : ℝ) - (finrank ℝ V : ℝ) + projected s c p W

theorem equality_of_isolated (h : Report s c p) (high : isolated s c p V)
    (least : IsLeast (scores s c p V) (projected s c p V)) :
    rateOf (induced s c V) p = projected s c p V * Natural.chi p s := by
  obtain ⟨W,le,w,e⟩ := least.1
  rcases le.eq_or_lt with rfl|lt
  · rw [sub_self,zero_add] at e
    exact (div_eq_iff h.positive.ne').mp e
  have atW := h.bounds W w ⟨W,le_rfl,w,rfl⟩
  rw [sub_self,zero_add] at atW
  exact False.elim ((high W lt w).not_ge ((add_le_add le_rfl atW).trans_eq e))

def rotatingEndpoint (s : A → RatioMark K) (c : A → Space K) (p : Process A) :=
  ∀ V, ∀ v : invariant s V, 3 ≤ finrank ℝ (↥Vᗮ) → 0 < rateOf (normalRotation v) p →
    isolated s c p V → rateOf (induced s c V) p ≤ projected s c p V * Natural.chi p s

include contract in
theorem rotating_iff (hp : p.Positive) (c : A → Space K) :
    ordinary s c p ↔ rotatingEndpoint s c p := by
  rw [ordinary_criterion p hp contract]
  constructor
  · exact fun all V h _ _ => all V h
  intro pos V h high
  rcases lt_or_ge 0 (rateOf (normalRotation h) p) with positive|nonpos
  · exact pos V h (visible_positive h p positive) positive high
  have zero : rateOf (normalRotation h) p = 0 :=
    le_antisymm nonpos (ge_of_tendsto (rate_limit _ p) (Eventually.of_forall
      fun _ => div_nonneg (entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _)))
  exact (equality_of_isolated p (report p hp contract) high
    (quiet_quotient h contract p hp zero c h le_rfl)).le


end CutOverlaps.Dictionary.MetricCode
end

/-! Direct reduction on the relevant interval of the invariant lattice.
Only strict positive-rate projections of dimension at least three remain. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable (v : invariant s V) (contract : ∀ a, (s a).ratio < 1)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


def onStrictQuotients (s : A → RatioMark K) (c : A → Space K) (p : Process A) (L : Plane K) :=
  ∀ V, Lᗮ ≤ V → ∀ v : invariant s V, 3 ≤ finrank ℝ (↥Vᗮ) →
    0 < rateOf (normalRotation v) p → isolated s c p V →
    rateOf (induced s c V) p ≤ projected s c p V * Natural.chi p s

include contract in
theorem enlarged (t : invariant s T) (b : A → Space K) :
    ∃ V, T ≤ V ∧ invariant s V ∧ isolated s b p V ∧ projected s b p T =
      (finrank ℝ V : ℝ) - (finrank ℝ T : ℝ) + projected s b p V := by
  obtain ⟨B,c,pos,norm,eq⟩ := rescale b contract
  let r := ClockRange.make s contract
  obtain ⟨V,⟨le,v,sat⟩,high⟩ := maximal r norm p t
  refine ⟨V,le,v,?_,?_⟩
  · intro W lt w
    rw [projected_eq r norm pos eq p v,projected_eq r norm pos eq p w]
    exact high W lt w
  rw [projected_eq r norm pos eq p t,projected_eq r norm pos eq p v,sat]

include contract in
theorem reduced_iff (hp : p.Positive) (L : Plane K) :
    reduced s c p L ↔ onStrictQuotients s c p L := by
  have h := report (b := c) p hp contract
  constructor
  · intro all V le v _ _ high
    exact (equality_of_isolated p h high (all V le v)).le
  intro positive T hT t
  obtain ⟨V,le,v,high,hit⟩ := enlarged contract p t c
  have low : rateOf (induced s c V) p ≤ projected s c p V * Natural.chi p s := by
    rcases lt_or_ge 0 (rateOf (normalRotation v) p) with pos|nonpos
    · exact positive V (hT.trans le) v (visible_positive v p pos) pos high
    have zero : rateOf (normalRotation v) p = 0 :=
      le_antisymm nonpos (ge_of_tendsto (rate_limit _ p) (Eventually.of_forall
        fun _ => div_nonneg (entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _)))
    exact (equality_of_isolated p h high (quiet_quotient v contract p hp zero c v le_rfl)).le
  refine ⟨⟨V,le,v,le_antisymm ?_ (h.bounds T t ⟨V,le,v,rfl⟩)⟩,h.bounds T t⟩
  exact (add_le_add le_rfl ((div_le_iff₀ h.positive).mpr low)).trans_eq hit.symm

include contract in
theorem span_criterion (hp : p.Positive) (l : invariant s L) (into : ∀ i, c i ∈ L) :
    onSpan l into p ↔ onStrictQuotients s c p L := by
  rw [(report p hp contract).onSpan_iff l into,reduced_iff contract p hp L]


end CutOverlaps.Dictionary.MetricCode
end

/-! A finite entropy criterion in the original dimension, using a
single common rescaling of the translations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable (v : invariant s V) (contract : ∀ a, (s a).ratio < 1)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


def rotatingPackets (r : ClockRange s) (norm : Layout.normalized s c)
    (p : Process A) (L : Plane K) :=
  ∀ V, Lᗮ ≤ V → ∀ v : invariant s V, 3 ≤ finrank ℝ (↥Vᗮ) →
    0 < rateOf (normalRotation v) p → strictAbove r norm p V →
    ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, residual s c p V n ≤ ε * n

theorem packet_criterion (r : ClockRange s) (norm : Layout.normalized s c)
    (hp : p.Positive) {b : A → Space K} {B : ℝ} (pos : 0 < B)
    (eq : ∀ a, B • c a = b a) (L : Plane K) :
    onStrictQuotients s b p L ↔ rotatingPackets r norm p L := by
  have iso (V : Plane K) (v : invariant s V) : isolated s b p V ↔ strictAbove r norm p V := by
    unfold isolated strictAbove
    rw [projected_eq r norm pos eq p v]
    apply forall_congr'
    intro W
    apply forall_congr'
    intro _
    apply forall_congr'
    intro w
    rw [projected_eq r norm pos eq p w]
  constructor
  · intro h V le v dim positive high
    apply (cheap_iff r norm p hp v).mpr
    have low := h V le v dim positive ((iso V v).mpr high)
    rwa [scaled_rate pos eq p v,projected_eq r norm pos eq p v] at low
  intro h V le v dim positive high
  rw [scaled_rate pos eq p v,projected_eq r norm pos eq p v]
  exact (cheap_iff r norm p hp v).mp (h V le v dim positive ((iso V v).mp high))

include contract in
theorem onSpan_packets (hp : p.Positive) {b : A → Space K} (l : invariant s L)
    (into : ∀ i, b i ∈ L) (r : ClockRange s) (norm : Layout.normalized s c)
    {B : ℝ} (pos : 0 < B) (eq : ∀ i, B • c i = b i) :
    onSpan l into p ↔ rotatingPackets r norm p L := by
  rw [span_criterion contract p hp l into,packet_criterion p r norm hp pos eq L]


end CutOverlaps.Dictionary.MetricCode
end
