import CutOverlaps.JunctionFrames
import CutOverlaps.JunctionInteger

/-! Every visible block lifts to an admissible hidden block one site longer. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

attribute [local instance] Digit.flat_prob
section
variable {q c B : ℕ} [NeZero q] [NeZero c]

namespace Coding

def starts (x : Path (Mark q c B)) : ℕ → Fin q
  | 0 => 0
  | i+1 => starts x i - (x (i:ℤ)).1.1

def prepare (x : Path (Mark q c B)) : Path (Mark q c B) :=
  fun i => ((starts x i.toNat,(x i).1.2.1 - starts x i.toNat,(x i).1.2.2),(x i).2)

omit [NeZero c] in
theorem ready (x : Path (Mark q c B)) (i : ℕ) :
    visible (prepare x) (i:ℤ) = x (i:ℤ) := by
  simp [visible,Window.showTape,state,letter,prepare,
    show ((i:ℤ)+1).toNat = i+1 by omega,starts]

def pad (w : List (Mark q c B)) : Path (Mark q c B) :=
  fun i => w[i.toNat]?.getD ((0,0,0),0)

theorem filled (w : List (Mark q c B)) {x : Path (Mark q c B)}
    (h : ∀ i : ℕ, i ≤ w.length → x i = prepare (pad w) i) :
    chunk w.length (visible x) = w := by
  apply List.ext_getElem
  · simp [chunk]
  intro i hi hw
  simp only [chunk,List.getElem_ofFn]
  have e : visible x (i:ℤ) = visible (prepare (pad w)) (i:ℤ) := by
    unfold visible Window.showTape
    rw [h i hw.le,←Nat.cast_succ,h (i+1) hw]
  rw [e,ready]
  simp [pad,hw]

end Coding
end

section
variable (q c B : ℕ) [NeZero q] [NeZero c] (a b : Weight)

theorem full : Cost.Full (source q c B a b) := by
  intro w
  let ν := site q c B a b
  let I := (Finset.range (w.length+1)).image (fun i : ℕ => (i:ℤ))
  let t : ℤ → Set (Mark q c B) := fun i => {Coding.prepare (Coding.pad w) i}
  have pos : 0 < Line.independent ν ((I : Set ℤ).pi t) := by
    rw [Line.independent,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    apply bot_lt_iff_ne_bot.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).not.mp
      (site_positive q c B a b (Coding.prepare (Coding.pad w) i)).ne'
  have m := visible_mp q c B a b
  rw [←m.map_eq,Measure.map_apply m.measurable (chunk_m _ (· = w))]
  apply ne_of_gt
  refine lt_of_lt_of_le pos (measure_mono ?_)
  intro x hx
  apply Coding.filled
  intro i hi
  exact hx _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)

end
end CutOverlaps.History.Junction.Sharp
end

/-! Full support and the translation digits give a full affine carrier.
Every proper invariant kernel misses an axis already in the initial frame. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem state_count (a b : Weight) :
    (source q c B a b).active.Finite ∧
    ((source q c B a b).active.ncard:ℝ) ≤ q / a.val :=
  Touch.count _ (div_nonneg (Nat.cast_nonneg q) a.pos.le) (dom q c B a b)

namespace Frame
variable (F : Frame q c E) (pB : 0 < B)

section
variable [FiniteDimensional ℝ E]

theorem spans : Cost.Spans (F.input pB) := by
  let g := F.input pB
  let x : Path (Mark q c B) := fun _ => ((0,0,0),0)
  let L := affineSpan ℝ (range g.Y)
  have ne : (L : Set E).Nonempty := ⟨g.Y x,subset_affineSpan ℝ _ (mem_range_self x)⟩
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ne).mp
  apply F.spread
  intro s j
  have hit (z : Fin (B+1)) : digit z • F.v s j + ratio B • F.U 0 (g.Y x) ∈ L :=
    subset_affineSpan ℝ _ (Cost.insert_point g [((0,s,j),z)] x)
  let z : Fin (B+1) := ⟨1,by omega⟩
  have h := AffineSubspace.vsub_mem_direction (hit z) (hit 0)
  rw [vsub_eq_sub,add_sub_add_right_eq_sub,←sub_smul] at h
  exact (Submodule.smul_mem_iff _ (show digit z - digit (0:Fin (B+1)) ≠ 0 by
    norm_num [digit,z])).mp h
end

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev maps := (F.input pB).system

theorem carrier (a b : Weight) : (F.maps pB).carrier (source q c B a b) = ⊤ :=
  Cost.carrier (full q c B a b) (F.spans pB) (state_count a b).1

theorem survives {p : Law (Mark q c B)} {V : Submodule ℝ E}
    (h : (F.maps pB).stable p V) (bad : V ≠ ⊤) :
    ∃ j : Fin c, F.v 0 j ∉ V := by
  by_contra! all
  apply bad
  apply F.spread
  intro s j
  have t : direction ((F.input pB).f ((s,0,j),0)) V = V := h.2 _
  rw [←t,SimInput.rotation]
  exact Submodule.mem_map.mpr ⟨F.v 0 j,all j,(F.perm s 0 j).trans (by rw [add_zero])⟩

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! Conditional on a hidden path, refresh the digits in the chosen sites.
The actual ordinary observable on any proper stable quotient is injective
in the refreshed string. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Frame
variable (F : Frame q c E) (pB : 0 < B) (a b : Weight)
variable {V : Submodule ℝ E}

theorem inject {j : Fin c} (live : F.v 0 j ∉ V)
    (x : Path (Hint q c)) (n : ℕ) (z : Path (Fin (B+1))) :
    Function.Injective (fun d =>
      (F.maps pB).observable (source q c B a b) V n
        (word x (Ribbon.write (Sites.place j n x) z d))) := by
  let sites := Sites.place j n x
  have hs := Sites.distinct j n x
  intro d e h
  have u := ((F.maps pB).observe_eq (source q c B a b) V n _ _).mp h 0
    (by rw [F.carrier]; exact AffineSubspace.mem_top _ _ _)
  have agree (i : Fin n) (hi : x ∉ Sites.selected q j i.val) :
      Ribbon.write sites z d i.val = Ribbon.write sites z e i.val := by
    have out : (i.val:ℤ) ∉ range sites := by
      rintro ⟨k,hk⟩
      apply hi
      rw [←hk]
      exact Sites.chosen _ _ _ _
    rw [Ribbon.write_out _ _ _ out,Ribbon.write_out _ _ _ out]
  have hit := F.reveal pB live x n _ _ agree u
  apply (Ribbon.code (B+1) _).symm.injective
  funext k
  exact (Ribbon.write_in sites hs z d k).symm.trans
    ((hit (Sites.index j n x k)).trans (Ribbon.write_in sites hs z e k))

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! The product tail and the coefficient mesh error are each O(exp(-t)).
The prediction is made from the initial state, the error record and the
single c-dimensional mesh index. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Frame
variable (F : Frame q c E)

def predict {n : ℕ} (t : ℝ) (y : Summary q c B n) : E :=
  F.rebuild y.1 (Mesh.center t y.2)

variable [FiniteDimensional ℝ E] (pB : 0 < B)

theorem close {R : ℝ} (h : ∀ x, ‖(F.input pB).Y x‖ ≤ R)
    (x : Path (Mark q c B)) (n : ℕ) :
    dist ((F.input pB).Y (visible x))
      (F.predict (n*exponent B) (pack q c B n (n*exponent B) x)) ≤
      (R + F.size * Mesh.width (Vector c)) * Real.exp (-(n*exponent B)) := by
  set t := n * exponent B
  have d := F.distance (book q c B n x) (coeff n x) (Mesh.center t (Mesh.key t (coeff n x)))
  rw [F.exact_rebuild pB x n] at d
  rw [add_mul]
  refine (dist_triangle _ _ _).trans (add_le_add (F.tail pB h (visible x) n) ?_)
  rw [mul_assoc]
  exact d.trans (mul_le_mul_of_nonneg_left (Mesh.close t (coeff n x)) F.size_nn)

variable [MeasurableSpace E] [BorelSpace E]

theorem output_mp (a b : Weight) :
    MeasurePreserving ((F.input pB).Y ∘ visible) (tape q c B a b)
      ((F.maps pB).measure (source q c B a b)) :=
  (MeasurePreserving.mk (F.input pB).measurable rfl).comp (visible_mp q c B a b)

theorem grid (a b : Weight) :
    ∃ L : ℝ, ∀ n : ℕ,
      Mesh.H ((F.maps pB).measure (source q c B a b)) (n*exponent B) ≤
        L + n * (c*exponent B + penalty q c B a b) := by
  obtain ⟨R,pR,hR⟩ := (F.input pB).bounded
  let W := R + F.size * Mesh.width (Vector c)
  have pW : 0 ≤ W := add_nonneg pR.le (mul_nonneg F.size_nn (Mesh.width_pos _).le)
  refine ⟨Real.log q + Mesh.overhead (Vector c) (radius B) + Mesh.overhead E W,?_⟩
  intro n
  let t := n * exponent B
  have pt : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) (exponent_pos pB).le
  have mp := F.output_mp pB a b
  have price := pack_price (q := q) (c := c) pB a b n pt
  have z := (Mesh.predicted (t := t) mp.measurable pW price.1 (F.predict t)
    (fun _ => 0) (fun _ => le_rfl) (integrable_const _) (ae_of_all _ (fun x => by
      rw [Real.exp_zero,mul_one]
      exact F.close pB hR x n))).2
  rw [Mesh.H,←Report.h_pull mp]
  rw [integral_zero,mul_zero,add_zero] at z
  refine z.trans ((add_le_add_left price.2 _).trans ?_)
  unfold t
  exact le_of_eq (by ring)

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! Integrate the conditional digit charge against the original likelihood,
first over the digits and then over the hidden tape. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

attribute [local instance] Digit.flat_prob

namespace Frame
variable (F : Frame q c E) (pB : 0 < B) (a b : Weight)
variable {V : Submodule ℝ E}

theorem average {j : Fin c} (live : F.v 0 j ∉ V) (n : ℕ) :
    (∫ x, (Sites.count j n x:ℝ) * Real.log (B+1:ℕ) / Real.log 2
      ∂Line.independent (hidden q c a b)) ≤
    Report.H (source q c B a b).μ ((F.maps pB).observable (source q c B a b) V n) := by
  let p := source q c B a b
  let R := (F.maps pB).observable p V n
  let L := Report.info p.μ R
  let ν := Line.independent (hidden q c a b)
  let μ := Ribbon.iid (B+1)
  let U : Path (Hint q c) × Path (Fin (B+1)) → Path (Mark q c B) := visible ∘ zipper
  have paid : Integrable L p.μ := Peel.paid _ _ _ _
  have mp : MeasurePreserving U (ν.prod μ) p.μ := zip_visible q c B a b
  have it : Integrable (fun z => L (U z)) (ν.prod μ) := mp.integrable_comp_of_integrable paid
  have eq : (∫ z, L (U z) ∂ν.prod μ) = Report.H p.μ R := by
    rw [←integral_map mp.measurable.aemeasurable
      (show AEStronglyMeasurable L ((ν.prod μ).map U) from
        (Report.info_m p.μ R).aestronglyMeasurable),mp.map_eq]
    rfl
  rw [integral_prod _ it] at eq
  have pos := Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae (Report.live p.μ R))
  refine le_trans ?_ eq.le
  refine integral_mono_ae (((Sites.count_integrable (q := q) j n a b).mul_const _).div_const _)
    it.integral_prod_left ?_
  filter_upwards [pos,it.prod_right_ae] with x hx ix
  let m := (B+1) ^ Sites.count j n x
  have unif (i : Fin m) : (Digit.flat m).real {i} = (Fintype.card (Fin m):ℝ)⁻¹ :=
    by rw [Fintype.card_fin,Weight.rate]
  have h := Peel.resample (μ := p.μ) (R := R) (fun z => U (x,z)) unif
    (Ribbon.refresh (Sites.place j n x) (Sites.distinct j n x)) ix hx
    (Eventually.of_forall (F.inject pB a b live x n))
  rw [Fintype.card_fin,show m = (B+1)^Sites.count j n x from rfl,
    Nat.cast_pow,Real.log_pow] at h
  exact h

def gain (q c B : ℕ) := (divisor q c:ℝ)⁻¹ * Real.log (B+1:ℕ)

theorem finite_lower {j : Fin c} (live : F.v 0 j ∉ V) (n : ℕ) :
    gain q c B * n ≤ (F.maps pB).entropy (source q c B a b) V n := by
  have h := F.average pB a b live n
  rw [integral_div,integral_mul_const,div_le_iff₀ log_two_pos] at h
  have nn : 0 ≤ Real.log (B+1:ℕ) := Real.log_nonneg (by simp)
  refine le_trans ?_ h
  rw [gain,mul_comm _ (n:ℝ),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (Sites.expected (q := q) j n a b) nn

theorem lower (h : (F.maps pB).stable (source q c B a b) V) (bad : V ≠ ⊤) :
    gain q c B ≤ (F.maps pB).speed (source q c B a b) V := by
  obtain ⟨j,live⟩ := F.survives pB h bad
  exact Peel.lower (F.carrier pB a b) h (fun n _ => F.finite_lower pB a b live n)

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! Passing from finite grids to the exact dimension. This upper bound
does not require any identification of the actual common states. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Frame
variable (F : Frame q c E) (pB : 0 < B)

theorem mesh_bound (p : Law (Mark q c B)) :
    ∃ R, Mesh.Bounded ((F.maps pB).measure p) R := by
  obtain ⟨R,pR,h⟩ := (F.input pB).bounded
  exact ⟨R,pR.le,(ae_map_iff (F.maps pB).measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)).mpr (ae_of_all _ h)⟩

theorem upper (a b : Weight)
    (proof : (F.maps pB).Conclusion (source q c B a b)) :
    Cost.actual (source q c B a b) (F.maps pB) ≤ c + penalty q c B a b / exponent B := by
  have e := exponent_pos pB
  obtain ⟨L,hL⟩ := F.grid pB a b
  obtain ⟨_,bd⟩ := F.mesh_bound pB (source q c B a b)
  have t := tendsto_natCast_atTop_atTop.atTop_mul_const e
  have u := (Mesh.entropy_rate bd proof.exact.pointwise).comp t
  have v := ((tendsto_const_nhds (x := L)).div_atTop t).add (tendsto_const_nhds
    (x := (c:ℝ) + penalty q c B a b / exponent B))
  rw [zero_add] at v
  apply le_of_tendsto_of_tendsto u v
  filter_upwards [eventually_gt_atTop 0] with n pn
  have nr : 0 < (n:ℝ) := Nat.cast_pos.mpr pn
  refine (div_le_div_of_nonneg_right (hL n) (mul_pos nr e).le).trans_eq ?_
  dsimp only
  field_simp

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! A single base works simultaneously for every choice of the two
mixture parameters. Every proper invariant kernel pays at least the
ambient dimension in entropy divided by contraction. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Module Similarities
namespace Frame

theorem choose (d : ℕ) : ∃ B : ℕ, 0 < B ∧ (d:ℝ) ≤ gain q c B / exponent B := by
  let B := 2^(d*divisor q c)
  have pB : 0 < B := by unfold B; positivity
  have a : (1:ℝ)/2 ≤ ratio B := by
    rw [ratio,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [show (1:ℝ) ≤ B from by exact_mod_cast pB]
  have cap : exponent B ≤ Real.log 2 := by
    have u := Real.log_le_log (by norm_num : 0 < (1:ℝ)/2) a
    rw [one_div,Real.log_inv] at u
    exact neg_le.mp u
  have pd : 0 < (divisor q c:ℝ) := Nat.cast_pos.mpr divisor_pos
  refine ⟨B,pB,?_⟩
  rw [le_div_iff₀ (exponent_pos pB),gain,←div_eq_inv_mul,le_div_iff₀ pd]
  calc
    _ ≤ d * Real.log 2 * divisor q c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg d)) pd.le
    _ = Real.log B := by
      rw [show B = 2^(d*divisor q c) from rfl,Nat.cast_pow,Nat.cast_ofNat,
        Real.log_pow,Nat.cast_mul]
      ring
    _ ≤ _ := Real.log_le_log (Nat.cast_pos.mpr pB) (Nat.cast_le.mpr (Nat.le_succ B))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (F : Frame q c E) (pB : 0 < B)
    (big : (finrank ℝ E : ℝ) ≤ gain q c B / exponent B)

include big in
theorem ordinary (a b : Weight) :
    Cost.B (source q c B a b) (F.maps pB) = finrank ℝ E := by
  have e := Cost.ambient (full q c B a b) (F.spans pB) (state_count a b).1
  apply le_antisymm (Cost.capped e)
  obtain ⟨V,_,stable,price⟩ := (Cost.ordinary e).1
  rw [←price]
  by_cases h : V = ⊤
  · subst V
    simp [Cost.top_rate e,dimension]
  have l := F.lower pB a b stable h
  rw [F.chi]
  simp only [dimension,finrank_bot,Nat.cast_zero,sub_zero]
  exact (big.trans (div_le_div_of_nonneg_right l (exponent_pos pB).le)).trans
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

end Frame
end CutOverlaps.History.Junction.Sharp
end

/-! Interfaces in the actual finite-system notation. The first main theorem
is the only shared dimension input. The visible finite laws, similarities,
and the ordinary minimum are constructed independently of that input. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Module

def Complete (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    (g : SimInput A E) (p : Law A), Function.Injective g.f → Cost.Spans g →
      Cost.Full p → g.system.Conclusion p

structure Candidate (g : SimInput A E) (p : Law A) : Prop where
  distinct : Function.Injective g.f
  spans : Cost.Spans g
  full : Cost.Full p
  ordinary : Cost.B p g.system = finrank ℝ E

structure Series (g : SimInput A E) (p : ℕ → Law A) (D : ℝ) : Prop where
  valid : ∀ n, Candidate g (p n)
  independent : ∀ n, OneDependent (p n)
  finite : ∀ n, (p n).active.Finite
  minimum : ∀ n, IsLeast (g.system.ordinary (p n) ⊥) (finrank ℝ E : ℝ)
  exact : ∀ n, Ball.Hausdorff (g.system.measure (p n)) (Cost.actual (p n) g.system)
  limit : Tendsto (fun n => Cost.actual (p n) g.system) atTop (𝓝 D)

structure Ceiling (p : Law A) (m : ℕ) : Prop where
  count : p.active.ncard ≤ m
  density : ∀ᵐ x ∂joint p.μ 0, Touch.h p x ≤ (m:ℝ)
  domination : p.μ ≤ (m:ℝ≥0∞) • joint p.μ 0

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem states_positive (p : Law A) (fin : p.active.Finite) : 0 < p.active.ncard := by
  obtain ⟨x,hx⟩ := p.active_ae.exists
  exact (Set.ncard_pos fin).mpr ⟨p.state x,hx⟩

theorem Candidate.lower {g : SimInput A E} {p : Law A} (v : Candidate g p)
    (main : Complete E) (fin : p.active.Finite) {m : ℕ} (le : p.active.ncard ≤ m) :
    (⌈(finrank ℝ E:ℝ)/m⌉₊ : ℝ) ≤ Cost.actual p g.system := by
  have proof := main g p v.distinct v.spans v.full
  have b := (Cost.bounds v.full v.spans fin proof).lower v.ordinary
  exact le_trans (Nat.cast_le.mpr (Nat.ceil_mono
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (states_positive p fin))
      (Nat.cast_le.mpr le)))) b

def pool (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) (strict : Prop) :
    Set ℝ :=
  {D | ∃ (A : Type) (_ : MeasurableSpace A) (_ : Fintype A) (_ : Nonempty A)
      (_ : MeasurableSingletonClass A) (g : SimInput A E) (p : Law A),
    Candidate g p ∧ p.active.Finite ∧ p.active.ncard ≤ m ∧
      (strict → OneDependent p ∧ Ceiling p m) ∧ D = Cost.actual p g.system}

end CutOverlaps.History.Junction.Sharp
end

/-! Squeeze the actual dimensions using the common-state lower bound and
the mesh upper estimate. Uniform and concentrated states use one argument. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Module
namespace Frame

variable (F : Frame q c E) (pB : 0 < B)
    (big : (finrank ℝ E : ℝ) ≤ gain q c B / exponent B)

include big in
theorem valid (a b : Weight) : Candidate (F.input pB) (source q c B a b) :=
  ⟨F.injective pB,F.spans pB,full q c B a b,F.ordinary pB big a b⟩

include big in
theorem series (main : Complete E) (a : ℕ → Weight)
    (lower : ∀ n, (c:ℝ) ≤ Cost.actual (source q c B (a n) (Weight.rare n)) (F.maps pB)) :
    Series (F.input pB) (fun n => source q c B (a n) (Weight.rare n)) c := by
  let p := fun n => source q c B (a n) (Weight.rare n)
  have v (n : ℕ) := F.valid pB big (a n) (Weight.rare n)
  have f (n : ℕ) : (p n).active.Finite := (state_count _ _).1
  have proof (n : ℕ) : (F.maps pB).Conclusion (p n) :=
    main (F.input pB) (p n) (v n).distinct (v n).spans (v n).full
  refine ⟨v,fun _ => one_dependent _ _ _ _ _,f,?_,fun n => (proof n).exact,?_⟩
  · intro n
    rw [←(v n).ordinary]
    exact Cost.ordinary (Cost.ambient (v n).full (v n).spans (f n))
  have lim := (tendsto_const_nhds (x := (c:ℝ))).add
    ((penalty_limit q c B a).div_const (exponent B))
  rw [zero_div,add_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim lower
    (fun n => F.upper pB _ _ (proof n))

end Frame

theorem uniform_ceiling {m : ℕ} (le : q ≤ m) (b : Weight) :
    Ceiling (source q c B Weight.uniform b) m := by
  let p := source q c B Weight.uniform b
  have lo (s : Fin q) : 1 ≤ m * (Weight.uniform.pick q).real {s} := by
    have x := Weight.uniform.lower s
    rw [show Weight.uniform.val = 1 from rfl,div_one] at x
    exact x.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) measureReal_nonneg)
  have d : p.μ ≤ ENNReal.ofReal (m:ℝ) • joint p.μ 0 :=
    Window.domination state letter (site q c B Weight.uniform b)
      (state_mp q c B Weight.uniform b) (Nat.cast_nonneg m) lo
  have k := Touch.count p (Nat.cast_nonneg m) d
  refine ⟨Nat.cast_le.mp k.2,Touch.bound (Nat.cast_nonneg m) d,?_⟩
  rw [ENNReal.ofReal_natCast] at d
  exact d

end CutOverlaps.History.Junction.Sharp
end

/-! Sharpness with uniform states. The alphabet and the actual family of
similitudes stay fixed as only the report error law varies. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (main : Complete E) (hd : 0 < Module.finrank ℝ E)

include main hd

theorem uniform_series {m : ℕ} (hm : 0 < m) :
    ∃ (A : Type) (_ : MeasurableSpace A) (_ : Fintype A) (_ : Nonempty A)
      (_ : MeasurableSingletonClass A) (g : SimInput A E) (p : ℕ → Law A),
    Series g p ⌈(Module.finrank ℝ E:ℝ)/m⌉₊ ∧ ∀ n, Ceiling (p n) m := by
  obtain ⟨q,c,hq,hc,le,e,⟨F⟩⟩ := frames E hd hm
  obtain ⟨B,pB,big⟩ := Frame.choose (q := q) (c := c) (Module.finrank ℝ E)
  let p := fun n => source q c B Weight.uniform (Weight.rare n)
  have ceiling (n : ℕ) : Ceiling (p n) m := uniform_ceiling le _
  refine ⟨Mark q c B,inferInstance,inferInstance,inferInstance,inferInstance,
    F.input pB,p,?_,ceiling⟩
  rw [←e]
  refine F.series pB big main (fun _ => Weight.uniform) (fun n => ?_)
  have h := (F.valid pB big Weight.uniform (Weight.rare n)).lower main
    (state_count _ _).1 (ceiling n).count
  rwa [←e] at h

theorem infimum {m : ℕ} (hm : 0 < m) (strict : Prop) :
    IsGLB (pool E m strict) (⌈(Module.finrank ℝ E:ℝ)/m⌉₊:ℝ) := by
  constructor
  · rintro _ ⟨A,ma,fa,na,sa,g,p,v,fin,le,_,rfl⟩
    exact v.lower main fin le
  obtain ⟨A,ma,fa,na,sa,g,p,s,ceil⟩ := uniform_series E main hd hm
  intro z hz
  apply ge_of_tendsto s.limit
  exact Eventually.of_forall fun n => hz ⟨A,ma,fa,na,sa,g,p n,s.valid n,s.finite n,
    (ceil n).count,fun _ => ⟨s.independent n,ceil n⟩,rfl⟩

end CutOverlaps.History.Junction.Sharp
end

/-! The same sequence for every subquadratic exponent. Together with
`uniform_series` and `infimum`, this is the sharpness part of Theorem 1.3.3. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (main : Complete E) (hd : 0 < Module.finrank ℝ E)

include main hd

theorem concentrated_series :
    ∃ (A : Type) (_ : MeasurableSpace A) (_ : Fintype A) (_ : Nonempty A)
      (_ : MeasurableSingletonClass A) (g : SimInput A E) (p : ℕ → Law A),
    Series g p 1 ∧ ∀ u : ℝ, 1 ≤ u → u < 2 →
      Tendsto (fun n => averageError (p n) u) atTop (𝓝 0) ∧
      Tendsto (fun n => normError (p n) u) atTop (𝓝 0) := by
  obtain ⟨q,c,hq,hc,_,e,⟨F⟩⟩ := frames E hd hd
  rw [div_self (Nat.cast_ne_zero.mpr hd.ne'),Nat.ceil_one] at e
  obtain ⟨B,pB,big⟩ := Frame.choose (q := q) (c := c) (Module.finrank ℝ E)
  let p := focused q c B
  refine ⟨Mark q c B,inferInstance,inferInstance,inferInstance,inferInstance,
    F.input pB,p,?_,fun _ lo hi => ⟨error_limit q c B lo hi,norm_limit q c B lo hi⟩⟩
  have target : (c:ℝ) = 1 := by rw [e,Nat.cast_one]
  rw [←target]
  apply F.series pB big main Weight.rare
  intro n
  have fin : (p n).active.Finite := (state_count _ _).1
  have h := (F.valid pB big (Weight.rare n) (Weight.rare n)).lower main fin le_rfl
  have pos : (0:ℝ) < (Module.finrank ℝ E:ℝ)/(p n).active.ncard :=
    div_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr (states_positive (p n) fin))
  rw [target]
  exact le_trans (by exact_mod_cast Nat.ceil_pos.mpr pos) h

end CutOverlaps.History.Junction.Sharp
end
