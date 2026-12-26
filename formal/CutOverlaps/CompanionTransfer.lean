import CutOverlaps.SignalTruncation
import MobiusOverlaps.Uniform

/-! Information for a finite report and two arbitrary observation fields.
All conditioning is by the infimum over finite measurable partitions,
as in the definition with the full exterior of a word. -/

noncomputable section
open MeasureTheory Filter Topology Set MobiusOverlaps.Cuts
namespace CutOverlaps.Fields
open Cells

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev Field (Ω : Type*) [M : MeasurableSpace Ω] := Set.Iic M

def visible (L : Field Ω) (R : Cells Ω) :=
  ∀ x, MeasurableSet[L.val] (R.atPoint x)

def costs (μ : Measure Ω) (X : Cells Ω) (L : Field Ω) : Set ℝ :=
  {z | ∃ R : Cells Ω, visible L R ∧ z = entropy μ univ X R}

def conditional (μ : Measure Ω) (X : Cells Ω) (L : Field Ω) :=
  sInf (costs μ X L)

def information (μ : Measure Ω) (X : Cells Ω) (V L : Field Ω) :=
  conditional μ X L - conditional μ X (L ⊔ V)

variable (μ : Measure Ω) (X : Cells Ω) {R W : Cells Ω} {L V : Field Ω}

theorem available (L : Field Ω) : (costs μ X L).Nonempty :=
  ⟨_,blank Ω,fun x => by rw [blank_at]; exact MeasurableSet.univ,rfl⟩

theorem approximate (L : Field Ω) {δ : ℝ} (hd : 0 < δ) :
    ∃ R : Cells Ω, visible L R ∧ entropy μ univ X R < conditional μ X L + δ := by
  obtain ⟨_,⟨R,h,rfl⟩,e⟩ := exists_lt_of_csInf_lt (available μ X L)
    (lt_add_of_pos_right (conditional μ X L) hd)
  exact ⟨R,h,e⟩

theorem coarsen (h : visible L R) (e : L ≤ V) : visible V R :=
  fun x => (show L.val ≤ V.val from e) _ (h x)

theorem joined (h : visible L R) (g : visible (L ⊔ V) W) :
    visible (L ⊔ V) (R.pair W) :=
  fun x => (coarsen h (le_sup_left : L ≤ L ⊔ V) x).inter (g x)

variable [IsFiniteMeasure μ]

theorem lower : BddBelow (costs μ X L) := by
  refine ⟨0,?_⟩
  rintro _ ⟨F,_,rfl⟩
  exact entropy_nonneg μ MeasurableSet.univ X F

theorem compare (h : visible L R) :
    conditional μ X L ≤ entropy μ univ X R :=
  csInf_le (lower μ X) ⟨R,h,rfl⟩

theorem nonneg (V L : Field Ω) : 0 ≤ information μ X V L := by
  refine sub_nonneg.mpr (le_csInf (available μ X L) ?_)
  rintro _ ⟨R,h,rfl⟩
  exact compare μ X (coarsen h le_sup_left)

theorem above (h : visible L R) {δ : ℝ}
    (near : entropy μ univ X W < conditional μ X (L ⊔ V) + δ) :
    information μ X V L ≤ cmi μ X W R + δ := by
  unfold information cmi
  linarith only [near,compare μ X h,entropy_mono μ MeasurableSet.univ X (R.snd W)]

theorem below (h : visible L R) (g : visible (L ⊔ V) W) {δ : ℝ}
    (near : entropy μ univ X R < conditional μ X L + δ) :
    cmi μ X W R ≤ information μ X V L + δ := by
  unfold information cmi
  linarith only [near,compare μ X (joined h g)]

end CutOverlaps.Fields
end

/-! Choose a coarse conditioning partition for the original law and
a joint partition for the new law. The finite comparison carries over
without requiring either field to be countably generated. -/

noncomputable section
open MeasureTheory Filter Topology Set MobiusOverlaps.Cuts
namespace CutOverlaps.Fields
open Cells

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem approximate_both (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : Cells Ω) (V L : Field Ω) {δ : ℝ} (h : 0 < δ) :
    ∃ R W : Cells Ω, cmi P X W R ≤ information P X V L + δ ∧
      information Q X V L ≤ cmi Q X W R + δ := by
  obtain ⟨R,r,rP⟩ := approximate P X L h
  obtain ⟨W,w,wQ⟩ := approximate Q X (L ⊔ V) h
  exact ⟨R,W,below P X r w rP,above Q X r wQ⟩

theorem price {D η : ℝ} (ac : Q ≪ P) (d : 0 ≤ D)
    (cost : Q.real (high P Q D) ≤ η) (X : Cells Ω) (V L : Field Ω) :
    information Q X V L ≤ D * (information P X V L + 1/Real.log 2) +
      η * bits (1/X.parts.card) + 1/Real.log 2 := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure P
  have member (y : Ω) : X.atPoint y ∈ X.parts := X.finite.mem_toFinset.mpr (mem_range_self y)
  have pos := Finset.card_pos.mpr (show X.parts.Nonempty from ⟨_,member x⟩)
  refine le_of_forall_pos_le_add fun ε he => ?_
  let δ := ε / (D+1)
  have hd : 0 < δ := by unfold δ; positivity
  have equal : δ * (D+1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨R,W,hp,hq⟩ := approximate_both P Q X V L hd
  have full : Lists X R X.parts.card := fun _ => ⟨X.parts,le_rfl,fun y _ => member y⟩
  have bound := Signal.truncate ac d cost pos full W
  linarith only [bound,hq,mul_le_mul_of_nonneg_left hp d,equal]

theorem control {C η : ℝ}
    (h : ∀ A, MeasurableSet A → Q.real A ≤ C * P.real A + η) (ac : Q ≪ P) :
    Q.real (high P Q (2 * max C 1)) ≤ 2 * η := by
  let D := 2 * max C 1
  have p : 0 < D := by unfold D; positivity
  let E := high P Q D
  have m : MeasurableSet E := high_measurable _ _ _
  have lo : D * P.real E ≤ Q.real E := high_lower ac p.le m Subset.rfl
  have hi : Q.real E ≤ max C 1 * P.real E + η :=
    (h E m).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg) le_rfl)
  change Q.real E ≤ _
  unfold D at lo
  linarith only [lo,hi]

end CutOverlaps.Fields
end

/-! Transfer of sublinear conditional information under uniform absolute
continuity. The spaces, the finite report, both fields and the positive
asymptotic scale may all vary with the index. -/

noncomputable section
open MeasureTheory Filter Topology Set MobiusOverlaps.Cuts
namespace CutOverlaps.Fields
open Cells

variable {Ω : Type*} [MeasurableSpace Ω]

variable {J : Type*} {E : J → Type*} [∀ j, MeasurableSpace (E j)]

def uniform (P Q : ∀ j, Measure (E j)) :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ j A, MeasurableSet A →
    (Q j).real A ≤ C * (P j).real A + η

theorem of_uniformly {P Q : J → Measure Ω} [∀ j, IsFiniteMeasure (P j)]
    (h : Uniformly P Q) : uniform (E := fun _ => Ω) P Q := by
  intro η hη
  obtain ⟨C,c,a⟩ := h η hη
  exact ⟨C,fun j _ m => (a j).event (zero_le_one.trans c) hη.le m⟩

variable {P Q : ∀ j, Measure (E j)} [∀ j, IsProbabilityMeasure (P j)]
    [∀ j, IsProbabilityMeasure (Q j)]

omit [∀ j, IsProbabilityMeasure (P j)] in
theorem absolute (h : uniform P Q) (j : J) : Q j ≪ P j := by
  refine Measure.AbsolutelyContinuous.mk fun A ha hz => ?_
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) measureReal_nonneg
  obtain ⟨_,s⟩ := h η hη
  simpa only [measureReal_def,hz,ENNReal.toReal_zero,mul_zero] using s j A ha

theorem cutoff {η : ℝ} (h : uniform P Q) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ j, (Q j).real (high (P j) (Q j) D) ≤ η := by
  obtain ⟨C,a⟩ := h (η/2) (half_pos hη)
  refine ⟨2 * max C 1,by positivity,fun j => ?_⟩
  exact (control (a j) (absolute h j)).trans_eq (mul_div_cancel₀ η (by norm_num))

theorem transfer {l : Filter J} {n : J → ℝ} {C : ℝ}
    {X : ∀ j, Cells (E j)} {V L : ∀ j, Field (E j)}
    (h : uniform P Q) (scale : Tendsto n l atTop)
    (size : ∀ᶠ j in l, Real.log (X j).parts.card ≤ C * n j)
    (small : Tendsto (fun j => information (P j) (X j) (V j) (L j) / n j) l (𝓝 0)) :
    Tendsto (fun j => information (Q j) (X j) (V j) (L j) / n j) l (𝓝 0) := by
  have pos := scale.eventually (eventually_gt_atTop (0 : ℝ))
  refine tendsto_order.mpr ⟨fun _ neg => pos.mono fun j pj =>
    neg.trans_le (div_nonneg (nonneg _ _ _ _) pj.le),?_⟩
  intro ε pe
  let B := max C 0 / Real.log 2
  have nn : 0 ≤ B := div_nonneg (le_max_right _ _) log_two_pos.le
  let η := ε/(B+1)
  have live : 0 < η := by unfold η; positivity
  have cheap : η * B < ε := by
    have base : η * (B+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [base,live]
  obtain ⟨D,good,cost⟩ := cutoff h live
  have decay : Tendsto (fun j => (1/Real.log 2)/n j) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop scale
  have lim := (((small.add decay).const_mul D).add_const (η*B)).add decay
  simp only [add_zero,mul_zero,zero_add] at lim
  filter_upwards [lim.eventually (gt_mem_nhds cheap),pos,size] with j lt pj sz
  have width : bits (1/(X j).parts.card) ≤ B * n j := by
    rw [bits,one_div,Real.log_inv,neg_neg]
    unfold B
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sz.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) pj.le)) log_two_pos.le
  have bound := price (absolute h j) good.le (cost j) (X j) (V j) (L j)
  have full := bound.trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left width live.le)) le_rfl)
  refine lt_of_le_of_lt ((div_le_div_of_nonneg_right full pj.le).trans ?_) lt
  change _ ≤ D*(information (P j) (X j) (V j) (L j) / n j + (1/Real.log 2)/n j) +
    η*B + (1/Real.log 2)/n j
  exact le_of_eq (by field_simp)

theorem range_size {Y : Type*} (u : Ω → Y) (hm : ∀ y, MeasurableSet {x | u x = y})
    (hf : (range u).Finite) :
    (byLabel u hm hf).parts.card = (range u).ncard := by
  let f := fun y : Y => {x | u x = y}
  have inj : InjOn f (range u) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    have a : x ∈ f (u x) := rfl
    rw [e] at a
    exact a
  rw [parts,← ncard_eq_toFinset_card _ (byLabel u hm hf).finite]
  change (range (f ∘ u)).ncard = _
  rw [range_comp,inj.ncard_image]

/-- The size hypothesis refers to the actual range, without choosing an ambient alphabet. -/
theorem report_transfer {l : Filter J} {n : J → ℝ} {C : ℝ}
    {Y : J → Type*} {u : ∀ j, E j → Y j} {V L : ∀ j, Field (E j)}
    (hm : ∀ j y, MeasurableSet {x | u j x = y}) (hf : ∀ j, (range (u j)).Finite)
    (h : uniform P Q) (scale : Tendsto n l atTop)
    (size : ∀ᶠ j in l, Real.log (range (u j)).ncard ≤ C * n j)
    (small : Tendsto
      (fun j => information (P j) (byLabel (u j) (hm j) (hf j)) (V j) (L j) / n j) l (𝓝 0)) :
    Tendsto (fun j => information (Q j) (byLabel (u j) (hm j) (hf j)) (V j) (L j) / n j)
      l (𝓝 0) := by
  refine transfer (C := C) h scale ?_ small
  filter_upwards [size] with j b
  rwa [range_size]

end CutOverlaps.Fields
end
