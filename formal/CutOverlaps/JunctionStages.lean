import CutOverlaps.JunctionBackward

/-! Equivalence of point-space lists with heavy events in the
original process. The first mesh has unit side after the rescaling. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

theorem blown_m (S : Similarities A E) (W : Submodule ℝ E) (u : ℝ) :
    Measurable (blown S W u) := measurable_const.smul (S.project_m W)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem thick_m (U : Set E) (b : ℝ) : MeasurableSet (thick U b) := by
  have e : thick U b = ⋃ z ∈ U, ball z b := by
    ext y
    simp only [thick,mem_setOf,mem_iUnion,mem_ball,exists_prop]
  rw [e]
  exact (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).measurableSet

theorem label (S : Similarities A E) (W : Submodule ℝ E) (x : Path A) (u b : ℝ) :
    key b (blown S W u x) = watch S W 0 (u+b) x := by
  change key b (Real.exp u • S.project W x) = key (u+b) (S.project W x + 0)
  funext i
  rw [key,key,add_zero,map_smul,Pi.smul_apply,smul_eq_mul,←mul_assoc,←Real.exp_add,add_comm b]

theorem unit_label (S : Similarities A E) (W : Submodule ℝ E) (x : Path A) (u : ℝ) :
    key 0 (blown S W u x) = watch S W 0 u x := by rw [label,add_zero]

def listed (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (u b θ : ℝ) : Set E :=
  key b ⁻¹' ((watch S W 0 (u+b)) '' likely p S W u b θ)

theorem listed_m (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (u b θ : ℝ) :
    MeasurableSet (listed p S W u b θ) :=
  key_m b (to_countable _).measurableSet

theorem label_iff (s : Scale b) (p : Law A) (S : Similarities A E)
    (W : Submodule ℝ E) (u θ : ℝ) (x : Path A) :
    blown S W u x ∈ listed p S W u b θ ↔ x ∈ likely p S W u b θ := by
  rw [listed,mem_preimage,label]
  refine ⟨?_,fun l => ⟨x,l,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  simp only [likely,heavy,mem_setOf] at hy ⊢
  rw [e,s.nested W S u y x e] at hy
  exact hy

end CutOverlaps.History.Junction.Flight.Arc
end

/-! An integral zoom comparable to exp(2h), made slightly finer so
that rounding errors cost at most one unit at that scale. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

structure Zoom (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b h : ℝ) : Prop where
  scale : Scale b
  nonneg : 0 ≤ h
  low : 2*h ≤ b
  high : b ≤ 2*h + Real.log (Mesh.width E + 2)
  tiny : Mesh.width E * Real.exp (-b) ≤ Real.exp (-(2*h))
  factor : Real.exp (-(2*h)) ≤ (Mesh.width E + 2) * Real.exp (-b)

theorem zoom (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ph : 0 ≤ h) : ∃ b : ℝ, Zoom E b h := by
  let w := Mesh.width E
  have pw : 0 < w := width_pos E
  let M := ⌈(w+1) * Real.exp (2*h)⌉₊
  have lo : (w+1) * Real.exp (2*h) ≤ M := Nat.le_ceil _
  have pm := lt_of_lt_of_le (show 0 < (w+1)*Real.exp (2*h) by positivity) lo
  have hi : (M:ℝ) ≤ (w+2)*Real.exp (2*h) := by
    have e : (M:ℝ) < (w+1)*Real.exp (2*h) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [e,Real.one_le_exp_iff.mpr (show 0 ≤ 2*h by positivity)]
  refine ⟨Real.log M,⟨⟨M,Nat.cast_pos.mp pm,Real.exp_log pm⟩,ph,?_,?_,?_,?_⟩⟩
  · apply Real.exp_le_exp.mp
    rw [Real.exp_log pm]
    exact (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [pw] : (1:ℝ) ≤ w+1)).trans lo
  · apply Real.exp_le_exp.mp
    rw [Real.exp_log pm,Real.exp_add,Real.exp_log (by linarith [width_pos E]),mul_comm]
    exact hi
  · rw [Real.exp_neg,Real.exp_neg,Real.exp_log pm,←div_eq_mul_inv,
      div_le_iff₀ pm,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.exp_pos _).le).trans lo
  rw [Real.exp_neg,Real.exp_neg,Real.exp_log pm,←div_eq_mul_inv,le_div_iff₀ pm,
    inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
  exact hi

end CutOverlaps.History.Junction.Flight.Arc
end

/-! The realized fine labels form a finite set. Their number near any
bounded region is controlled by the conditional-list threshold. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

def pop (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : ℝ) : ℝ :=
  (((2 * side E L 0 + 1)^Module.finrank ℝ E : ℕ) : ℝ)

def targets (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (u b θ : ℝ) :=
  watch S W 0 (u+b) '' likely p S W u b θ

theorem labels_finite (d : IntegrableWords p S) (W : Submodule ℝ E) (t : ℝ) :
    (range (watch S W 0 t)).Finite := by
  obtain ⟨R,_,bd⟩ := d.bounded
  refine (Mesh.box (key t (0:E)) (side E R t)).finite_toSet.subset ?_
  rintro _ ⟨x,rfl⟩
  change key t (S.project W x + 0) ∈ Mesh.box _ _
  rw [add_zero]
  apply Mesh.reaches
  rw [dist_zero_right,mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  exact (projection_bound _ _).trans (bd x)

theorem target_fin (d : IntegrableWords p S) (W : Submodule ℝ E) (u b θ : ℝ) :
    (targets p S W u b θ).Finite :=
  (labels_finite d W (u+b)).subset (image_subset_range _ _)

theorem targets_near (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (s : Zoom E b h) (u θ L : ℝ) (o : E) :
    ∃ F : Finset (Index E), (F.card:ℝ) ≤ pop E (1+L) * Real.exp (θ*b) ∧
      ∀ k ∈ targets p S W u b θ, dist (center b k) o ≤ L → k ∈ F := by
  let P := Mesh.box (key 0 o) (side E (1+L) 0)
  obtain ⟨F,a,z⟩ := Forecast.slots (μ := p.μ) (s.scale.nested W S u) P (θ*b)
  refine ⟨F,by simpa only [P,box_size,pop] using a,?_⟩
  rintro _ ⟨x,hx,rfl⟩ e
  apply z _ hx
  rw [←unit_label]
  apply Mesh.reaches
  rw [Real.exp_zero,neg_zero,Real.exp_zero,mul_one,mul_one]
  apply (dist_triangle _ (center b (key b (blown S W u x))) _).trans
  rw [←label] at e
  exact add_le_add (((Mesh.close _ _).trans s.tiny).trans (Real.exp_le_one_iff.mpr
    (by linarith only [s.nonneg]))) e

end CutOverlaps.History.Junction.Flight.Arc
end

/-! A translated list hit identifies a realized center within one
extra mesh unit. At most a bounded number of input labels can lead to each center. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

theorem from_hit (s : Zoom E b h)
    (e : v ∈ thick (listed p S W u b θ) (C * Real.exp (-(2*h)))) :
    ∃ k ∈ targets p S W u b θ, dist v (center b k) ≤ (C+1)*Real.exp (-(2*h)) := by
  obtain ⟨z,hz,g⟩ := e
  refine ⟨key b z,hz,?_⟩
  rw [add_mul,one_mul]
  exact (dist_triangle _ z _).trans (add_le_add g.le ((Mesh.close _ _).trans s.tiny))

omit [MeasurableSpace E] [BorelSpace E] in
theorem Zoom.shrinks (s : Zoom E b h) :
    Real.exp (-(2*h)) ≤ Real.exp (-h) ∧ Real.exp (-h) ≤ 1 :=
  ⟨Real.exp_le_exp.mpr (by linarith only [s.nonneg]),
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.nonneg)⟩

def lifted (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (C : ℝ) := (C+1)*(Mesh.width E+2)

def origins (v : E) (C b : ℝ) (k : Index E) :=
  Mesh.box (key b (center b k - v)) (side E (lifted E C) 0)

omit [MeasurableSpace E] [BorelSpace E] in
theorem leads (s : Zoom E b h) (pc : 1 ≤ C)
    (hit : dist (z+v) (center b k) ≤ (C+1) * Real.exp (-(2*h))) :
    key b z ∈ origins v C b k := by
  apply Mesh.reaches
  rw [Real.exp_zero,mul_one,←dist_add_right z _ v,sub_add_cancel,lifted,mul_assoc]
  exact hit.trans (mul_le_mul_of_nonneg_left s.factor (by linarith only [pc]))

omit [MeasurableSpace E] [BorelSpace E] in
theorem origins_count (v : E) (C b : ℝ) (F : Finset (Index E)) :
    ((F.biUnion (origins v C b)).card:ℝ) ≤ (F.card:ℝ)*pop E (lifted E C) := by
  have l : ((F.biUnion (origins v C b)).card:ℝ) ≤
      ∑ k ∈ F, ((origins v C b k).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
  simpa only [origins,box_size,Finset.sum_const,nsmul_eq_mul,pop] using l

end CutOverlaps.History.Junction.Flight.Arc
end

/-! A general counting bound for points outside a larger list, when
each coarse label admits only a controlled number of candidate fine labels. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable {Ω I J' : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Report Ω I} {Y : Report Ω J'} {E₀ : Set Ω}

theorem fine_share (r : ℝ) (j : J') (i : I)
    (small : ∀ x ∈ E₀, x ∉ heavy μ X Y r) :
    μ.real (E₀ ∩ Y.fibre j ∩ X.fibre i) ≤ Real.exp (-r) * mass μ Y j := by
  by_cases b : 0 < mass μ Y j
  · rcases (E₀ ∩ Y.fibre j ∩ X.fibre i).eq_empty_or_nonempty with e|⟨x,h⟩
    · simpa only [e,measureReal_empty] using mul_nonneg (Real.exp_pos (-r)).le b.le
    have g : ¬mass μ Y j ≤ Real.exp r * mass μ X i := by
      intro u
      apply small x h.1.1
      change 0 < mass μ Y (Y x) ∧ mass μ Y (Y x) ≤ Real.exp r * mass μ X (X x)
      rw [show Y x = j from h.1.2,show X x = i from h.2]
      exact ⟨b,u⟩
    refine (measureReal_mono inter_subset_right).trans ?_
    rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
    exact (lt_of_not_ge g).le
  have u : mass μ Y j = 0 := le_antisymm (le_of_not_gt b) (nn ..)
  rw [u,mul_zero]
  exact (measureReal_mono (fun _ hx => hx.1.2 : E₀ ∩ Y.fibre j ∩ X.fibre i ⊆ Y.fibre j)).trans_eq u

theorem coarse_share (r : ℝ) (j : J') (s : Finset I)
    (small : ∀ x ∈ E₀, x ∉ heavy μ X Y r)
    (listed : ∀ x ∈ E₀, Y x = j → X x ∈ s) :
    μ.real (E₀ ∩ Y.fibre j) ≤ s.card * (Real.exp (-r) * mass μ Y j) := by
  have incl : E₀ ∩ Y.fibre j ⊆ ⋃ i ∈ s, E₀ ∩ Y.fibre j ∩ X.fibre i :=
    fun x h => mem_iUnion₂.mpr ⟨X x,listed _ h.1 h.2,h,rfl⟩
  refine (measureReal_mono incl (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  exact (Finset.sum_le_sum (fun i _ => fine_share r j i small)).trans_eq
    (by rw [Finset.sum_const,nsmul_eq_mul])

theorem light_cost (r : ℝ) (fin : (range Y).Finite)
    (small : ∀ x ∈ E₀, x ∉ heavy μ X Y r)
    (covers : ∀ j, ∃ s : Finset I, (s.card:ℝ) ≤ L ∧
      ∀ x ∈ E₀, Y x = j → X x ∈ s) :
    μ.real E₀ ≤ L * Real.exp (-r) := by
  let t := fin.toFinset
  have eq : (⋃ j ∈ t, Y.fibre j) = univ :=
    eq_univ_of_forall fun x => mem_iUnion₂.mpr ⟨Y x,fin.mem_toFinset.mpr ⟨x,rfl⟩,rfl⟩
  have sum : ∑ j ∈ t, mass μ Y j = 1 := by
    unfold mass
    rw [←measureReal_biUnion_finset (μ := μ) (s := t) (Y.separate.set_pairwise _)
      (fun _ _ => Y.fibre_m _),eq,probReal_univ]
  have e : E₀ ⊆ ⋃ j ∈ t, E₀ ∩ Y.fibre j :=
    fun x h => mem_iUnion₂.mpr ⟨Y x,fin.mem_toFinset.mpr ⟨x,rfl⟩,h,rfl⟩
  refine (measureReal_mono e (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine le_trans (b := ∑ j ∈ t, L * Real.exp (-r) * mass μ Y j) ?_ ?_
  · refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨s,b,h⟩ := covers j
    rw [mul_assoc]
    exact (coarse_share r j s small h).trans
      (mul_le_mul_of_nonneg_right b (mul_nonneg (Real.exp_pos _).le (nn ..)))
  rw [←Finset.mul_sum,sum,mul_one]

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Uniform translated false-positive estimate. Its scale exponent
is the difference of the two conditional information thresholds. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

def penaltyFactor (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (C : ℝ) :=
  pop E (1+(C+1+Mesh.width E)) * pop E (lifted E C)

theorem off_rate (d : IntegrableWords p S) (s : Zoom E b h) (pc : 1 ≤ C)
    (W : Submodule ℝ E) (u θ φ : ℝ) (v : E) :
    p.μ.real {x | blown S W u x ∉ listed p S W u b φ ∧
      blown S W u x + v ∈ thick (listed p S W u b θ) (C * Real.exp (-(2*h)))} ≤
      penaltyFactor E C * Real.exp ((θ-φ)*b) := by
  let L := pop E (1+(C+1+Mesh.width E)) * Real.exp (θ*b)
  refine (light_cost (φ*b) (X := watch S W 0 (u+b))
    (L := L * pop E (lifted E C)) (labels_finite d W u) ?_ ?_).trans_eq ?_
  · intro x hx
    exact mt (label_iff s.scale p S W u φ x).mpr hx.1
  · intro j
    obtain ⟨F,cf,cover⟩ := targets_near p S W s u θ (C+1+Mesh.width E) (center 0 j + v)
    have nn : 0 ≤ pop E (lifted E C) := Nat.cast_nonneg _
    refine ⟨F.biUnion (origins v C b),(origins_count ..).trans
      (mul_le_mul_of_nonneg_right cf nn),?_⟩
    intro x hx e
    obtain ⟨k,hk,a⟩ := from_hit s hx.2
    rw [←label]
    refine Finset.mem_biUnion.mpr ⟨k,cover _ hk ?_,leads s pc a⟩
    refine (dist_triangle _ (blown S W u x + v) _).trans ?_
    rw [dist_add_right,dist_comm (Mesh.center b k)]
    have h := Mesh.close 0 (blown S W u x)
    rw [unit_label,e,neg_zero,Real.exp_zero,mul_one] at h
    exact add_le_add (a.trans (mul_le_of_le_one_right (by linarith only [pc]) (s.shrinks.1.trans s.shrinks.2))) h
  unfold L penaltyFactor
  rw [sub_mul,sub_eq_add_neg,Real.exp_add]
  ring

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Keep the first overshoot and a recentered good event. A common
choice of thresholds works uniformly in the starting scale. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

def advance (T : Trial A) (x : Path A) := shift (T.N x) x

def stage (S : Similarities A E) (T : Trial A) (u B : ℝ) (G : Set (Path A)) :=
  {x | front S (T.N x) x ≤ u+B ∧ advance T x ∈ G}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem advance_m (T : Trial A) : Measurable (advance T) :=
  select_m (f := fun i : ℕ => shift (i:ℤ)) T.meas (fun _ => measurable_shift _)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nonempty A] in
theorem stage_m (S : Similarities A E) (T : Trial A) (u B : ℝ) (m : MeasurableSet G) :
    MeasurableSet (stage S T u B G) :=
  (measurableSet_le (select_m (f := front S) T.meas (front_m S)) measurable_const).inter
    (advance_m T m)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem stage_charge (q : Outbound p S a) (pe : 0 < ε) :
    ∃ γ L : ℝ, 0 < γ ∧ ∀ B, L ≤ B → ∀ G : Set (Path A), MeasurableSet G →
      p.μ.real Gᶜ ≤ γ → ∀ u, 0 ≤ u →
        p.μ.real (stage S (pass q.here u 0) u B G)ᶜ ≤ ε := by
  obtain ⟨γ,pg,h⟩ := q.uniform (half_pos pe)
  obtain ⟨L,t⟩ := eventually_atTop.mp (q.tight (half_pos pe))
  refine ⟨γ,L,pg,fun B l G mg small u pu => ?_⟩
  let n := hit (front S) u
  have sub : (stage S (pass q.here u 0) u B G)ᶜ ⊆
      {x | u+B < front S (n x) x} ∪ {x | shift (n x) x ∈ Gᶜ} := by
    intro x hx
    by_cases e : front S (n x) x ≤ u+B
    · exact Or.inr (fun g => hx ⟨e,g⟩)
    exact Or.inl (not_le.mp e)
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add (t B l u pu) (h _ mg.compl small u pu)).trans_eq (add_halves _)))

theorem clock_agree (T : Trial A) (p : Law A) :
    ∀ᵐ x ∂p.μ, ∀ᵐ y ∂T.rows p x, atCut (T.N x) y = atCut (T.N x) x := by
  filter_upwards [ae_all_iff.mpr fun n => (now p n).fibre] with x hx
  exact hx (T.N x)

end CutOverlaps.History.Junction.Flight.Arc
end

/-! A second cut at the deterministic loss u+h reads the first
recentered event whenever the first overshoot leaves enough room. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem front_eq (S : Similarities A E) (e : atCut n y = atCut n x) :
    front S n y = front S n x :=
  congrArg (spanCost S) ((Clock.equals _ _ _).mp e).2

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem same_time (T : Trial A) (S : Similarities A E)
    (e : atCut (T.N x) y = atCut (T.N x) x) :
    T.N y = T.N x ∧ front S (T.N y) y = front S (T.N x) x := by
  have f := T.known _ _ _ e.symm rfl
  exact ⟨f,by rw [f]; exact front_eq _ e⟩

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E] in
theorem reads_stage (q : Ladder (front S) a) (ready : S.Before t G)
    (space : B + t ≤ h) (ph : 0 ≤ h)
    (e : atCut n y = atCut n x) (long : u+h ≤ front S n x)
    (hy : y ∈ stage S (pass q u 0) u B G) :
    x ∈ stage S (pass q u 0) u B G := by
  let i := hit (front S) u x
  have l : i ≤ n := q.first.mpr ((le_add_of_nonneg_right ph).trans long)
  have a : hit (front S) u y = i := (hit_agree q e.symm l).symm
  change front S (hit (front S) u y) y ≤ u+B ∧ shift (hit (front S) u y) y ∈ G at hy
  rw [a,front_eq S (Clock.earlier l e)] at hy
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  have e' : atCut m (shift i y) = atCut m (shift i x) := by
    simpa only [atCut,add_at,Nat.cast_add] using e
  have f : Trip.factor S.ρ (chunk m (shift i x)) ≤ Real.exp (-t) := by
    rw [←exp_cost]
    rw [front_add] at long
    apply Real.exp_le_exp.mpr
    change -front S m (shift i x) ≤ -t
    linarith only [long,space,hy.1]
  exact ⟨hy.1,(ready.2 _ _ _ e'.symm f).mpr hy.2⟩

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Transport a unit-radius ball estimate through a stopped prefix.
Only a common upper bound on its overshoot is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

def balls (S : Similarities A E) (ν : Measure (Path A)) (J : Submodule ℝ E)
    (u b C κ t : ℝ) (G : Set (Path A)) : Prop :=
  ∀ z : E, ν.real (G ∩ {x | dist (blown S J u x) z ≤ C * Real.exp (-b)}) ≤ Real.exp (-(κ*t))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem scale_dist (u : ℝ) (x y : E) :
    dist (Real.exp u • x) (Real.exp u • y) = Real.exp u * dist x y := by
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,dist_eq_norm]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem undo_scale (u : ℝ) (x y : E) :
    dist (Real.exp u • x) y = Real.exp u * dist x (Real.exp (-u) • y) := by
  rw [←scale_dist,smul_smul,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

omit [BorelSpace E] in
theorem ball_back {O : Submodule ℝ E}
    (fits : S.Fits (chunk n x) J O 0) (eq : chunk n y = chunk n x)
    (overshoot : front S n x ≤ u+a+B)
    (ok : C ≤ Real.exp (h-B-t))
    (e : dist (blown S J u y) z ≤ C * Real.exp (-(a+h))) :
    dist (S.project O (shift n y))
      (proj O ((Trip.product S.f (chunk n x)).symm (Real.exp (-u) • z))) ≤ Real.exp (-t) := by
  let q := chunk n x
  let r := (Trip.product S.f q).symm (Real.exp (-u) • z)
  have l : points S.f q r = Real.exp (-u) • z := by
    rw [←Trip.product_apply]
    exact (Trip.product S.f q).apply_symm_apply _
  apply (mul_le_mul_iff_right₀ (Trip.factor_pos S.pos q)).mp
  unfold q at l
  have f := fits (S.Y (shift n y)) r
  rw [zero_mul,add_zero,l,←eq,←S.code.iterate,eq] at f
  refine f.trans ((projected_bound J (S.Y y) _).trans ?_)
  rw [blown,undo_scale] at e
  apply (mul_le_mul_iff_right₀ (Real.exp_pos u)).mp
  refine e.trans ((mul_le_mul_of_nonneg_right ok (Real.exp_pos _).le).trans ?_)
  rw [←exp_cost,←Real.exp_add,←Real.exp_add,←Real.exp_add]
  exact Real.exp_le_exp.mpr (by change spanCost S q ≤ _ at overshoot; linarith)

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Conditional ball bounds for measurable stopped stages, keeping
the elapsed length fixed when lifting the reference-law estimate. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

def originalBall (S : Similarities A E) (ν : Measure (Path A)) (O : Submodule ℝ E)
    (κ t : ℝ) (G : Set (Path A)) : Prop :=
  ∀ z : E, ν.real (G ∩ {x | dist (S.project O x) z ≤
    1 * Real.exp (-t)}) ≤ Real.exp (-(κ*t))

theorem stage_ball {O : Submodule ℝ E}
    (e : ∀ᵐ y ∂T.rows p x, atCut (T.N x) y = atCut (T.N x) x)
    (fits : S.Fits (chunk (T.N x) x) J O 0) (ok : C ≤ Real.exp (h-B-t))
    (m : MeasurableSet G)
    (raw : originalBall S (p.fresh (T.last x)) O κ t G) :
    balls S (T.rows p x) J u (a+h) C κ t (stage S T (u+a) B G) := by
  intro z
  let n := T.N x
  let z' := proj O ((Trip.product S.f (chunk n x)).symm (Real.exp (-u) • z))
  let K := G ∩ {x | dist (S.project O x) z' ≤ 1 * Real.exp (-t)}
  have mK : MeasurableSet K :=
    m.inter (measurableSet_le ((S.project_m O).dist measurable_const) measurable_const)
  have g := raw z'
  rw [←(trial_shift p T x).measureReal_preimage mK.nullMeasurableSet] at g
  refine le_trans ?_ g
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [e] with y ey hy
  have b := same_time T S ey
  obtain ⟨l,hG⟩ := hy.1
  rw [b.2] at l
  rw [advance,b.1] at hG
  refine ⟨hG,?_⟩
  rw [mem_setOf,one_mul]
  exact ball_back fits ((Clock.equals _ _ _).mp ey).2 l ok hy.2

end CutOverlaps.History.Junction.Flight.Arc
end

/-! For the fixed first direction the extra deletion can be included
in the common restriction. It is still decided before the second cut. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

theorem restore {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {ν : Measure Z} {μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {ρ : ProbabilityTheory.Kernel Z Ω} [IsMarkovKernel ρ]
    (h : ρ ∘ₘ ν = μ) {V : Set Ω} (m : MeasurableSet V)
    (l : ∀ᵐ z ∂ν, (ρ z).real V ≤ ε) : μ.real V ≤ ε := by
  have i := (Report.kernel_mean h ((integrable_const (1:ℝ)).indicator m)).2
  have g : Integrable (fun z => (ρ z).real V) ν ∧
      (∫ z, (ρ z).real V ∂ν) = μ.real V := by
    simpa only [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one] using i
  rw [←g.2]
  exact (integral_mono_ae g.1 (integrable_const ε) l).trans_eq (by simp)

omit [BorelSpace E] in
theorem first_core (h : S.Deletion p {W} κ 1) (pg : 0 < γ) :
    ∀ᶠ t : ℝ in atTop, ∃ G, S.Before t G ∧ p.μ.real Gᶜ ≤ γ ∧
      ∀ᵐ z ∂p.pasts, originalBall S (p.fresh z) W κ t G := by
  obtain ⟨c,U,V,hc,m,n,limit,good⟩ := h
  have e := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  filter_upwards [good,limit.eventually_lt_const (half_pos pg),
    e.eventually_lt_const (half_pos pg)] with t g l k
  have E := n t W rfl
  have sub : (U t \ V t W)ᶜ ⊆ (U t)ᶜ ∪ V t W := by
    intro x hx
    by_cases a : x ∈ V t W
    · exact Or.inr a
    exact Or.inl (fun u => hx ⟨u,a⟩)
  refine ⟨U t \ V t W,⟨(m t).1.diff E.1,?_⟩,?_,g.mono (fun _ v => (v W rfl).2)⟩
  · intro x y i eq r
    exact and_congr ((m t).2 x y i eq r) (not_congr (E.2 x y i eq r))
  have v := restore p.regroup E.1 (g.mono fun _ z => (z _ rfl).1)
  exact (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add l.le (v.trans k.le)).trans_eq (add_halves _)))

end CutOverlaps.History.Junction.Flight.Arc
end

/-! At the first cut the same good set controls every center and is
readable in every second-cut row. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

structure First (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (q : Ladder (front S) a) (u h C κ t : ℝ) (G : Set (Path A)) : Prop where
  measurable : MeasurableSet G
  seen : ∀ x y, atCut ((pass q (u+h) 0).N x) y = atCut ((pass q (u+h) 0).N x) x →
    y ∈ G → x ∈ G
  cost : ∀ᵐ x ∂p.μ, balls S ((pass q u 0).rows p x) W u h C κ t G

theorem first_trial (q : Ladder (front S) a) (w : S.stable p W)
    (raw : ∀ᵐ z ∂p.pasts, originalBall S (p.fresh z) W κ t G)
    (ready : S.Before t G) (space : B+t ≤ h) (ph : 0 ≤ h)
    (ok : C ≤ Real.exp (h-B-t)) (u : ℝ) :
    First p S W q u h C κ t (stage S (pass q u 0) u B G) := by
  let T := pass q u 0
  refine ⟨stage_m _ _ _ _ ready.1, fun x _ e => reads_stage q ready space ph e
    (pass_lower q (u+h) 0 x),?_⟩
  filter_upwards [clock_agree T p,T.outer p raw] with x hx r
  have f : S.Fits (chunk (T.N x) x) W W 0 := by
    intro x y
    rw [zero_mul,add_zero,step_word w.2]
  simpa only [zero_add,add_zero] using
    (stage_ball (a := 0) (u := u) hx f ok ready.1 r)

end CutOverlaps.History.Junction.Flight.Arc
end

/-! The line chosen after the second cut may depend on the entire
prefix. Its loss is paid once in each row and is independent of the target cells. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

def transverse (S : Similarities A E) (ν : Measure (Path A)) (J : Submodule ℝ E)
    (u h C κ t c : ℝ) (D : Set (Path A)) : Prop :=
  ∃ H : Set (Path A), MeasurableSet H ∧ ν.real H ≤ Real.exp (-(c*t)) ∧
    balls S ν J u (2*h) C κ t (D \ H)

def Second (p : Law A) (S : Similarities A E) (K : Set (Submodule ℝ E))
    (q : Ladder (front S) a) (u h C κ t c : ℝ) (D : Set (Path A)) : Prop :=
  MeasurableSet D ∧ ∀ᵐ x ∂p.μ, ∀ J ∈ K,
    transverse S ((pass q (u+h) 0).rows p x) J u h C κ t c D

theorem second_row {O : Submodule ℝ E}
    (e : ∀ᵐ y ∂T.rows p x, atCut (T.N x) y = atCut (T.N x) x)
    (fits : S.Fits (chunk (T.N x) x) J O 0) (ok : C ≤ Real.exp (h-B-t))
    (m : MeasurableSet G) (n : MeasurableSet H)
    (price : (p.fresh (T.last x)).real H ≤ Real.exp (-(c*t)))
    (raw : originalBall S (p.fresh (T.last x)) O κ t (G \ H)) :
    transverse S (T.rows p x) J u h C κ t c (stage S T (u+h) B G) := by
  let U := advance T ⁻¹' H
  have f := stage_ball (a := h) (u := u) e fits ok (m.diff n) raw
  rw [←two_mul] at f
  refine ⟨U,advance_m T n,?_,?_⟩
  · rw [←(trial_shift p T x).measureReal_preimage n.nullMeasurableSet] at price
    refine le_trans ?_ price
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [e] with y ey hy
    change advance T y ∈ H at hy
    rw [advance,(same_time T S ey).1] at hy
    exact hy
  intro z
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (f z)
  exact fun _ e => ⟨⟨e.1.1.1,e.1.1.2,e.1.2⟩,e.2⟩

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Lift uniform transverse deletion through a deterministic second
threshold. The directional exceptional rate is fixed before all geometric scales. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

theorem second_trial (q : Ladder (front S) a)
    (allow : ∀ J ∈ K, S.Allows K J 0)
    (del : S.Deletion p K κ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → ∀ᶠ t : ℝ in atTop,
    ∃ G : Set (Path A), MeasurableSet G ∧ p.μ.real Gᶜ ≤ γ ∧
      ∀ u h C B : ℝ, C ≤ Real.exp (h-B-t) →
        Second p S K q u h C κ t c (stage S (pass q (u+h) 0) (u+h) B G) := by
  obtain ⟨c,G,H,pc,m,n,l,r⟩ := del
  refine ⟨c,pc,fun γ pg => ?_⟩
  filter_upwards [l.eventually_lt_const pg,r] with t e g
  refine ⟨G t,(m t).1,e.le,fun u h C B ok => ⟨stage_m _ _ _ _ (m t).1,?_⟩⟩
  let T := pass q (u+h) 0
  filter_upwards [clock_agree T p,T.outer p g] with x hx r
  intro J hj
  obtain ⟨V,v,f⟩ := allow J hj (chunk (T.N x) x)
  exact second_row hx f ok (m t).1 (n t V v).1 (r _ v).1 (r _ v).2

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Simultaneous cuts using the same loss origin. For fixed error
probability the two overshoots may be bounded by a constant; the deletion
depth is h minus a fixed offset, preserving the full asymptotic exponents. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

variable {ξ M N : ℝ} {q : Ladder (front S) a}

theorem together (q : Outbound p S a) (w : S.stable p W)
    (fixed : S.Deletion p {W} κ 1)
    (allow : ∀ J ∈ K, S.Allows K J 0) (del : S.Deletion p K ξ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ M N γ : ℝ, 0 < γ →
      ∃ L : ℝ, ∀ᶠ h : ℝ in atTop, ∀ u : ℝ, 0 ≤ u →
      ∃ G H : Set (Path A),
        p.μ.real (G ∩ H)ᶜ ≤ γ ∧ First p S W q.here u h M κ (h-L) G ∧
          Second p S K q.here u h N ξ (h-L) c H := by
  obtain ⟨c,pc,hc⟩ := second_trial q.here allow del
  refine ⟨c,pc,fun M N γ pg => ?_⟩
  obtain ⟨β,B,pb,tight⟩ := stage_charge q (half_pos pg)
  obtain ⟨r,ge,pr⟩ := (((Real.tendsto_exp_atTop).eventually
    (eventually_ge_atTop (max M N))).and (eventually_ge_atTop 0)).exists
  let L := r+B
  refine ⟨L,?_⟩
  have f : Tendsto (fun h : ℝ => h-L) atTop atTop := tendsto_atTop.2 fun x =>
    (eventually_ge_atTop (x+L)).mono (fun _ e => le_sub_iff_add_le.mpr e)
  filter_upwards [f.eventually (first_core fixed pb),f.eventually (hc β pb),
    eventually_ge_atTop (0:ℝ)] with h g v ph u pu
  obtain ⟨G,m,cG,z⟩ := g
  obtain ⟨H,n,cH,y⟩ := v
  have space : B+(h-L) ≤ h := by unfold L; linarith only [pr]
  have b : max M N ≤ Real.exp (h-B-(h-L)) := by
    rw [show h-B-(h-L) = r by unfold L; ring]
    exact ge
  refine ⟨_,_,?_, first_trial q.here w z m space ph (max_le_iff.mp b).1 u,
    y u h N B (max_le_iff.mp b).2⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans
    ((add_le_add (tight B le_rfl _ m.1 cG u pu) (tight B le_rfl _ n cH _ (add_nonneg pu ph))).trans_eq
      (add_halves _))

end CutOverlaps.History.Junction.Flight.Arc
end

/-! For a short-arc target to be relevant at either conditional cut,
the scaled point must approach its center at the coarser scale. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

def near (S : Similarities A E) (W : Submodule ℝ E) (u b h M : ℝ) (G : Set (Path A))
    (z : E) (k : Index E) :=
  {x | x ∈ G ∧ dist (blown S W u x + z) (center b k) ≤ M * Real.exp (-h)}

theorem near_m (S : Similarities A E) (W : Submodule ℝ E) (u b h M : ℝ)
    (m : MeasurableSet G) (z : E) (k : Index E) : MeasurableSet (near S W u b h M G z k) :=
  m.inter (measurableSet_le (((blown_m S W u).add_const z).dist measurable_const) measurable_const)

theorem cutoff_sum {I : Type*} {f : I → ℝ} {X Y : Finset I} (p : 0 ≤ R)
    (bound : ∀ k ∈ X, f k ≤ R) (rare : ∀ k ∈ X, k ∉ Y → f k ≤ 0) :
    ∑ i ∈ X, f i ≤ Y.card * R := by
  have h (i) (hi : i ∈ X) : f i ≤ if i ∈ Y then R else 0 := by
    split
    · exact bound _ hi
    exact rare _ hi (by assumption)
  refine (Finset.sum_le_sum h).trans ?_
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (fun _ q => (Finset.mem_filter.mp q).2))) p

omit [BorelSpace E] in
theorem localizes (bd : ∀ x, ‖S.Y x‖ ≤ B) (W : Submodule ℝ E)
    (h : u ≤ front S n x) (e : chunk n y = chunk n x) :
    dist (blown S W u y) (Real.exp u • pivot S W (chunk n x)) ≤ B := by
  rw [blown,scale_dist,←e]
  refine (mul_le_mul_of_nonneg_left (around_pivot (u := u) bd n y ?_ W) (Real.exp_pos _).le).trans_eq ?_
  · unfold front
    rw [e]
    exact h
  rw [mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Count relevant centers after conditioning at the first cut.
The initial prefix leaves only a bounded number of coarse translated cells. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

variable {ξ M N : ℝ} {q : Ladder (front S) a}

variable {Λ : Finset (Index E)}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem first_visit (s : Zoom E b h) (pM : 0 ≤ M)
    (list : ∀ k ∈ Λ, k ∈ targets p S W u b θ) (z : E)
    [IsProbabilityMeasure ν]
    (loc : ∀ᵐ y ∂ν, dist (blown S W u y) o ≤ B)
    (bound : balls S ν W u h M κ t G) :
    ∑ k ∈ Λ, ν.real (near S W u b h M G z k) ≤
      pop E (1+(M+B)) * Real.exp (θ*b) * Real.exp (-(κ*t)) := by
  obtain ⟨F,c,e⟩ := targets_near p S W s u θ (M+B) (o+z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right c (Real.exp_pos _).le)
  apply cutoff_sum (Real.exp_pos _).le
  · intro k _
    refine (measureReal_mono ?_).trans (bound (center b k - z))
    rintro y ⟨g,d⟩
    refine ⟨g,?_⟩
    rw [mem_setOf,←dist_add_right _ _ z,sub_add_cancel]
    exact d
  intro k hk bad
  suffices v : ∀ᵐ y ∂ν, y ∉ near S W u b h M G z k by
    have m : ν (near S W u b h M G z k) = 0 := by
      simpa only [ae_iff,not_not] using v
    rw [measureReal_def,m,ENNReal.toReal_zero]
  filter_upwards [loc] with y hy l
  apply bad (e _ (list k hk) ?_)
  refine (dist_triangle _ (blown S W u y + z) _).trans ?_
  rw [dist_add_right,dist_comm (Mesh.center b k)]
  exact add_le_add (l.2.trans (mul_le_of_le_one_right pM s.shrinks.2)) hy

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Integrate the first-row count over the actual point law. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

variable {ξ M N : ℝ} {q : Ladder (front S) a}

variable {Λ : Finset (Index E)} {vᵢ : Fin m → E}

theorem first_price (s : Zoom E b h) (pM : 0 ≤ M)
    (list : ∀ k ∈ Λ, k ∈ targets p S W u b θ) (z : E)
    (bd : ∀ x, ‖S.Y x‖ ≤ B)
    (e : First p S W q u h M κ t G) :
    ∑ k ∈ Λ, p.μ.real (near S W u b h M G z k) ≤
      pop E (1+(M+B)) * Real.exp (θ*b) * Real.exp (-(κ*t)) := by
  let T := pass q u 0
  have nn : 0 ≤ pop E (1+(M+B)) * Real.exp (θ*b) * Real.exp (-(κ*t)) := by
    unfold pop
    positivity
  have c := count_mean (T.total p) Λ (fun k => near_m S W u b h M e.measurable z k)
    MeasurableSet.empty nn
  rw [measureReal_empty,zero_mul,add_zero] at c
  apply c
  filter_upwards [T.reads p,e.cost] with x hx he _
  have f := hx.mono fun _ h => localizes bd W (pass_lower q u 0 x) h
  exact first_visit s pM list z f he

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Any admissible zero- or one-dimensional displacement space
fits an ambient line kernel; an actual target cell accepts at most one column. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

open Module Views
variable {vᵢ : Fin m → E}

omit [BorelSpace E] in
theorem column_line (w : S.stable p W) (l : W < (S.carrier p).direction)
    (col : Columns S p W R C h vᵢ) :
    ∃ z J, J ∈ S.Lines p W ∧ ∀ i,
      ‖vᵢ i - z‖ ≤ R * Real.exp (-h) ∧ ‖proj J (vᵢ i - z)‖ ≤ R * Real.exp (-(2*h)) := by
  obtain ⟨⟨z,_,L,rank,inc,g⟩,_⟩ := col
  have e : ∃ J ∈ S.Lines p W, W ⊔ L ≤ J := by
    by_cases u : W = W ⊔ L
    · obtain ⟨J,hj⟩ := lines_nonempty w l
      exact ⟨J,hj,by rw [←u]; exact hj.1⟩
    have lt : W < W ⊔ L := le_sup_left.lt_of_ne u
    have a := Submodule.finrank_sup_add_finrank_inf_eq W L
    have b := Submodule.finrank_lt_finrank_of_lt lt
    exact ⟨W ⊔ L,⟨lt.le,sup_le w.1 (inc.trans inf_le_left),by omega⟩,le_rfl⟩
  obtain ⟨J,j,le⟩ := e
  refine ⟨z,J,j,fun i => ⟨(g i).1,?_⟩⟩
  rw [←Views.compose le]
  exact (projection_bound ..).trans (g i).2

omit [BorelSpace E] in
theorem one_column (col : Columns S p W R C h vᵢ) (pc : 1 ≤ C)
    {i j : Fin m} (e : dist (v + vᵢ i) z ≤ (C+1)*Real.exp (-(2*h)))
    (f : dist (v + vᵢ j) z ≤ (C+1)*Real.exp (-(2*h))) : i = j := by
  by_contra ne
  have a := (dist_triangle_right _ _ _).trans (add_le_add e f)
  rw [dist_add_left] at a
  have q := (col.2 i j ne).trans a
  linarith only [q,mul_pos (show 0 < C+1 by linarith only [pc]) (Real.exp_pos (-(2*h)))]

omit [BorelSpace E] in
theorem transverse_near (l : W ≤ J)
    (small : ‖proj J (v-z)‖ ≤ R * Real.exp (-(2*h)))
    (hit : dist (blown S W u y + v) o ≤ (C+1)*Real.exp (-(2*h))) :
    dist (blown S J u y) (proj J (o-z)) ≤ (C+1+R) * Real.exp (-(2*h)) := by
  have e : blown S J u y = proj J (blown S W u y) := by
    rw [blown,blown,map_smul,S.project_between l]
  have a := (projection_bound J _).trans (show ‖blown S W u y + v - o‖ ≤ _ from
    (dist_eq_norm _ _).symm.trans_le hit)
  rw [e,dist_eq_norm,←map_sub,show blown S W u y - (o-z) =
    (blown S W u y + v - o) - (v-z) by abel,map_sub,add_mul]
  exact (norm_sub_le ..).trans (add_le_add a small)

end CutOverlaps.History.Junction.Flight.Arc
end

/-! The first cut is visible from a second row. Any hit observed in
that row puts its base point close to the corresponding center. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction.Flight.Arc
open Similarities Clock Forecast Mesh Report Metric

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W J : Submodule ℝ E} {z v o : E} {x y : Path A}
variable {a b c u h t κ θ φ γ δ η ε B R C L : ℝ} {i m n : ℕ}
variable {F G H D : Set (Path A)} {U V : Set E} {k : Index E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
variable {K : Set (Submodule ℝ E)} {T : Trial A} {ν : Measure (Path A)}

variable {ξ M N : ℝ} {q : Ladder (front S) a}

variable {Λ : Finset (Index E)} {vᵢ : Fin m → E}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem two_local (bd : ∀ x, ‖S.Y x‖ ≤ B)
    (enough : u+h ≤ front S n x) (e : chunk n y = chunk n x)
    (W : Submodule ℝ E) :
    dist (blown S W u x) (blown S W u y) ≤ 2*B * Real.exp (-h) := by
  have h₁ := around_pivot bd _ _ enough W
  have h₂ := around_pivot bd n y (u := u+h) (by unfold front; rw [e]; exact enough) W
  rw [e] at h₂
  rw [blown,blown,scale_dist]
  apply (mul_le_mul_of_nonneg_left ((dist_triangle_right _ _ _).trans (add_le_add h₁ h₂))
    (Real.exp_pos _).le).trans_eq
  rw [←two_mul,←mul_assoc (2:ℝ),mul_left_comm,←Real.exp_add,
    show u + -(u+h) = -h by ring]

omit [BorelSpace E] in
theorem reaches_first (bd : ∀ x, ‖S.Y x‖ ≤ B) (s : Zoom E b h) (pc : 1 ≤ C)
    (first : First p S W q u h (2*B+(R+(C+1))) κ t G)
    (agree : atCut ((pass q (u+h) 0).N x) y = atCut ((pass q (u+h) 0).N x) x)
    (hy : y ∈ G) (small : ‖v-z‖ ≤ R * Real.exp (-h))
    (hit : dist (blown S W u y + v) (center b k) ≤ (C+1)*Real.exp (-(2*h))) :
    x ∈ near S W u b h (2*B+(R+(C+1))) G z k := by
  refine ⟨first.seen _ _ agree hy,?_⟩
  apply (dist_triangle _ (blown S W u y+z) _).trans
  rw [dist_add_right,add_mul]
  refine add_le_add (two_local bd (pass_lower q _ _ x)
    ((Clock.equals _ _ _).mp agree).2 _) ?_
  apply (dist_triangle _ (blown S W u y+v) _).trans
  rw [dist_add_left,dist_comm z,dist_eq_norm v z,add_mul]
  exact add_le_add small (hit.trans
    (mul_le_mul_of_nonneg_left s.shrinks.1 (by linarith only [pc])))

end CutOverlaps.History.Junction.Flight.Arc
end
