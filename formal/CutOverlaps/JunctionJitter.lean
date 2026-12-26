import CutOverlaps.JunctionMovement

/-! A point can lie near a given coordinate face for at most
one of the translations. Away from every face its cell is stable. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Flight

open Mesh Module
variable {q i j M : ℕ} {k l : Fin q} {u t a : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v y z : E}

def jitter (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (k : Fin q) (u : ℝ) : E :=
  (frame E).symm (fun _ => Real.exp (-u) * (k.val / (q:ℝ)))

def face (t : ℝ) (d : Axis E) (q : ℕ) (v : E) : Prop :=
  ∃ n : ℤ, |Real.exp t * frame E v d - n| ≤ margin q

def border (q : ℕ) (t : ℝ) (v : E) : Prop := ∃ d, face t d q v

theorem seen_face (h : Period q a) {d : Axis E}
    (e : face (u+i*a) d q (v + jitter E k u)) :
    ∃ n : ℤ, |(Real.exp (u+i*a) * frame E v d) + k.val/(q:ℝ) - n| ≤ margin q := by
  have pq : 0 < (q:ℝ) := by exact_mod_cast k.pos
  obtain ⟨m,p⟩ := h.at_step i
  obtain ⟨n,z⟩ := e
  rw [map_add,Pi.add_apply,jitter,ContinuousLinearEquiv.apply_symm_apply,mul_add,
    ←mul_assoc (Real.exp _) (Real.exp _),←Real.exp_add,
    show u+i*a + -u = i*a by ring,p] at z
  refine ⟨n - (m:ℤ)*k.val,?_⟩
  push_cast
  rw [show (1+q*(m:ℝ))*((k.val:ℝ)/q) = k.val/(q:ℝ) + m*k.val by field_simp] at z
  rwa [show ∀ x y z r : ℝ, x+(y+z)-r = x+y-(r-z) by intros; ring] at z

theorem key_stable (h : ¬border q t y)
    (e : Mesh.width E * dist y z ≤ margin q * Real.exp (-t)) : key t z = key t y := by
  funext d
  let a := Real.exp t * frame E y d
  let b := Real.exp t * frame E z d
  have r : |a - b| ≤ margin q := by
    unfold a b
    rw [←mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
    have l : |frame E y d - frame E z d| ≤ Mesh.width E * dist y z := by
      rw [←Real.norm_eq_abs,←Pi.sub_apply,←map_sub,dist_eq_norm]
      apply (norm_le_pi_norm _ _).trans
      exact ((frame E).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by unfold Mesh.width; linarith [norm_nonneg (frame E).symm.toContinuousLinearMap]) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (l.trans e) (Real.exp_pos t).le).trans_eq ?_
    rw [mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have m (n : ℤ) : margin q < |a - n| := lt_of_not_ge fun x => h ⟨d,n,x⟩
  have l := m ⌊a⌋
  have u := m (⌊a⌋+1)
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))] at l
  rw [Int.cast_add,Int.cast_one,abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one a))] at u
  rw [abs_le] at r
  exact Int.floor_eq_iff.mpr ⟨by change (⌊a⌋:ℝ) ≤ b; linarith,
    by change b < (⌊a⌋:ℝ)+1; linarith⟩

end Flight

end CutOverlaps.History.Junction
end

/-! For any input law the price of all the boundary strips
summed over the shifts is bounded by the ambient dimension. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Flight

open Mesh Module
variable {q i j M : ℕ} {k l : Fin q} {u t a : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {v y z : E}

theorem boundary_card (h : Period q a) (v : E) (u : ℝ) (i : ℕ)
    {s : Finset (Fin q)} (l : ∀ j ∈ s, border q (u+i*a) (v + jitter E j u)) :
    s.card ≤ Module.finrank ℝ E := by
  choose f p using fun j : s => l j j.property
  have inj : Function.Injective f := by
    intro k j e
    refine Subtype.ext ?_
    have x := p k
    rw [e] at x
    exact separated (seen_face h x) (seen_face h (p j))
  simpa only [Axis,Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f inj

variable [MeasurableSpace E] [BorelSpace E]

theorem border_m (q : ℕ) (t : ℝ) : MeasurableSet {v : E | border q t v} := by
  simp only [border,face,setOf_exists]
  apply MeasurableSet.iUnion
  intro d
  apply MeasurableSet.iUnion
  intro n
  exact measurableSet_le
    (continuous_abs.measurable.comp (measurable_const.mul ((measurable_pi_apply d).comp (frame E).continuous.measurable)
      |>.sub_const _)) measurable_const

theorem shift_exists {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → E} (m : Measurable F)
    {ε : ℝ} (big : Module.finrank ℝ E < (q:ℝ) * ε)
    (h : Period q a) (u : ℝ) (i : ℕ) :
    ∃ j : Fin q, μ.real {x | border q (u+i*a) (F x + jitter E j u)} ≤ ε := by
  let T := fun j : Fin q => {x | border q (u+i*a) (F x + jitter E j u)}
  have c (j : Fin q) : MeasurableSet (T j) := m.add_const _ (border_m _ _)
  have b := count_cost (μ := μ) (F := T) Finset.univ (fun j _ => c j)
    (integrable_const (Module.finrank ℝ E : ℝ)) (fun x => Nat.cast_le.mpr
      (boundary_card h (F x) u i (fun j hj => (Finset.mem_filter.mp hj).2)))
  rw [integral_const,probReal_univ,one_smul] at b
  by_contra! e
  have q := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (e j).le)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  exact not_lt.mpr (q.trans b) big

end Flight

end CutOverlaps.History.Junction
end

/-! Recover a suffix word in its original order and express the
forecasting row on explicit point observations. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

def pastWord (n : ℕ) (x : Path A) := chunk n (shift (-(n:ℤ)) x)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem same_pastWord (n : ℕ) (h : past x = past y) : pastWord n x = pastWord n y :=
  ((Clock.equals n _ _).mp (by simp only [Clock.atCut,ahead,h])).2

def sent (S : Similarities A E) (W : Submodule ℝ E) (v : List A) (x : Path A) :=
  proj W (points S.f v (S.Y x))

def tag (S : Similarities A E) (W : Submodule ℝ E) (v : List A)
    (r : E) (t : ℝ) (x : Path A) := key t (sent S W v x + r)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem sent_m (S : Similarities A E) (W : Submodule ℝ E) (v : List A) :
    Measurable (sent S W v) :=
  (proj W).continuous.measurable.comp ((S.word_map_m v).comp S.measurable)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem tag_m (S : Similarities A E) (W : Submodule ℝ E) (v : List A)
    (r : E) (t : ℝ) : Measurable (tag S W v r t) :=
  (Mesh.key_m _).comp ((sent_m S W v).add_const _)

theorem sent_eq (S : Similarities A E) (W : Submodule ℝ E) (v : E)
    (n : ℕ) (t : ℝ) (r : Regular p (past x)) :
    (watch S W v t) ∘ shift (-(n:ℤ)) =ᵐ[p.fresh (past x)]
      tag S W (pastWord n x) v t := by
  filter_upwards [r.here] with y hy
  change key t (proj W (S.Y (shift (-(n:ℤ)) y)) + v) = _
  rw [S.code.iterate _ n,ahead,tag,sent,←same_pastWord n hy]
  rfl

theorem tag_law (S : Similarities A E) (W : Submodule ℝ E) (v : E)
    (n : ℕ) (t : ℝ) (r : Regular p (past x)) :
    MeasurePreserving (watch S W v t) (reverseRow p n x)
      ((p.fresh (past x)).map (tag S W (pastWord n x) v t)) := by
  have m : Measurable (watch S W v t) := (Mesh.key_m _).comp ((S.project_m W).add_const v)
  refine ⟨m,?_⟩
  rw [reverseRow,Measure.map_map m (measurable_shift _)]
  exact Measure.map_congr (sent_eq S W v n t r)

end Flight

end CutOverlaps.History.Junction
end

/-! Transfer real event probabilities and bounded tests through the recentered row. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

theorem tag_event (S : Similarities A E) (W : Submodule ℝ E) (v : E)
    (n : ℕ) (t : ℝ) (r : Regular p (past x)) (U : Set (Index E)) :
    (reverseRow p n x).real (watch S W v t ⁻¹' U) =
      (p.fresh (past x)).real (tag S W (pastWord n x) v t ⁻¹' U) := by
  have m := (Set.to_countable U).measurableSet
  rw [(tag_law S W v n t r).measureReal_preimage m.nullMeasurableSet,
    measureReal_def,Measure.map_apply (tag_m _ _ _ _ _) m]
  rfl

theorem tag_integral (S : Similarities A E) (W : Submodule ℝ E) (v : E)
    (n : ℕ) (t : ℝ) (r : Regular p (past x)) (g : Index E → ℝ) :
    (∫ a, g (watch S W v t a) ∂reverseRow p n x) =
      ∫ a, g (tag S W (pastWord n x) v t a) ∂p.fresh (past x) := by
  have h := tag_law S W v n t r
  have m := measurable_of_countable g
  rw [←integral_map h.measurable.aemeasurable m.aestronglyMeasurable,h.map_eq,
    integral_map (tag_m _ _ _ _ _).aemeasurable m.aestronglyMeasurable]

end Flight

end CutOverlaps.History.Junction
end

/-! Geometric input to the two-scale test. Distances across two words are
approximated by a single translation, measured in the source scale of the first word. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

structure Moved (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (u B t c C α : ℝ) (v₁ v₂ : List A) (z : E) : Prop where
  length : spanCost S v₁ ∈ Icc u (u+B)
  axis : ∃ J ∈ S.Lines p W, proj J z = 0
  size : ‖z‖ ∈ Icc (c * Real.exp (-t)) (C * Real.exp (-t))
  error : ∀ x y, |dist (sent S W v₁ x) (sent S W v₂ y) -
    Trip.factor S.ρ v₁ * dist (S.project W y + z) (S.project W x)| ≤
      Trip.factor S.ρ v₁ * (α * Real.exp (-t))

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem contract (S : Similarities A E) (W : Submodule ℝ E) (x y : Path A) :
    dist (S.project W x) (S.project W y) ≤ dist (S.Y x) (S.Y y) := by
  rw [project,project,dist_eq_norm,←map_sub,dist_eq_norm]
  exact projection_bound W _

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem Moved.near (h : Moved S p W u B t c C α v₁ v₂ z)
    (r : dist (S.Y x) (S.Y y) ≤ α * Real.exp (-t)) :
    dist (sent S W v₁ x) (sent S W v₂ y) ≤
      Real.exp (-u) * ((C+2*α) * Real.exp (-t)) := by
  have a : dist (S.project W y + z) (S.project W x) ≤
      C * Real.exp (-t) + α * Real.exp (-t) := by
    apply (dist_triangle _ (S.project W y) _).trans
    rw [add_comm (S.project W y),dist_add_self_left,dist_comm]
    exact add_le_add h.size.2 ((contract S W _ _).trans r)
  have d := sub_le_iff_le_add.mp (abs_le.mp (h.error x y)).2
  rw [add_comm,←mul_add] at d
  refine d.trans (mul_le_mul ?_ ?_ (by have := r.trans' dist_nonneg; positivity) (Real.exp_pos _).le)
  · rw [←exp_cost]
    exact Real.exp_le_exp.mpr (neg_le_neg h.length.1)
  linarith only [a]

end Flight

end CutOverlaps.History.Junction
end

/-! A coarse cell agrees off the boundary. Agreement at the fine
scale forces a translation up to a small fraction of its expected size. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem Moved.coarse (h : Moved S p W u B (i*l+β) c C α v₁ v₂ z)
    (co : Mesh.width E * (C+2*α) * Real.exp (-β) ≤ margin q)
    (r : dist (S.Y x) (S.Y y) ≤ α * Real.exp (-(i*l+β)))
    (a : ¬border q (u+i*l) (sent S W v₁ x + v)) :
    tag S W v₂ v (u+i*l) y = tag S W v₁ v (u+i*l) x := by
  apply key_stable a
  rw [dist_add_right]
  refine (mul_le_mul_of_nonneg_left (h.near r) (width_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right co (Real.exp_pos _).le)
  rw [neg_add,neg_add,Real.exp_add,Real.exp_add]
  exact le_of_eq (by ring)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem tag_close
    (eq : tag S W v₁ v t x = tag S W v₂ v t y) :
    dist (sent S W v₁ x) (sent S W v₂ y) ≤ 2 * Mesh.width E * Real.exp (-t) := by
  rw [←dist_add_right (sent S W v₁ x) (sent S W v₂ y) v]
  have e := close t (sent S W v₁ x + v)
  rw [show key t (sent S W v₁ x + v) = key t (sent S W v₂ y + v) from eq] at e
  rw [two_mul,add_mul]
  exact (dist_triangle_right _ _ _).trans (add_le_add e (close _ _))

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [BorelSpace E] in
theorem Moved.fine (h : Moved S p W u B (i*l+β) c C α v₁ v₂ z)
    (fine : 2 * Mesh.width E * Real.exp (B+β-l) ≤ α)
    (eq : tag S W v₁ v (u+((i+1:ℕ):ℝ)*l) x = tag S W v₂ v (u+((i+1:ℕ):ℝ)*l) y) :
    dist (S.project W y + z) (S.project W x) ≤ 2 * α * Real.exp (-(i*l+β)) := by
  have e : dist (sent S W v₁ x) (sent S W v₂ y) ≤
      Trip.factor S.ρ v₁ * (α * Real.exp (-(i*l+β))) := by
    refine (tag_close eq).trans ?_
    have c := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right fine (Real.exp_pos (-(i*l+β))).le)
      (Trip.factor_pos S.pos v₁).le
    refine le_trans ?_ c
    rw [←exp_cost]
    refine le_trans (b := 2 * Mesh.width E *
      Real.exp (-spanCost S v₁+(B+β-l)+ -(i*l+β))) ?_ ?_
    rotate_left
    · rw [Real.exp_add,Real.exp_add]; exact le_of_eq (by ring)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (width_pos _).le)
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [h.length.2]
  apply (mul_le_mul_iff_right₀ (Trip.factor_pos S.pos v₁)).mp
  linarith only [e,(abs_le.mp (h.error x y)).1]

end Flight

end CutOverlaps.History.Junction
end

/-! Discard a small exceptional event on the source of a row comparison. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

omit [FiniteDimensional ℝ E] [BorelSpace E] [Countable A] [MeasurableSingletonClass A]
    [Nonempty A] in
theorem CloseRows.except {μ ν : Measure (Path A)} [IsProbabilityMeasure μ]
    (h : CloseRows S μ ν σ α) {U : Set (Path A)} (m : MeasurableSet U)
    (small : μ.real U ≤ α)
    {f g : Path A → ℝ} (mf : Measurable f) (mg : Measurable g)
    (bf : ∀ x, f x ∈ Icc (0:ℝ) 1) (bg : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (le : ∀ x ∉ U, ∀ y, dist (S.Y x) (S.Y y) ≤ σ → f x ≤ g y) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂ν) + 2 * α := by
  have o := h (Uᶜ.indicator f) g (mf.indicator m.compl) mg (fun x => by
    by_cases a : x ∈ Uᶜ
    · rw [Set.indicator_of_mem a]; exact bf _
    simp [a]) bg (fun x y e => by
      by_cases a : x ∈ Uᶜ
      · rw [Set.indicator_of_mem a]; exact le _ a _ e
      rw [Set.indicator_of_notMem a]
      exact (bg _).1)
  rw [integral_indicator m.compl] at o
  have i : Integrable f μ := (integrable_const (1:ℝ)).mono_nonneg mf.aestronglyMeasurable
    (ae_of_all _ fun _ => (bf _).1) (ae_of_all _ fun _ => (bf _).2)
  have l := integral_mono (μ := μ.restrict U) i.integrableOn (integrable_const (1:ℝ))
    (fun x => (bf x).2)
  rw [setIntegral_const,smul_eq_mul,mul_one] at l
  linarith only [o,integral_add_compl m i,l,small]

end Flight

end CutOverlaps.History.Junction
end

/-! The selected coarse shift compares all bounded tests of the two terminal rows. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

theorem Moved.similar (h : Moved S p W u B (i*l+β) c C α (pastWord n x) (pastWord n y) z)
    (rx : Regular p (past x)) (ry : Regular p (past y))
    (rows : CloseRows S (p.fresh (past x)) (p.fresh (past y)) σ α)
    (sig : σ ≤ α * Real.exp (-(i*l+β)))
    (co : Mesh.width E * (C+2*α) * Real.exp (-β) ≤ margin q)
    (big : Module.finrank ℝ E < (q:ℝ) * α) (step : Period q l) :
    ∃ j : Fin q, Similar (reverseRow p n x) (reverseRow p n y)
      (observeAt S W (jitter E j u) u l i) (2*α) := by
  obtain ⟨j,cheap⟩ := shift_exists (μ := p.fresh (past x))
    (sent_m S W (pastWord n x)) big step u i
  refine ⟨j,fun f bf => ?_⟩
  unfold observeAt
  rw [tag_integral _ _ _ _ _ rx,tag_integral _ _ _ _ _ ry]
  refine rows.except (((sent_m S W (pastWord n x)).add_const _)
    (border_m _ _)) cheap ((measurable_of_countable f).comp (tag_m ..))
    ((measurable_of_countable f).comp (tag_m ..)) (fun _ => bf _) (fun _ => bf _) ?_
  intro a ha b ab
  rw [h.coarse co (ab.trans sig) ha]

end Flight

end CutOverlaps.History.Junction
end

/-! A fine event on the partner row can be sent back to a translated
event on the initial row, losing one row tolerance. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

theorem Moved.events (h : Moved S p W u B (i*l+β) c C α v₁ v₂ z)
    (rows : CloseRows S (p.fresh (past y)) (p.fresh (past x)) σ α)
    (sig : σ ≤ α * Real.exp (-(i*l+β)))
    (fine : 2 * Mesh.width E * Real.exp (B+β-l) ≤ α)
    (cost : 3 * α ≤ δ) (v : E)
    {G H : Set (Path A)} (m : MeasurableSet H)
    (a : ∀ r ∈ G, ∀ s, dist (S.project W s + z) (S.project W r) ≤
      δ * Real.exp (-(i*l+β)) → s ∈ H) :
    (p.fresh (past y)).real (tag S W v₂ v (u+((i+1:ℕ):ℝ)*l) ⁻¹'
      (tag S W v₁ v (u+((i+1:ℕ):ℝ)*l) '' G)) ≤
        (p.fresh (past x)).real H + α := by
  apply rows.events ((tag_m ..) (Set.to_countable _).measurableSet) m
  rintro b ⟨r,hr,e⟩ s bs
  apply a _ hr
  apply (dist_triangle _ (S.project W b + z) _).trans
  rw [dist_add_right,dist_comm (S.project W s)]
  refine (add_le_add ((contract _ _ _ _).trans (bs.trans sig)) (h.fine fine e)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right cost (Real.exp_pos (-(i*l+β))).le]

end Flight

end CutOverlaps.History.Junction
end

/-! At a common admissible forecast window, a geometric movement
forces approximate translation invariance of one conditional law. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

def grid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℕ) (u : ℝ) :=
  range (fun j : Fin q => jitter E j u)

theorem Moved.travel (h : Moved S p W u B (i*l+β) c C α (pastWord n x) (pastWord n y) z)
    (rx : Regular p (past x)) (ry : Regular p (past y))
    (hx : Applies p S W (grid E q u) u B l α i x)
    (hy : Applies p S W (grid E q u) u B l α i y)
    (len : rear S n y ∈ Icc u (u+B))
    (xy : CloseRows S (p.fresh (past x)) (p.fresh (past y)) σ α)
    (yx : CloseRows S (p.fresh (past y)) (p.fresh (past x)) σ α)
    (sig : σ ≤ α * Real.exp (-(i*l+β)))
    (co : Mesh.width E * (C+2*α) * Real.exp (-β) ≤ margin q)
    (fine : 2 * Mesh.width E * Real.exp (B+β-l) ≤ α)
    (big : Module.finrank ℝ E < (q:ℝ) * α) (step : Period q l)
    (cost : 7 * α ≤ δ) (pa : 0 < α) :
    Travels S (p.fresh (past x)) W z (i*l+β) δ := by
  obtain ⟨j,near⟩ := h.similar rx ry xy sig co big step
  let v := jitter E j u
  have mem : v ∈ grid E q u := ⟨j,rfl⟩
  have left := hx n h.length v mem
  have right := hy n len v mem
  intro G H _ m a
  let b := u+((i+1:ℕ):ℝ)*l
  let T := tag S W (pastWord n x) v b
  have e := Forecast.compare left right near (T '' G)
  unfold observeAt at e
  rw [tag_event _ _ _ _ _ rx,tag_event _ _ _ _ _ ry] at e
  have l := measureReal_mono (μ := p.fresh (past x)) (subset_preimage_image T G)
  have r := h.events yx sig fine (by linarith only [cost,pa]) v m a
  linarith only [l,e,r,cost]

end Flight

end CutOverlaps.History.Junction
end

/-! Choose an offset and an integral zoom factor with the required residue. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

open Similarities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {S : Similarities A E}

variable [FiniteDimensional ℝ E] [BorelSpace E]

variable {ε : ℝ}
open Clock

open Forecast Mesh Report
variable {W J : Submodule ℝ E} {v : E} {C B R D κ : ℝ}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable {δ l : ℝ} {M : ℕ}

variable {q : ℕ} {σ η β c α : ℝ} {v₁ v₂ : List A} {z : E}
open Metric

theorem parameters (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (B C T : ℝ) (pa : 0 < α) :
    ∃ (q M : ℕ) (β l : ℝ), 0 ≤ β ∧ T ≤ β ∧ 0 < l ∧ Real.exp l = M ∧ Period q l ∧
      Module.finrank ℝ E < (q:ℝ) * α ∧
      Mesh.width E * (C+2*α) * Real.exp (-β) ≤ margin q ∧
      2 * Mesh.width E * Real.exp (B+β-l) ≤ α := by
  obtain ⟨q,r⟩ := exists_nat_gt ((Module.finrank ℝ E : ℝ) / α)
  have pq : 0 < (q:ℝ) := lt_of_le_of_lt (by positivity) r
  have pm : 0 < margin q := by unfold margin; positivity
  have f := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
    (Mesh.width E * (C+2*α))
  rw [mul_zero] at f
  obtain ⟨β,w,h⟩ := ((f.eventually_lt_const pm).and (eventually_ge_atTop (max 0 T))).exists
  obtain ⟨m,z⟩ := exists_nat_gt ((2 * Mesh.width E * Real.exp (B+β) / α) / q)
  have M := (div_lt_iff₀ pq).mp z
  have pw := width_pos E
  have one : (1:ℝ) < 1+q*(m:ℝ) := by
    have l : 0 < (m:ℝ)*q := lt_of_le_of_lt (by positivity) M
    linarith only [l]
  have pos := zero_lt_one.trans one
  refine ⟨q,1+q*m,β,Real.log (1+q*(m:ℝ)),(max_le_iff.mp h).1,(max_le_iff.mp h).2,
    Real.log_pos one,?_,⟨m,Real.exp_log pos⟩,(div_lt_iff₀ pa).mp r,w.le,?_⟩
  · rw [Real.exp_log pos]
    push_cast
    rfl
  rw [Real.exp_sub,Real.exp_log pos,←mul_div_assoc,div_le_iff₀ pos,mul_comm α]
  exact le_trans ((div_lt_iff₀ pa).mp M).le
    (mul_le_mul_of_nonneg_right (by linarith) pa.le)

end Flight

end CutOverlaps.History.Junction
end
