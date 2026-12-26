import CutOverlaps.JunctionProjection
import CutOverlaps.SharedReading

/-! Simultaneously sharpen both coordinate families, at a price
linear in the starting precision. The first refinement still uses
only the word, even on a space carrying other randomness. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {U V R : Cells Ω} {P ε : ℝ} {offset : ℕ}

variable {w : Ω → Word A n}

theorem label_read {m : Measurable w} {l : (Set.range w).Finite}
    (r : U.refines (labels m l id)) {I : Type*} (f : Word A n → I) :
    U.refines (labels m l f) :=
  fun x y hy => (labels_at m l f x y).mpr (congrArg f ((labels_at m l id x y).mp (r x hy)))

omit [BorelSpace E] in
theorem moving_known {m : Measurable w} {l : (Set.range w).Finite}
    (r : U.refines (labels m l id)) (j : K × Option K) : U.Known (moving S p W e o F w j) := by
  intro x y hy
  have e : w y = w x := r x hy
  rw [moving,moving,e]

variable [Nonempty A]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem fixed_known {m : Measurable w} {l : (Set.range w).Finite}
    (r : U.refines (labels m l id)) (j : K) : U.Known (fixed S e o F w j) := by
  intro x y hy
  have e : w y = w x := r x hy
  rw [fixed,fixed,e]

omit [BorelSpace E] in
theorem sharpen (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : Measurable w} {l : (Set.range w).Finite} (r : U.refines (labels m l id))
    (prev : U.refines V) (grid : V.refines (labels m l (natural S W)))
    (sub : ArcTest.chart e W ≤ F) (p : Law A) (o : E) (offset : ℕ) :
    ∃ R, U.refines R ∧ R.refines V ∧
      MetricCode.Mesh.fine (moving S p W e o F w) R offset ∧
      MetricCode.Mesh.fine (fixed S e o F w) R offset ∧
      entropy μ univ R V ≤ ((reserve o + offset:ℕ):ℝ) * Record.multiplier K := by
  have y : Record.radius (moving S p W e o F w) V (reserve o) :=
    fun x z hz => (boxes sub p o ((labels_at m l _ x z).mp (grid x hz))).1
  obtain ⟨M,read,inner,my,price⟩ := Record.sharpen μ measureReal_le_one
    (moving_known r) prev y offset
  have x : Record.radius (fixed S e o F w) M (reserve o) :=
    fun x z hz => (boxes sub p o ((labels_at m l _ x z).mp (grid x (inner x hz)))).2
  obtain ⟨Q,word,nest,mx,fee⟩ := Record.sharpen μ measureReal_le_one
    (fixed_known r) read x offset
  refine ⟨Q,word,nest.trans inner,my.mono nest,mx,?_⟩
  have a := slice_chain μ MeasurableSet.univ M Q V
  rw [Cells.pair_comm M Q,absorbed nest,Cells.pair_comm V M,absorbed inner] at a
  rw [a,Record.multiplier,mul_add]
  exact add_le_add price fee

end CutOverlaps.History.Junction.Ledger
end

/-! Each observed column splits into moving and fixed coordinates.
This comparison also works at exact equality, by taking r = 0. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

variable {j : ℕ} {q r : ℝ}

variable [Nonempty A] [FiniteDimensional ℝ E] {w : Ω → Word A n} {x y : Ω}

theorem recombine (F : Plane K) (u v : Space K) (i : K) (pq : 0 ≤ q)
    (a : q * |Orbit.active F u i - Orbit.active F v i| ≤ r)
    (b : q * |perpendicular F u i - perpendicular F v i| ≤ r) :
    q * |u i - v i| ≤ r+r := by
  have t : u i - v i = (Orbit.active F u i - Orbit.active F v i) +
      (perpendicular F u i - perpendicular F v i) := by
    change u i - v i = (u i - perpendicular F u i - (v i - perpendicular F v i)) + _
    ring
  rw [t]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) pq).trans ?_
  rw [mul_add]
  exact add_le_add a b

theorem column_bound (sub : ArcTest.chart e W ≤ F)
    (same : Trip.factor S.ρ (List.ofFn (w x)) = Trip.factor S.ρ (List.ofFn (w y)))
    (act : ∀ z : E, perpendicular F (e (Flight.action S p W (List.ofFn (w x)) z)) =
      perpendicular F (e (Flight.action S p W (List.ofFn (w y)) z)))
    (pq : 0 ≤ q) (pr : 0 ≤ r)
    (my : ∀ i, q * |moving S p W e o F w i x - moving S p W e o F w i y| ≤ r)
    (mx : ∀ i, q * |fixed S e o F w i x - fixed S e o F w i y| ≤ r) (k : Option K) :
    q * ‖column S p W e o (List.ofFn (w x)) k - column S p W e o (List.ofFn (w y)) k‖ ≤
      Fintype.card K * (r+r) := by
  apply norm_of_coefficients _ pq
  intro i
  refine recombine F _ _ i pq (my (i,k)) ?_
  cases k with
  | none =>
    have m := mx i
    rwa [fixed_diff sub same] at m
  | some k =>
    rw [column,column,act,sub_self,abs_zero,mul_zero]
    exact pr

end CutOverlaps.History.Junction.Ledger
end

/-! The initial history includes a color, complete block summaries
with censored subwords and the natural label. The block and natural
terms are charged under the original law. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {U V R : Cells Ω} {P ε : ℝ} {offset : ℕ}

variable {w : Ω → Word A (t*a)} {D : Finset (Word A a)}

def root (m : Measurable w) (l : (Set.range w).Finite)
    (S : Similarities A E) (W : Submodule ℝ E) (e : E ≃ₗᵢ[ℝ] Space K)
    (D : Finset (Word A a)) (color : Word A (t*a) → Fin L) :=
  ((labels m l (natural S W)).pair (labels m l (summary (Contact.marker S e) D))).pair
    (labels m l color)

theorem weighted_upper {x y : ℝ} (le : P ≤ 1) (pos : 0 ≤ x) (h : x ≤ y) : P*x ≤ y :=
  (mul_le_of_le_one_left pos le).trans h

theorem root_cost (c : Report.FiniteCost p.μ (letter A))
    (m : Measurable w) (l : (Set.range w).Finite) (pos : 0 < P)
    (h : (ENNReal.ofReal P • μ).map w ≤ source p (t*a))
    (cheap : unit_cost p (Contact.marker S e) D ≤ ε * a)
    (W : Submodule ℝ E) (color : Word A (t*a) → Fin L) :
    P * entropy μ univ (root m l S W e D color) (blank Ω) ≤
      Report.H p.μ (S.label W (t*a)) + ε * ((t*a:ℕ):ℝ) + Real.log L / Real.log 2 := by
  have b := natural_price c m l pos h S W
  have s := root_small c m l pos h cheap
  have d := weighted_upper (probability_le m h)
    (entropy_nonneg μ MeasurableSet.univ _ _) (color_price μ m l color)
  unfold root
  refine (mul_le_mul_of_nonneg_left (Shared.pair μ _ _ _) pos.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ d
  refine (mul_le_mul_of_nonneg_left (Shared.pair μ _ _ _) pos.le).trans ?_
  rw [mul_add]
  exact add_le_add b s

variable [Nonempty A]

theorem prepare (c : Report.FiniteCost p.μ (letter A))
    (m : Measurable w) (l : (Set.range w).Finite) (pos : 0 < P)
    (h : (ENNReal.ofReal P • μ).map w ≤ source p (t*a))
    (cheap : unit_cost p (Contact.marker S e) D ≤ ε * a)
    (r : U.refines (labels m l id)) (sub : ArcTest.chart e W ≤ F)
    (o : E) (offset : ℕ) (color : Word A (t*a) → Fin L) :
    ∃ R, U.refines R ∧ R.refines (labels m l color) ∧
      R.refines (labels m l (summary (Contact.marker S e) D)) ∧
      R.refines (labels m l (natural S W)) ∧
      MetricCode.Mesh.fine (moving S p W e o F w) R offset ∧
      MetricCode.Mesh.fine (fixed S e o F w) R offset ∧
      P * entropy μ univ R (blank Ω) ≤
        Report.H p.μ (S.label W (t*a)) + ε * ((t*a:ℕ):ℝ) + Real.log L / Real.log 2 +
          ((reserve o + offset:ℕ):ℝ) * Record.multiplier K := by
  let V := root m l S W e D color
  have read : U.refines V := ((label_read r _).pair (label_read r _)).pair (label_read r _)
  have grid : V.refines (labels m l (natural S W)) := (fst _ _).trans (fst _ _)
  obtain ⟨R,word,prev,my,mx,bill⟩ := sharpen μ r read grid sub p o offset
  refine ⟨R,word,prev.trans (snd _ _),prev.trans ((fst _ _).trans (snd _ _)),
    prev.trans grid,my,mx,?_⟩
  refine (mul_le_mul_of_nonneg_left (Shared.joint μ R V) pos.le).trans ?_
  rw [mul_add]
  exact add_le_add (root_cost c m l pos h cheap W color)
    (weighted_upper (probability_le m h) (entropy_nonneg μ MeasurableSet.univ _ _) bill)

end CutOverlaps.History.Junction.Ledger
end

/-! The metric used for annular covers is controlled by the
joint mesh. The comparison constant depends only on dimension. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

variable {j : ℕ} {q r : ℝ}

variable [Nonempty A] [FiniteDimensional ℝ E] {w : Ω → Word A n} {x y : Ω}

def stretch (K : Type*) [Fintype K] :=
  1 + (Fintype.card K:ℝ) * 2 + Fintype.card K * (Fintype.card K * 2:ℝ)

theorem stretch_one (K : Type*) [Fintype K] : 1 ≤ stretch K :=
  (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem compare_scaled (sub : ArcTest.chart e W ≤ F)
    (same : Trip.factor S.ρ (List.ofFn (w x)) = Trip.factor S.ρ (List.ofFn (w y)))
    (act : ∀ z : E, perpendicular F (e (Flight.action S p W (List.ofFn (w x)) z)) =
      perpendicular F (e (Flight.action S p W (List.ofFn (w y)) z)))
    (pq : 0 ≤ q) (pr : 0 ≤ r)
    (my : ∀ i, q * |moving S p W e o F w i x - moving S p W e o F w i y| ≤ r)
    (mx : ∀ i, q * |fixed S e o F w i x - fixed S e o F w i y| ≤ r) :
    q * Flight.distance S p W o (List.ofFn (w x)) (List.ofFn (w y)) ≤ stretch K * r := by
  have b := column_bound sub same act pq pr my mx
  rw [Flight.distance,mul_max_of_nonneg _ _ pq,stretch]
  apply max_le
  · have a := b none
    rw [column,column,←map_sub,e.norm_map] at a
    refine a.trans ?_
    have c : 0 ≤ (Fintype.card K:ℝ) * (Fintype.card K * 2:ℝ) * r := by positivity
    linarith only [c,pr]
  rw [←Real.norm_of_nonneg pq,←norm_smul]
  refine (basis_control e _ (show 0 ≤ (Fintype.card K:ℝ) * (r+r) by positivity) ?_).trans ?_
  · intro i
    have a := b (some i)
    rw [column,column,←map_sub,e.norm_map] at a
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg pq,
      ContinuousLinearMap.sub_apply]
    exact a
  have c : 0 ≤ (Fintype.card K:ℝ) * 2 * r := by positivity
  linarith only [c,pr]

theorem compare_close (sub : ArcTest.chart e W ≤ F)
    (same : Trip.factor S.ρ (List.ofFn (w x)) = Trip.factor S.ρ (List.ofFn (w y)))
    (act : ∀ z : E, perpendicular F (e (Flight.action S p W (List.ofFn (w x)) z)) =
      perpendicular F (e (Flight.action S p W (List.ofFn (w y)) z)))
    (near : Weave.close (moving S p W e o F w) (fixed S e o F w) j x y) :
    4^j * Flight.distance S p W o (List.ofFn (w x)) (List.ofFn (w y)) ≤ stretch K := by
  exact (compare_scaled sub same act (by positivity : (0:ℝ) ≤ 4^j)
    zero_le_one near.1 near.2).trans_eq (mul_one _)

end CutOverlaps.History.Junction.Ledger
end

/-! Tracking the constants in bits. The only fixed overhead
is the color and a bounded initial radius correction. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {U V R : Cells Ω} {P ε : ℝ} {offset : ℕ}

def constant (K : Type*) [Fintype K] (o : E) (L : ℕ) :=
  Real.log L / Real.log 2 + (reserve o:ℝ) * Record.multiplier K

def coefficient (K : Type*) [Fintype K] := 3 + Record.multiplier K

theorem multiplier_nn (K : Type*) [Fintype K] : 0 ≤ Record.multiplier K :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem coefficient_pos (K : Type*) [Fintype K] : 0 < coefficient K :=
  add_pos_of_pos_of_nonneg (by norm_num) (multiplier_nn K)

omit [BorelSpace E] [MeasurableSpace E] in
theorem final_charge {q r h i : ℝ} (pos : 0 ≤ P) (le : P ≤ 1) (pe : 0 < ε)
    (root : P * r ≤ h + ε*n + Real.log L / Real.log 2 +
      ((reserve o + offset:ℕ):ℝ) * Record.multiplier K)
    (small : (offset:ℝ) ≤ ε * n) (mi : 32 * i ≤ ε*n) (price : q ≤ r + 32*i + ε*n) :
    P * q ≤ h + coefficient K * ε * n + constant K o L := by
  have diff : q - r ≤ ε*n + ε*n := by linarith only [mi, price]
  have pn := mul_le_mul_of_nonneg_left diff pos
  have upper := mul_le_of_le_one_left (show 0 ≤ ε*n + ε*n by positivity) le
  have fit := mul_le_mul_of_nonneg_right small (multiplier_nn K)
  rw [Nat.cast_add,add_mul] at root
  unfold constant coefficient
  linarith only [pn,upper,fit,root]

theorem charge_rate {f h q r e c T ζ : ℝ} (hn : 0 < n) (nn : 0 ≤ T)
    (hold : 1-ζ ≤ P)
    (restore : f / n ≤ P*q / n + (1-P)*T + e)
    (bill : P*q ≤ h + r*n + c) :
    f / n ≤ h / n + r + c / n + ζ*T + e := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have a := div_le_div_of_nonneg_right bill hn'.le
  rw [add_div,add_div,mul_div_cancel_right₀ _ hn'.ne'] at a
  exact restore.trans (add_le_add (add_le_add a
    (mul_le_mul_of_nonneg_right (by linarith only [hold]) nn)) le_rfl)

end CutOverlaps.History.Junction.Ledger
end

/-! A pair crossing the next mesh threshold belongs to one
of the annuli in the backward covering theorem. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

variable {j : ℕ} {q r : ℝ}

variable [Nonempty A] [FiniteDimensional ℝ E] {w : Ω → Word A n} {x y : Ω}

omit [Nonempty A] in
theorem column_gap (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (u v : List A) (i : Option K) :
    dist (column S p W e o u i) (column S p W e o v i) ≤ Flight.distance S p W o u v := by
  cases i with
  | none =>
    rw [column,column,e.isometry.dist_eq,dist_eq_norm,Flight.distance]
    exact le_max_left _ _
  | some i =>
    rw [column,column,e.isometry.dist_eq,dist_eq_norm,←ContinuousLinearMap.sub_apply,Flight.distance]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [e.symm.norm_map,basis_size,mul_one]
    exact le_max_right _ _

theorem near_of_small (sub : ArcTest.chart e W ≤ F)
    (same : Trip.factor S.ρ (List.ofFn (w x)) = Trip.factor S.ρ (List.ofFn (w y)))
    (small : 4^j * (2 * Flight.distance S p W o (List.ofFn (w x)) (List.ofFn (w y))) ≤ 1) :
    Weave.close (moving S p W e o F w) (fixed S e o F w) j x y := by
  constructor
  · intro i
    refine le_trans ?_ small
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (active_distance F _ _ _).trans (mul_le_mul_of_nonneg_left
      (column_gap S p W e o _ _ i.2) (by positivity))
  intro i
  rw [fixed_diff sub same]
  refine le_trans ?_ small
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Record.bounded F _ _ _).trans ?_
  have a := column_gap S p W e o (List.ofFn (w x)) (List.ofFn (w y)) none
  rw [column,column] at a
  exact a.trans (le_mul_of_one_le_left (dist_nonneg.trans a) (by norm_num))

theorem level_inverse (j : ℕ) : Real.exp (-Flight.level j) = ((4:ℝ)^j)⁻¹ := by
  rw [Flight.level,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 4)]

theorem band_of_close (sub : ArcTest.chart e W ≤ F)
    (same : Trip.factor S.ρ (List.ofFn (w x)) = Trip.factor S.ρ (List.ofFn (w y)))
    (act : ∀ z : E, perpendicular F (e (Flight.action S p W (List.ofFn (w x)) z)) =
      perpendicular F (e (Flight.action S p W (List.ofFn (w y)) z)))
    (near : Weave.close (moving S p W e o F w) (fixed S e o F w) j x y)
    (fail : ¬ Weave.close (moving S p W e o F w) (fixed S e o F w) (j+1) x y) :
    Flight.band S p W o (1/8) (stretch K) j (w x) (w y) := by
  refine ⟨same,?_⟩
  rw [level_inverse,Set.mem_Icc]
  have pos : 0 < (4:ℝ)^j := by positivity
  constructor
  · rw [←div_eq_mul_inv,div_le_iff₀ pos,mul_comm]
    by_contra! h
    apply fail
    apply near_of_small sub same
    rw [pow_succ]
    linarith only [h]
  rw [←div_eq_mul_inv,le_div_iff₀ pos,mul_comm]
  exact compare_close sub same act near

end CutOverlaps.History.Junction.Ledger
end

/-! Exact equality of both coordinate families decodes the genuine
affine product on the carrier, modulo W. The chosen representative
is the one used in the definition of the entropy speed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

variable {j : ℕ} {q r : ℝ}

variable [Nonempty A] [FiniteDimensional ℝ E] {w : Ω → Word A n} {x y : Ω}

def observed (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (v : Word A n) :=
  S.select (S.carrier p) W (List.ofFn v)

omit [Nonempty A] [FiniteDimensional ℝ E] in
theorem observed_report [Countable A] [MeasurableSingletonClass A]
    (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (n : ℕ) :
    (Scheme.raw A n).post (observed S p W) = S.observable p W n := by
  apply report_ext
  intro x
  exact congrArg (S.select (S.carrier p) W) (Scheme.letters n x)

omit [Nonempty A] in
theorem agrees {u v : List A} (po : o ∈ S.carrier p)
    (same : Trip.factor S.ρ u = Trip.factor S.ρ v)
    (h : Flight.distance S p W o u v ≤ 0) : S.agrees (S.carrier p) W u v := by
  have a := norm_le_zero_iff.mp (le_trans (le_max_left _ _) h)
  have b := norm_le_zero_iff.mp (le_trans (le_max_right _ _) h)
  intro z hz
  have q := Flight.affine_diff hz po W u v
  rw [Flight.diff,Flight.diff,Flight.slope,a,b,ContinuousLinearMap.zero_apply,zero_add,
    sub_eq_zero] at q
  rw [Flight.place,Flight.place,same] at q
  exact Similarities.projection_eq.mp
    (smul_right_injective E (inv_ne_zero (Trip.factor_pos S.pos _).ne') q)

theorem decode (po : o ∈ S.carrier p) (sub : ArcTest.chart e W ≤ F)
    (same : Trip.factor S.ρ (List.ofFn (w x)) = Trip.factor S.ρ (List.ofFn (w y)))
    (act : ∀ z : E, perpendicular F (e (Flight.action S p W (List.ofFn (w x)) z)) =
      perpendicular F (e (Flight.action S p W (List.ofFn (w y)) z)))
    (my : ∀ i, moving S p W e o F w i x = moving S p W e o F w i y)
    (mx : ∀ i, fixed S e o F w i x = fixed S e o F w i y) :
    observed S p W (w x) = observed S p W (w y) := by
  have h := compare_scaled (o := o) sub same act zero_le_one le_rfl
    (fun i => by rw [my,sub_self,abs_zero,mul_zero])
    (fun i => by rw [mx,sub_self,abs_zero,mul_zero])
  rw [one_mul,mul_zero] at h
  exact (S.select_iff _ _ _ _).mpr (agrees po same h)

end CutOverlaps.History.Junction.Ledger
end

/-! A single observation works for every root satisfying the
initial reading requirements. Arbitrarily large admissible lengths
suffice. This keeps the observation independent of the shifts and
the subsequent choice of the refinement tree. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

universe u
variable {A : Type u} {E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type u}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [Nonempty A]

def Sample (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (e : E ≃ₗᵢ[ℝ] Space K) (o : E) (F : Plane K) (D : Finset (Word A a))
    (t : ℕ) (G : Set (Word A (t*a))) (color : Word A (t*a) → Fin L)
    (ζ ε : ℝ) (C d M : ℕ) (κ low : ℝ) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
  ∃ (O : Cells Ω) (w : Ω → Word A (t*a)) (m : Measurable w) (l : (Set.range w).Finite)
      (P : ℝ) (offset : ℕ),
    1 - ζ ≤ P ∧ (ENNReal.ofReal P • μ).map w ≤ source p (t*a) ∧
    (∀ x, w x ∈ G) ∧ (offset:ℝ) ≤ ε * ((t*a:ℕ):ℝ) ∧
    floorMass μ (labels m l id) (C*(t*a+1)) ∧
    ∀ R : Cells Ω, (labels m l id).refines R → R.refines (labels m l color) →
      R.refines (labels m l (summary (Contact.marker S e) D)) →
      R.refines (labels m l (natural S W)) →
      MetricCode.Mesh.fine (moving S p W e o F w) R offset →
      MetricCode.Mesh.fine (fixed S e o F w) R offset →
      localTests μ (labels m l id) O R (moving S p W e o F w) (fixed S e o F w)
        (t*a) d offset M κ low ∧
      32 * cmi μ (labels m l id) O R ≤ ε * ((t*a:ℕ):ℝ)

def Supply (c : WordCode p S N) (W : Submodule ℝ E) (e : E ≃ₗᵢ[ℝ] Space K)
    (o : E) (F : Plane K) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1/2 → ∃ ξ : ℝ, 0 < ξ ∧
    ∀ B : ℝ, 0 < B → ∃ C : ℕ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ∃ (κ : ℝ) (M : ℕ) (low : ℝ),
      0 < κ ∧ 0 < M ∧ Even M ∧ 16 ≤ κ * M ∧ 32 ≤ low ∧
      ∀ a : ℕ, 0 < a → ∀ (D : Finset (Word A a)) (d L : ℕ),
        ∃ᶠ g : ℕ in atTop, ∀ (G : Set (Word A (g*g*a))) (color : Word A (g*g*a) → Fin L),
          Flight.chosen c B ξ G → Sample p S W e o F D (g*g) G color ζ ε C d M κ low

end CutOverlaps.History.Junction.Ledger
end

/-! The cost and the entropy in bits converge separately. Hence a
comparison on merely an unbounded family of lengths suffices. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type*}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [BorelSpace E]
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {U V R : Cells Ω} {P ε : ℝ} {offset : ℕ}

variable [Nonempty A]

theorem frequent_le {f g : ℕ → ℝ} {x y : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    (often : ∃ᶠ n : ℕ in atTop, f n ≤ g n) : x ≤ y := by
  by_contra! h
  obtain ⟨a,ya,ax⟩ := exists_between h
  obtain ⟨n,le,gt,lt⟩ := (often.and_eventually
    ((hf.eventually (lt_mem_nhds ax)).and (hg.eventually (gt_mem_nhds ya)))).exists
  exact (lt_trans lt gt).not_ge le

omit [Nonempty A] in
theorem observable_limit (data : IntegrableWords p S) (stable : S.stable p W) :
    Tendsto (fun n : ℕ => Report.H p.μ (S.observable p W n) / n) atTop
      (𝓝 (S.speed p W / Real.log 2)) := by
  refine ((data.speed_limit stable).div_const (Real.log 2)).congr' ?_
  filter_upwards with n
  rw [Similarities.entropy,div_right_comm,mul_div_cancel_right₀ _ log_two_pos.ne']

theorem natural_limit (data : IntegrableWords p S) (stable : S.stable p W) :
    Tendsto (fun n : ℕ => Report.H p.μ (S.label W n) / n) atTop
      (𝓝 (Trip.chi p S.ρ * S.D p W / Real.log 2)) := by
  refine ((data.natural stable).div_const (Real.log 2)).congr' ?_
  filter_upwards with n
  rw [Similarities.label_cost,div_right_comm,mul_div_cancel_right₀ _ log_two_pos.ne']

theorem unbounded_product (h : 0 < a) : Tendsto (fun t : ℕ => t*a) atTop atTop :=
  tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_right t h) tendsto_id

theorem unbounded_squares : Tendsto (fun g : ℕ => g*g) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_gt_atTop 0] with g hg
  exact Nat.le_mul_of_pos_right g hg

end CutOverlaps.History.Junction.Ledger
end

/-! Uniform restoration specialized to the actual quotient
product, without requiring a path event for retention. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

universe u
variable {A : Type u} {E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type u}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [Nonempty A]

def Recover (S : Similarities A E) (p : Law A) (W : Submodule ℝ E)
    (T : ℝ) (err : ℕ → ℝ) :=
  ∀ {n : ℕ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {w : Ω → Word A n} {P : ℝ} (m : Measurable w) (l : (Set.range w).Finite), 0 < P →
    (ENNReal.ofReal P • μ).map w ≤ source p n →
    Report.H p.μ (S.observable p W n) / n ≤
      P * entropy μ univ (labels m l (observed S p W)) (blank Ω) / n + (1-P)*T + err n

omit [Nonempty A] [FiniteDimensional ℝ E] in
theorem recover_observable (d : IntegrableWords p S) (W : Submodule ℝ E) :
    ∃ (T : ℝ) (err : ℕ → ℝ), 0 ≤ T ∧ Tendsto err atTop (𝓝 0) ∧ Recover S p W T err := by
  obtain ⟨T,err,nn,lim,h⟩ := restoration.{u,_,u,u} d
  refine ⟨T,err,nn,lim,?_⟩
  intro n Ω _ μ _ w P m l pos dom
  have q := h m l pos dom (observed S p W)
  rwa [observed_report] at q

end CutOverlaps.History.Junction.Ledger
end

/-! Annular costs transfer to the retained sample at most
with the reciprocal retained mass. No lower bound on the mass
of individual paths is involved. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction.Ledger
open CutOverlaps.Dictionary CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic Past.Quotient Packet Module
open Orbit Rotor Cells

universe u
variable {A : Type u} {E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [Fintype K]
variable {S : Similarities A E} {p : Law A} {e : E ≃ₗᵢ[ℝ] Space K}
variable {F : Plane K} {W : Submodule ℝ E} {o : E}
variable {n a t N C L : ℕ} {Ω : Type u}

open Layer
variable [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] [Nonempty A]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {R O : Cells Ω} {P ζ ε δ B κ low : ℝ} {M d offset : ℕ}

variable {w : Ω → Word A n} {V : ℕ → Set (Word A n)}

def exceptional (w : Ω → Word A n) (V : ℕ → Set (Word A n)) (offset j : ℕ) :=
  {x | w x ∈ V (offset+j)}

omit [Nonempty A] in
theorem exceptional_events (m : Measurable w) (l : (Set.range w).Finite)
    (V : ℕ → Set (Word A n)) (offset : ℕ) :
    Annulus.events (labels m l id) (exceptional w V offset) := by
  intro i x y hy
  have h : w y = w x := hy
  simp only [exceptional,mem_setOf_eq,h]

omit [Nonempty A] [IsProbabilityMeasure μ] in
theorem weighted_event (m : Measurable w) (pos : 0 ≤ P)
    (dom : (ENNReal.ofReal P • μ).map w ≤ source p n)
    (T : Set (Word A n)) :
    P * μ.real {x | w x ∈ T} ≤ p.μ.real {x | MobiusOverlaps.Cuts.block 0 n x ∈ T} := by
  have mt : MeasurableSet T := (Set.to_countable T).measurableSet
  have a := ENNReal.toReal_mono (measure_ne_top (source p n) T) (dom T)
  rw [Measure.map_apply m mt,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal pos,source,Measure.map_apply (measurable_block _ _) mt] at a
  exact a

omit [Nonempty A] [IsProbabilityMeasure μ] in
theorem exceptional_expense (m : Measurable w) (half : 1/2 ≤ P)
    (dom : (ENNReal.ofReal P • μ).map w ≤ source p n)
    (paid : ∀ s : Finset ℕ, ∑ i ∈ s, p.μ.real {x | MobiusOverlaps.Cuts.block 0 n x ∈ V i} ≤ (δ/2) * n)
    (offset : ℕ) : Annulus.expense μ (exceptional w V offset) (δ * n) := by
  have cost : Annulus.expense μ (fun j => {x | w x ∈ V j}) (δ * n) := by
    intro a
    have bound := Finset.sum_le_sum (s := Finset.range a) fun i _ =>
      weighted_event m (show 0 ≤ P by linarith only [half]) dom (V i)
    rw [←Finset.mul_sum] at bound
    have nn : 0 ≤ ∑ i ∈ Finset.range a, μ.real {x | w x ∈ V i} :=
      Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
    linarith only [mul_le_mul_of_nonneg_right half nn,bound,paid (Finset.range a)]
  intro a
  simpa only [exceptional,Nat.add_comm offset] using cost.shift μ offset a

end CutOverlaps.History.Junction.Ledger
end
