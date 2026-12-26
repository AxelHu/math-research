import CutOverlaps.JunctionDisplacement
import CutOverlaps.JunctionTrials

/-! The annular covers in the orthogonal quotient. The normalized
linear part acts on the actual direction of the carrier. We state the
expense as a bound on every finite subsum of the nonnegative costs. -/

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

variable {N L : ℕ} {o : E} {c₁ C₁ ζ : ℝ}

def turn (S : Similarities A E) (v : List A) : E →L[ℝ] E :=
  (Trip.factor S.ρ v)⁻¹ • (Trip.product S.f v).linear.toLinearMap.toContinuousLinearMap

def place (S : Similarities A E) (W : Submodule ℝ E) (o : E) (v : List A) : E :=
  (Trip.factor S.ρ v)⁻¹ • proj W (points S.f v o)

def action (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (v : List A) : E →L[ℝ] E :=
  (proj W).comp ((turn S v).comp (S.carrier p).direction.starProjection)

def distance (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (o : E)
    (v w : List A) : ℝ :=
  max ‖place S W o v - place S W o w‖ ‖action S p W v - action S p W w‖

def level (j : ℕ) := j * Real.log 4

def band (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (o : E)
    (c₁ C₁ : ℝ) (j : ℕ) (v w : Word A n) : Prop :=
  Trip.factor S.ρ (List.ofFn v) = Trip.factor S.ρ (List.ofFn w) ∧
    distance S p W o (List.ofFn v) (List.ofFn w) ∈
      Icc (c₁ * Real.exp (-level j)) (C₁ * Real.exp (-level j))

def chosen (c : WordCode p S N) (C ζ : ℝ) (G : Set (Word A n)) : Prop :=
  G.Finite ∧ p.μ.real {x | block 0 n x ∉ G} ≤ ζ ∧
  ∀ v ∈ G, ((c.serial (List.ofFn v)).length:ℝ) + spanCost S (List.ofFn v) ≤ C*n ∧
    Real.exp (-(C*n)) ≤ Bridge.mass p v

def covers (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) (o : E)
    (c₁ C₁ : ℝ) (G : Set (Word A n)) (color : Word A n → Fin L)
    (B : ℕ → Set (Word A n)) : Prop :=
  (∀ j, B j ⊆ G) ∧ ∀ j, ∀ v ∈ G, ∀ w ∈ G, color v = color w →
    band S p W o c₁ C₁ j v w → v ∈ B j ∨ w ∈ B j

def Annuli (c : WordCode p S N) (W : Submodule ℝ E) (o : E) (c₁ C₁ ζ : ℝ) : Prop :=
  ∃ (L : ℕ) (C : ℝ) (G : ∀ n, Set (Word A n)) (color : ∀ n, Word A n → Fin L),
    0 < C ∧ (∀ n, chosen c C ζ (G n)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ B : ℕ → Set (Word A n),
      covers S p W o c₁ C₁ (G n) (color n) B ∧
      ∀ s : Finset ℕ, ∑ j ∈ s, p.μ.real {x | block 0 n x ∈ B j} ≤ ε*n

end Flight

end CutOverlaps.History.Junction
end

/-! The total forecasting price over one long interval is
sublinear uniformly over the starting level and the translation. -/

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

variable {N L : ℕ} {o : E} {c₁ C₁ ζ : ℝ}

theorem translated_window (d : IntegrableWords p S) (w : S.stable p W) (pe : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ u : ℝ, ∀ v : E,
      Forecast.price p.μ (watch S W v (u+b)) - Forecast.price p.μ (watch S W v u) ≤
        (S.D p W + ε)*b := by
  have he := half_pos pe
  filter_upwards [d.window w he,eventually_ge_atTop (2*Mesh.adjust E 0 / (ε/2))]
    with b ub big u v
  have f := (abs_le.mp (translates d W v (u+b)).2).2
  have c := (abs_le.mp (translates d W v u).2).1
  unfold Views.rate at f c
  linarith only [ub u,f,c,(div_le_iff₀ he).mp big]

theorem budget (d : IntegrableWords p S) (w : S.stable p W) (r : Outbound p S a)
    (j : ℕ) (pe : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ u, 0 ≤ u → ∀ v : E,
      let τ := (pass r.here u j).rows p
      remaining p.μ p.μ τ (watch S W v (u+b)) -
        remaining p.μ p.μ τ (watch S W v u) ≤ ε*b := by
  obtain ⟨R,pR,pr⟩ := d.bounded
  have h : 0 < ε/3 := by positivity
  filter_upwards [translated_window d w h,mean d w r j
    (sub_lt_self (S.D p W) h),eventually_ge_atTop (overhead E R / (ε/3))]
    with b up low big u pu v
  let T := pass r.here u j
  have c := integral_mono_ae (price_int (T.total p) (translates d W v u).1)
    (integrable_const _) (coarse T p pr pR.le W v (pass_lower r.here u j))
  rw [integral_const,probReal_univ,one_smul] at c
  unfold remaining
  linarith only [up u v,low u pu v,c,(div_le_iff₀ h).mp big]

end Flight

end CutOverlaps.History.Junction
end

/-! A disjoint family of nested windows. No absolute error is
charged per window in the entropy telescoping argument. -/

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

def observeAt (S : Similarities A E) (W : Submodule ℝ E) (v : E) (u l : ℝ) (i : ℕ) :=
  watch S W v (u + i*l)

def misses (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (v : E)
    (u l δ : ℝ) (T : Trial A) (i : ℕ) :=
  {x | ¬ Safe p.μ (T.rows p x) (observeAt S W v u l (i+1)) (observeAt S W v u l i) δ}

theorem telescope (d : IntegrableWords p S) (h : Real.exp l = M)
    (pd : 0 < δ) (W : Submodule ℝ E) (T : Trial A) (v : E) (u : ℝ) (n : ℕ) :
    δ^2 * (∑ i ∈ Finset.range n, p.μ.real (misses p S W v u l δ T i)) ≤
      remaining p.μ p.μ (T.rows p) (watch S W v (u + n*l)) -
        remaining p.μ p.μ (T.rows p) (watch S W v u) := by
  have pm : 0 < M := by exact_mod_cast (show (0:ℝ) < M from (Real.exp_pos _).trans_eq h)
  let X := observeAt S W v u l
  let f := fun i => remaining p.μ p.μ (T.rows p) (X i)
  have a (i) : nest (X (i+1)) (X i) := by
    simp only [X,observeAt,Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact nest_watch pm h
  have c (i) : FiniteCost p.μ (X i) := (translates d W v _).1
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.range n) (g := fun i => f (i+1) - f i)
    (fun i _ => penalty (T.total p) (a i) (c _) (c _) pd)).trans ?_
  rw [Finset.sum_range_sub]
  simp only [f,X,observeAt,Nat.cast_zero,zero_mul,add_zero,le_refl]

theorem miss_cost (d : IntegrableWords p S) (w : S.stable p W) (r : Outbound p S a)
    (pl : 0 < l) (h : Real.exp l = M) (pd : 0 < δ) (j : ℕ) (pe : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u, 0 ≤ u → ∀ v : E,
      (∑ i ∈ Finset.range n, p.μ.real (misses p S W v u l δ (pass r.here u j) i)) ≤ ε*n := by
  have lim := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const pl
  have ev := lim.eventually (budget d w r j (show 0 < δ^2 * ε / l by positivity))
  filter_upwards [ev] with n hn u pu v
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos pd)).mp
  refine (telescope d h pd W (pass r.here u j) v u n).trans ((hn u pu v).trans_eq ?_)
  field_simp

end Flight

end CutOverlaps.History.Junction
end

/-! Small average failure probabilities, stable under finite
unions and pointwise domination. The constituent sets need not be measurable. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
namespace Flight
variable {n k m i j : ℕ} {x y : Path A} {g h : ℕ → Path A → ℝ} {a u b t : ℝ}

def Thin (p : Law A) (f : ℝ → ℕ → Set (Path A)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u, 0 ≤ u →
    (∑ i ∈ Finset.range n, p.μ.real (f u i)) ≤ ε*n

namespace Thin

theorem finite {I : Type*} {f : I → ℝ → ℕ → Set (Path A)} {s : Finset I}
    (h : ∀ i ∈ s, Thin p (f i)) :
    Thin p (fun u k => ⋃ i ∈ s, f i u k) := by
  intro ε pε
  let η := ε / (s.card+1)
  have pη : 0 < η := by unfold η; positivity
  have ev := s.eventually_all.mpr (fun i hi => h i hi η pη)
  filter_upwards [ev] with n hn u pu
  refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ =>
    measureReal_biUnion_finset_le (μ := p.μ) s (fun j => f j u i))).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j hj => hn j hj u pu)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) pη.le).trans_eq
    (mul_div_cancel₀ _ (show (s.card:ℝ)+1 ≠ 0 by positivity))

theorem le {f g : ℝ → ℕ → Set (Path A)} (q : Thin p f)
    {M : ℝ} (pm : 0 < M) (h : ∀ u, 0 ≤ u → ∀ i, p.μ.real (g u i) ≤ M * p.μ.real (f u i)) :
    Thin p g := by
  intro ε pe
  filter_upwards [q (ε/M) (div_pos pe pm)] with n hn u pu
  refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => h u pu i)).trans ?_
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hn _ pu) pm.le).trans_eq (by field_simp)

theorem exists_small {f : ℝ → ℕ → Set (Path A)} (q : Thin p f)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ n : ℕ, ∀ u, 0 ≤ u → ∃ i < n, ∃ B : Set (Path A), MeasurableSet B ∧
      p.μ.real B ≤ ε ∧ f u i ⊆ B := by
  obtain ⟨n,c,pos⟩ := ((q ε pe).and (eventually_gt_atTop 0)).exists
  refine ⟨n,fun u pu => ?_⟩
  suffices ∃ i < n, p.μ.real (f u i) ≤ ε by
    obtain ⟨i,l,m⟩ := this
    exact ⟨i,l,toMeasurable p.μ (f u i),measurableSet_toMeasurable _ _,
      by rwa [measureReal_def,measure_toMeasurable],subset_toMeasurable _ _⟩
  by_contra! bad
  have k := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr pos.ne')
    (fun i hi => bad i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm] at k
  exact not_lt.mpr (c u pu) k

end Thin

end Flight

end CutOverlaps.History.Junction
end

/-! All suffixes of a given endpoint in a bounded loss window
are charged to a single event viewed from candidate starting positions. -/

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

variable [Countable A] [MeasurableSingletonClass A]

variable {ε : ℝ}
open Clock

def indices (a u B : ℝ) := Finset.range (⌈(u+B)/a⌉₊ + 1)

omit [Countable A] [MeasurableSingletonClass A] in
theorem contains (q : Ladder g a) (x : Path A) (e : g n x ≤ u+b) :
    n ∈ indices a u b := Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.cast_le.mp (((le_div_iff₀ q.pos).mpr ((q.lower _ _).trans e)).trans (Nat.le_ceil _))))

omit [Countable A] [MeasurableSingletonClass A] in
theorem suffix_price (q : Ladder (front S) a) (pb : 0 ≤ b)
    {H : Set (Path A)} (p : Law A) :
    p.μ.real {x | ∃ n, rear S n x ∈ Icc u (u+b) ∧ shift (-(n:ℤ)) x ∈ H} ≤
      (1+b/a) * p.μ.real H := by
  let R := toMeasurable p.μ H
  let F := fun n => R ∩ {y | front S n y ∈ Icc u (u+b)}
  have m (n) : MeasurableSet (F n) :=
    (measurableSet_toMeasurable _ _).inter (q.meas n measurableSet_Icc)
  let s := indices a u b
  have sub : {x | ∃ n, rear S n x ∈ Icc u (u+b) ∧ shift (-(n:ℤ)) x ∈ H} ⊆
      ⋃ n ∈ s, shift (-(n:ℤ)) ⁻¹' F n := by
    rintro x ⟨n,hn,hx⟩
    exact mem_iUnion₂.mpr ⟨n,contains q (shift (-(n:ℤ)) x) hn.2,subset_toMeasurable _ _ hx,hn⟩
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s _).trans ?_)
  simp_rw [fun n => (p.moves_back n).measureReal_preimage (m n).nullMeasurableSet]
  have v := fixed (p := p) s (F := F) (fun i _ => m i) q pb
    (measurableSet_toMeasurable p.μ H) (t := u) (fun _ _ _ h => h)
  rwa [measureReal_def (s := toMeasurable p.μ H),measure_toMeasurable] at v

end Flight

end CutOverlaps.History.Junction
end

/-! At any threshold one bounded depth works for the entire
family of suffix lengths and all shifts in a fixed finite set. -/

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

def reverseRow (p : Law A) (n : ℕ) (x : Path A) :=
  (p.fresh (past x)).map (shift (-(n:ℤ)))

instance (p : Law A) (n : ℕ) (x : Path A) : IsProbabilityMeasure (reverseRow p n x) :=
  Measure.isProbabilityMeasure_map (measurable_shift _).aemeasurable

def failure (p : Law A) (S : Similarities A E) (W : Submodule ℝ E) (v : E)
    (u B l δ : ℝ) (i : ℕ) :=
  {x | ∃ n, rear S n x ∈ Icc u (u+B) ∧
    ¬Safe p.μ (reverseRow p n x) (observeAt S W v u l (i+1)) (observeAt S W v u l i) δ}

theorem rare_failure (d : IntegrableWords p S) (w : S.stable p W) (r : Outbound p S a)
    (pl : 0 < l) (h : Real.exp l = M) (pd : 0 < δ) (pB : 0 ≤ B) (v : ℝ → E) :
    Thin p (fun u i => failure p S W (v u) u B l δ i) := by
  let F := fun j u i => misses p S W (v u) u l δ (pass r.here u j) i
  have z : ∀ j, Thin p (F j) := by
    intro j ε pe
    filter_upwards [miss_cost d w r pl h pd j pe] with n hn u pu
    exact hn _ pu _
  let s := Finset.range (⌈B/a⌉₊ + 1)
  have pa := r.here.pos
  apply Thin.le (Thin.finite (s := s) (fun i _ => z i)) (show 0 < 1 + B/a by positivity)
  intro u _ i
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (suffix_price r.here pB (u := u) p)
  rintro x ⟨n,lx,q⟩
  refine ⟨n,lx,?_⟩
  let y := shift (-(n:ℤ)) x
  obtain ⟨le,up⟩ := r.here.delay (x := y) lx
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le le
  have eq : (pass r.here u j).N y = n := e.symm
  have f : (pass r.here u j).rows p y = reverseRow p n x := by
    rw [Trial.row,Trial.last,atCut,eq]
    simp only [y,ahead,reverseRow]
  refine mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (by omega),?_⟩
  change ¬ Safe p.μ ((pass r.here u j).rows p y) _ _ _
  rwa [f]

end Flight

end CutOverlaps.History.Junction
end

/-! One depth suffices for every pair of conditional rows and
all the relevant suffixes, before any future experiment is chosen. -/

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

def Applies (p : Law A) (S : Similarities A E) (W : Submodule ℝ E)
    (V : Set E) (u B l δ : ℝ) (i : ℕ) (x : Path A) : Prop :=
  ∀ n, rear S n x ∈ Icc u (u+B) → ∀ v ∈ V,
    Safe p.μ (reverseRow p n x) (observeAt S W v u l (i+1)) (observeAt S W v u l i) δ

theorem universal (d : IntegrableWords p S) (w : S.stable p W)
    (pl : 0 < l) (h : Real.exp l = M) (pd : 0 < δ) (pB : 0 ≤ B)
    {I : Type*} [Fintype I] (v : I → ℝ → E) (pe : 0 < ε) :
    ∃ n : ℕ, ∀ u, 0 ≤ u → ∃ i < n, ∃ G : Set (Path A), MeasurableSet G ∧
      p.μ.real G ≤ ε ∧ ∀ x ∉ G, Applies p S W (range (fun j => v j u)) u B l δ i x := by
  obtain ⟨a,r,_⟩ := crossings d
  let f := fun j u i => failure p S W (v j u) u B l δ i
  have z : ∀ j, Thin p (f j) := fun j => rare_failure d w r pl h pd pB _
  obtain ⟨n,q⟩ := (Thin.finite (s := Finset.univ) (fun i _ => z i)).exists_small pe
  refine ⟨n,fun u pu => ?_⟩
  obtain ⟨i,l,g,mg,b,c⟩ := q u pu
  refine ⟨i,l,g,mg,b,?_⟩
  rintro x hx n hn _ ⟨j,rfl⟩
  by_contra bad
  exact hx (c (mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,n,hn,bad⟩))

end Flight

end CutOverlaps.History.Junction
end

/-! The fine cells carrying a prescribed fraction of their
coarse cell form a short list. No count at a null coarse cell is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Forecast
open Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

def heavy (μ : Measure Ω) (X : Report Ω I) (Y : Report Ω J) (r : ℝ) :=
  {x | 0 < mass μ Y (Y x) ∧ mass μ Y (Y x) ≤ Real.exp r * mass μ X (X x)}

omit [IsProbabilityMeasure μ] in
theorem heavy_m (μ : Measure Ω) (X : Report Ω I) (Y : Report Ω J) (r : ℝ) :
    MeasurableSet (heavy μ X Y r) :=
  (X.pair Y).observe (fun p => 0 < mass μ Y p.2 ∧ mass μ Y p.2 ≤ Real.exp r * mass μ X p.1)

omit [Countable I] in
theorem bounded_list {L : Set I} {r : ℝ} (h : ∀ s : Finset I, ↑s ⊆ L → (s.card : ℝ) ≤ r) :
    ∃ s : Finset I, ↑s = L ∧ (s.card:ℝ) ≤ r := by
  have f : L.Finite := by
    by_contra e
    obtain ⟨s,l,u⟩ := (show L.Infinite from e).exists_subset_card_eq (⌈r⌉₊+1)
    have q := h s l
    rw [u,Nat.cast_add,Nat.cast_one] at q
    linarith only [Nat.le_ceil r,q]
  exact ⟨f.toFinset,f.coe_toFinset,h f.toFinset f.coe_toFinset.le⟩

omit [Countable I] [Countable J] in
theorem slot (h : nest X Y) (j : J) (r : ℝ) :
    ∃ F : Finset I, (F.card:ℝ) ≤ Real.exp r ∧
      ∀ x ∈ heavy μ X Y r, Y x = j → X x ∈ F := by
  let L := {i | ∃ x ∈ heavy μ X Y r, Y x = j ∧ X x = i}
  suffices z : ∀ s : Finset I, ↑s ⊆ L → (s.card : ℝ) ≤ Real.exp r by
    obtain ⟨F,e,a⟩ := bounded_list z
    exact ⟨F,a,fun x hx eq => show X x ∈ (↑F:Set I) from e.symm ▸
      (show X x ∈ L from ⟨x,hx,eq,rfl⟩)⟩
  intro s hs
  rcases s.eq_empty_or_nonempty with e|⟨i,hi⟩
  · rw [e,Finset.card_empty,Nat.cast_zero]; exact (Real.exp_pos _).le
  obtain ⟨x,hx,eq,_⟩ := hs hi
  have pj : 0 < mass μ Y j := eq ▸ hx.1
  have l (k : I) (hk : k ∈ s) : mass μ Y j ≤ Real.exp r * mass μ X k := by
    obtain ⟨y,hy,u,v⟩ := hs hk
    rw [←u,←v]
    exact hy.2
  have sub : (⋃ i ∈ s, X.fibre i) ⊆ Y.fibre j := by
    intro y hy
    obtain ⟨k,hk,u⟩ := mem_iUnion₂.mp hy
    obtain ⟨z,_,e,f⟩ := hs hk
    exact (h y z (Eq.trans u f.symm)).trans e
  have a : ∑ i ∈ s, mass μ X i ≤ mass μ Y j := by
    unfold mass
    rw [←measureReal_biUnion_finset (μ := μ) (s := s) (X.separate.set_pairwise _) (fun i _ => X.fibre_m i)]
    exact measureReal_mono sub
  have q := Finset.sum_le_sum l
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at q
  exact le_of_mul_le_mul_right (q.trans (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le)) pj

end Forecast

end CutOverlaps.History.Junction
end

/-! Counting over several coarse slots and bounding the
probability of a long description by the entropy increment. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Forecast
open Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

omit [Countable I] [Countable J] in
theorem slots (h : nest X Y) (U : Finset J) (r : ℝ) :
    ∃ F : Finset I, (F.card:ℝ) ≤ U.card * Real.exp r ∧
      ∀ x ∈ heavy μ X Y r, Y x ∈ U → X x ∈ F := by
  choose f b e using fun j => slot (μ := μ) h j r
  refine ⟨U.biUnion f,?_,fun x hx hy => Finset.mem_biUnion.mpr ⟨_,hy,e _ x hx rfl⟩⟩
  have s : ((U.biUnion f).card:ℝ) ≤ ∑ j ∈ U, ((f j).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  refine s.trans ((Finset.sum_le_sum (fun j _ => b j)).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

omit [Countable I] [Countable J] [IsProbabilityMeasure μ] in
theorem light {r : ℝ} {x : Ω} (a : 0 < mass μ X (X x)) (b : 0 < mass μ Y (Y x))
    (l : x ∉ heavy μ X Y r) : r ≤ drift μ X Y x := by
  have e := lt_of_not_ge fun h => l ⟨b,h⟩
  have g := Real.log_le_log (mul_pos (Real.exp_pos _) a) e.le
  rw [Real.log_mul (Real.exp_pos _).ne' a.ne',Real.log_exp] at g
  rw [drift,shock_eq,shock_eq]
  linarith only [g]

theorem spread (h : nest X Y) (c : FiniteCost μ X) (d : FiniteCost μ Y)
    {a b r : ℝ} (pa : 0 ≤ a) (ar : r ≤ a) :
    r + (b-r) * μ.real (heavy μ X Y b)ᶜ - a * μ.real (heavy μ X Y r) ≤
      price μ X - price μ Y := by
  let F := (heavy μ X Y b)ᶜ
  let U := heavy μ X Y r
  have mf : MeasurableSet F := (heavy_m _ _ _ _).compl
  have mu : MeasurableSet U := heavy_m _ _ _ _
  have e := (integrable_const (μ := μ) (b-r)).indicator mf
  have l := (integrable_const (μ := μ) a).indicator mu
  have w : Integrable (fun x => r + F.indicator (fun _ => b-r) x) μ :=
    (integrable_const _).add e
  have z : ∀ᵐ x ∂μ, r + F.indicator (fun _ => b-r) x - U.indicator (fun _ => a) x ≤
      drift μ X Y x := by
    filter_upwards [live μ X,live μ Y] with x hx hy
    by_cases f : x ∈ F
    · rw [Set.indicator_of_mem f,add_sub_cancel]
      exact (sub_le_self _ (Set.indicator_nonneg (fun _ _ => pa) _)).trans (light hx hy f)
    rw [Set.indicator_of_notMem f,add_zero]
    by_cases u : x ∈ U
    · rw [Set.indicator_of_mem u]
      have z : mass μ X (X x) ≤ mass μ Y (Y x) :=
        measureReal_mono (fun y e => h y x e)
      rw [drift,shock_eq,shock_eq]
      linarith only [ar,Real.log_le_log hx z]
    rw [Set.indicator_of_notMem u,sub_zero]
    exact light hx hy u
  have p := integral_mono_ae (w.sub l) (drift_integrable (μ := μ) (ν := μ) c d) z
  rw [integral_sub' w l,integral_add (integrable_const _) e,total_drift c d,
    integral_indicator mf,integral_indicator mu,setIntegral_const,setIntegral_const,
    integral_const,probReal_univ,one_smul,smul_eq_mul,smul_eq_mul,mul_comm _ a,
    mul_comm _ (b-r)] at p
  exact p

end Forecast

end CutOverlaps.History.Junction
end

/-! A uniform deletion bound expressed directly on a probability
row. The exceptional set of pasts is common to all directions. -/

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

variable {K : Set (Submodule ℝ E)} {η : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

def Clean (S : Similarities A E) (ν : Measure (Path A)) (K : Set (Submodule ℝ E))
    (t C b κ ε : ℝ) : Prop :=
  ∀ J ∈ K, ∃ U : Set (Path A), MeasurableSet U ∧ ν.real Uᶜ ≤ ε ∧
    ∀ y, ν.real (U ∩ {x | dist (S.project J x) y ≤ C * Real.exp (-t)}) ≤ Real.exp (-(κ*b))

def RegularFamily (p : Law A) (S : Similarities A E) (K : Set (Submodule ℝ E)) (κ : ℝ) : Prop :=
  (∀ J ∈ K, S.Allows K J 0) ∧ (∀ C, 0 ≤ C → S.Deletion p K κ C)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem cheap_mass {Z : Type*} [MeasurableSpace Z] {γ : Measure Z} [IsProbabilityMeasure γ]
    {ρ : ProbabilityTheory.Kernel Z X} [IsMarkovKernel ρ]
    (mix : ρ ∘ₘ γ = μ) {G : Set X} (m : MeasurableSet G) (pe : 0 < ε)
    (paid : μ.real G ≤ ε * η) : γ.real {z | ε < (ρ z).real G} ≤ η := by
  let f := fun z => (ρ z).real G
  have a : Integrable f γ :=
    (integrable_const (1:ℝ)).mono_nonneg (ρ.measurable_coe m).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun _ => measureReal_nonneg) (ae_of_all _ fun _ => measureReal_le_one)
  have b : (∫ z, f z ∂γ) = μ.real G := by
    have i := (kernel_mean mix ((integrable_const (1:ℝ)).indicator m)).2.2
    simpa only [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one] using i
  apply (mul_le_mul_iff_right₀ pe).mp
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ =>
    measureReal_nonneg) a ε).trans (b.trans_le paid))
  exact mul_le_mul_of_nonneg_left (measureReal_mono (fun z h => (show ε < (ρ z).real G from h).le)) pe.le

omit [BorelSpace E] in
theorem clean_past (h : S.Deletion p K κ C) (pe : 0 < ε) (pd : 0 < δ) :
    ∀ᶠ b : ℝ in atTop, ∃ F : Set (Stream A), MeasurableSet F ∧ p.pasts.real F ≤ δ ∧
      ∀ᵐ z ∂p.pasts, z ∉ F → Clean S (p.fresh z) K b C b κ ε := by
  obtain ⟨c,G,B,hc,mg,mb,l,t⟩ := h
  have e := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  filter_upwards [t,l.eventually_lt_const (mul_pos (half_pos pe) pd),
    e.eventually_lt_const (half_pos pe)] with b hb g e
  let F := {z | ε/2 < (p.fresh z).real (G b)ᶜ}
  refine ⟨F,measurableSet_lt measurable_const (p.fresh.measurable_coe
    (mg b).1.compl).ennreal_toReal,cheap_mass p.regroup (mg b).1.compl (half_pos pe) g.le,?_⟩
  filter_upwards [hb] with z hz nz J j
  refine ⟨G b \ B b J,(mg b).1.diff (mb b J j).1,?_,(hz _ j).2⟩
  have sub : (G b \ B b J)ᶜ ⊆ (G b)ᶜ ∪ B b J := by
    intro x hx
    by_cases a : x ∈ B b J
    · exact Or.inr a
    exact Or.inl fun g => hx ⟨g,a⟩
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  exact (add_le_add (not_lt.mp nz) ((hz _ j).1.trans (le_of_lt e))).trans_eq (add_halves _)

end Flight

end CutOverlaps.History.Junction
end
