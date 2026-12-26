import CutOverlaps.ConformalConjugacy
import CutOverlaps.ConformalPrefixLower

/-! Realize a positive prefix-code law as a stationary source on its own alphabet. The clock is the original word loss even for nonconstant lengths. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Y : Path A → E}

open Spectrum
variable {X : (ℕ → A) → E}
variable (Q : Prefix.Trial A)

def codedMaps (F : A → E → E) (i : Q.I) := Prefix.apply F (Q.C.spell i)
def codedRatios (r : A → ℝ) (i : Q.I) := mesh (Prefix.loss r (Q.C.spell i))

def trial : Process Q.I := Line.bernoulli (realize Q.q)

theorem trial_law : (trial Q).law = (iid Q.q).μ := rfl

theorem trial_positive : (trial Q).Positive := by
  apply Line.bernoulli_positive
  intro i
  rw [realized]
  exact Q.positive i

theorem trial_clock : Dictionary.Similarity.exponent (trial Q) (codedRatios Q r) = Q.chi r := by
  rw [Dictionary.Similarity.exponent,trial_law,
    eval_iid_mean Q.q (fun i => bits (codedRatios Q r i))]
  simp only [codedRatios,mesh_bits,Prefix.Trial.chi]

omit [InnerProductSpace ℝ E]

theorem Ratios.word_dist (s : Ratios F r) (v : List A) (x y : E) :
    dist (Prefix.apply F v x) (Prefix.apply F v y) = mesh (Prefix.loss r v) * dist x y := by
  induction v with
  | nil => simp [Prefix.apply,Prefix.loss,mesh]
  | cons i v ih =>
    change dist (F i (Prefix.apply F v x)) (F i (Prefix.apply F v y)) =
      mesh (bits (r i) + Prefix.loss r v) * _
    rw [s.dist_eq,ih,Prefix.System.mesh_add,Prefix.System.mesh_cost (s.pos i),mul_assoc]

theorem Ratios.code_stable (s : Ratios F r) (S : Prefix.System K F r X) :
    Stable K (codedMaps Q F) (codedRatios Q r) where
  compact := S.compact
  live := S.live
  forward i := S.maps (Q.C.spell i)
  pos i := mesh_pos (Prefix.loss r (Q.C.spell i))
  small i := mesh_small (S.positive_word _ (Q.C.long i))
  dist_eq i := s.word_dist (Q.C.spell i)

end Exterior

end CutOverlaps.Lorentz
end

/-! Compute every prefix-code dimension in its own affine span. Completeness of the code and full-dimensionality of the original attractor are unnecessary. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Y : Path A → E}

open Spectrum
variable {X : (ℕ → A) → E}
variable (Q : Prefix.Trial A)

variable [FiniteDimensional ℝ E]

def CodeScore (K : Set E) (F : A → E → E) (r : A → ℝ) (D : ℝ) : Prop :=
  ∃ Y : Path Q.I → E, Coded K (codedMaps Q F) Y ∧
    ∃ z : Stage (codedMaps Q F) (codedRatios Q r) Y, z.Minimum (trial Q) D

theorem trial_minimum {Y : Path Q.I → E} {D : ℝ}
    (z : Stage (codedMaps Q F) (codedRatios Q r) Y) (h : z.Minimum (trial Q) D) :
    0 < Q.chi r ∧ IsLeast
      {d | ∃ V : Dictionary.Past.Quotient.Plane z.Index, z.fixed V ∧
        (finrank ℝ V : ℝ) + rateOf (z.productOn V) (trial Q) / Q.chi r = d} D := by
  rw [←trial_clock]
  exact ⟨h.positive,h.least⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem Ratios.exact_score (s : Ratios F r) (S : Prefix.System K F r X)
    {D : ℝ} (h : CodeScore Q K F r D) : Q.projects F K D := by
  obtain ⟨Y,t,z,m⟩ := h
  obtain ⟨meas,m',dim⟩ := z.stationary (s.code_stable Q S) t (trial Q) (trial_positive Q)
  refine ⟨Y,meas,t.mem,t.step,?_⟩
  rw [m.least.unique m'.least,←trial_law]
  exact dim

theorem Ratios.score_exists (s : Ratios F r) (S : Prefix.System K F r X) :
    ∃ D : ℝ, CodeScore Q K F r D := by
  let C := s.code_stable Q S
  obtain ⟨Z,t⟩ := C.coded
  let z := C.stage t (Classical.arbitrary _)
  have cert := z.stationary C t (trial Q) (trial_positive Q)
  exact ⟨z.value (trial Q),Z,t,z,cert.2.1⟩

theorem Ratios.all_scores (s : Ratios F r) (S : Prefix.System K F r X) :
    ∃ D : Prefix.Trial A → ℝ, (∀ Q, CodeScore Q K F r (D Q)) ∧
      ∀ Q : Prefix.Trial A, Q.projects F K (D Q) := by
  choose D h using (fun Q => s.score_exists Q S)
  exact ⟨D,h,fun Q => s.exact_score Q S (h Q)⟩

end Exterior

end CutOverlaps.Lorentz
end

/-! A statement of §1.4.4. Coordinate systems and code scores are fixed before choosing a law, a grid, or an order. -/

noncomputable section
open Set
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
variable {A : Type*}

open MeasureTheory hiding cylinder
open MobiusOverlaps.Cuts Filter Topology Module
namespace Exterior
variable {F : A → E → E} {r : A → ℝ} {u : E}

variable {Ω : Set E} {o : E} {ζ : Option E} {f : A → Lift E} {g : A → Option E → Option E}

open Spectrum
variable [FiniteDimensional ℝ E]

theorem CodeScore.nonneg {Q : Prefix.Trial A} {D : ℝ} (h : CodeScore Q K F r D) :
    0 ≤ D := by
  obtain ⟨_,_,_,m⟩ := h
  exact m.nonneg

variable [MeasurableSpace E] [BorelSpace E]
variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

structure Report (c : Relocation Ω g ζ) (o : E) (z : Stage c.F c.r (c.moved o))
    (D : Prefix.Trial A → ℝ) : Prop where
  compact : IsCompact (attractor g o)
  source : Coded (c.image o) c.F (c.moved o)
  system : Prefix.System (c.image o) c.F c.r (c.output o)
  measure : ∀ p : Process A, p.Positive →
    z.Minimum p (z.value p) ∧ Ball.Hausdorff (p.law.map (code g o)) (z.value p)
  score : ∀ Q : Prefix.Trial A, CodeScore Q (c.image o) c.F c.r (D Q)
  projected : ∀ Q : Prefix.Trial A, Q.projects c.F (c.image o) (D Q)
  limits : ∀ ρ : Measure (ℕ → A), ∀ [IsProbabilityMeasure ρ], LS ρ →
    ∀ Q : Prefix.Trial A, 0 < Q.chi c.r ∧ 0 ≤ Q.information ρ ∧
      Tendsto (fun n : ℕ => Q.comparison ρ n / n) atTop (𝓝 (Q.information ρ))
  sets : ∃ b : ℝ, IsLUB (range D) b ∧ Distinct.Dimensions (attractor g o) b
  orders : ∀ ρ : Measure (ℕ → A), ∀ [IsProbabilityMeasure ρ], LS ρ →
    ∀ q : ℝ, 0 < q → q < 1 →
    ∃ b : ℝ, IsLUB (range (fun Q : Prefix.Trial A =>
      D Q - q/(1-q)*(Q.information ρ / Q.chi c.r))) b ∧
      ∀ {d : ℕ} (e : Spectrum.Axes E d),
        Tendsto (fun t : ℝ =>
          (1-q)⁻¹ * (Real.log (∑ k ∈ labels e compact t,
            (ρ.real {x | tag e t (oneCode g o x) = k})^q) / Real.log 2) / t)
          atTop (𝓝 b)

end Exterior

end CutOverlaps.Lorentz
end
