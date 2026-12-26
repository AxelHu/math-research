import CutOverlaps.JunctionStages

/-! At a fixed target the column events are disjoint; projection off
the chosen line bounds their sum by one transverse ball probability. -/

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

def sample (S : Similarities A E) (W : Submodule ℝ E) (u b h C : ℝ) (D : Set (Path A))
    (v : E) (k : Index E) :=
  {x | x ∈ D ∧ dist (blown S W u x + v) (center b k) ≤ (C+1) * Real.exp (-(2*h))}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem sample_m (S : Similarities A E) (W : Submodule ℝ E) (u b h C : ℝ)
    (m : MeasurableSet D) (v : E) (k : Index E) : MeasurableSet (sample S W u b h C D v k) :=
  m.inter (measurableSet_le (((blown_m S W u).add_const v).dist measurable_const) measurable_const)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem fixed_target [IsProbabilityMeasure ν]
    (col : Columns S p W R C h vᵢ) (pc : 1 ≤ C) (l : W ≤ J)
    (small : ∀ i, ‖proj J (vᵢ i-z)‖ ≤ R * Real.exp (-(2*h)))
    (mD : MeasurableSet D)
    (bound : balls S ν J u (2*h) (C+1+R) ξ t D)
    (b : ℝ) (k : Index E) :
    ∑ i, ν.real (sample S W u b h C D (vᵢ i) k) ≤ Real.exp (-(ξ*t)) := by
  let F := fun i => sample S W u b h C D (vᵢ i) k
  have sep : Pairwise (Function.onFun Disjoint F) := by
    intro i j ne
    exact disjoint_left.mpr (fun _ a b => ne (one_column col pc a.2 b.2))
  rw [←measureReal_biUnion_finset (μ := ν) (s := Finset.univ) (sep.set_pairwise _)
    (fun i _ => sample_m _ _ _ _ _ _ mD _ _)]
  refine le_trans ?_ (bound (proj J (center b k - z)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  obtain ⟨i,_,e⟩ := mem_iUnion₂.mp hx
  exact ⟨e.1,transverse_near l (small i) e.2⟩

end CutOverlaps.History.Junction.Flight.Arc
end

/-! A second-row estimate pays the exceptional law once before
summing over target centers. Only centers approached in the first stage are used. -/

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

def visits (S : Similarities A E) (W : Submodule ℝ E) (u h C : ℝ) (D : Set (Path A))
    (V : Set E) (v : E) :=
  {x | x ∈ D ∧ blown S W u x + v ∈ thick V (C * Real.exp (-(2*h)))}

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem visits_m (S : Similarities A E) (W : Submodule ℝ E) (u h C : ℝ)
    (m : MeasurableSet D) (V : Set E) (v : E) : MeasurableSet (visits S W u h C D V v) :=
  m.inter (((blown_m S W u).add_const v) (thick_m _ _))

theorem row_visit [IsProbabilityMeasure ν]
    (s : Zoom E b h) (col : Columns S p W R C h vᵢ) (pc : 1 ≤ C)
    (l : W ≤ J) (bd : ∀ x, ‖S.Y x‖ ≤ B) (mH : MeasurableSet H)
    (all : ∀ k ∈ targets p S W u b θ, k ∈ Λ)
    (small : ∀ i, ‖vᵢ i-z‖ ≤ R * Real.exp (-h) ∧
      ‖proj J (vᵢ i-z)‖ ≤ R * Real.exp (-(2*h)))
    (first : First p S W q u h (2*B+(R+(C+1))) κ t G)
    (agree : ∀ᵐ y ∂ν, atCut ((pass q (u+h) 0).N x) y = atCut ((pass q (u+h) 0).N x) x)
    (second : transverse S ν J u h (C+1+R) ξ t c H) :
    ∑ i, ν.real (visits S W u h C (G ∩ H) (listed p S W u b θ) (vᵢ i)) ≤
      m * Real.exp (-(c*t)) +
      ∑ k ∈ Λ, (near S W u b h (2*B+(R+(C+1))) G z k).indicator
        (fun _ => Real.exp (-(ξ*t))) x := by
  obtain ⟨U,mU,cheap,pay⟩ := second
  let A := fun k => near S W u b h (2*B+(R+(C+1))) G z k
  let F := Λ.filter (fun k => x ∈ A k)
  let Y := fun i k => sample S W u b h C (H \ U) (vᵢ i) k
  let X := fun i => visits S W u h C (G ∩ H) (listed p S W u b θ) (vᵢ i)
  have f (i) : ν.real (X i) ≤ Real.exp (-(c*t)) + ∑ k ∈ F, ν.real (Y i k) := by
    refine le_trans (b := ν.real (U ∪ ⋃ k ∈ F, Y i k)) ?_
      ((measureReal_union_le _ _).trans (add_le_add cheap (measureReal_biUnion_finset_le _ _)))
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [agree] with y hy e
    by_cases g : y ∈ U
    · exact Or.inl g
    obtain ⟨k,hk,o⟩ := from_hit s e.2
    have kz := reaches_first bd s pc first hy e.1.1 (small i).1 o
    exact Or.inr (mem_iUnion₂.mpr ⟨k,Finset.mem_filter.mpr ⟨all _ hk,kz⟩,⟨e.1.2,g⟩,o⟩)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => f i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_comm]
  apply add_le_add_right
  refine (Finset.sum_le_sum (fun k _ =>
    fixed_target col pc l (fun i => (small i).2) (mH.diff mU) pay b k)).trans_eq ?_
  unfold F A
  rw [Finset.sum_filter]
  simp only [Set.indicator_apply]

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Integrating a conditional count whose bound includes the
number of eligible centers at the earlier scale. -/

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

theorem weighted {Ω I J' : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : ProbabilityTheory.Kernel Ω Ω}
    [IsMarkovKernel ρ]
    (mix : ρ ∘ₘ μ = μ) (s : Finset I) (r : Finset J')
    {X : I → Set Ω} {Y : J' → Set Ω}
    (m : ∀ i, MeasurableSet (X i)) (n : ∀ j, MeasurableSet (Y j))
    (bound : ∀ᵐ x ∂μ, ∑ i ∈ s, (ρ x).real (X i) ≤ L +
      ∑ j ∈ r, (Y j).indicator (fun _ => C) x) :
    ∑ i ∈ s, μ.real (X i) ≤ L + (∑ j ∈ r, μ.real (Y j)) * C := by
  let f := fun i x => (ρ x).real (X i)
  let g := fun j => (Y j).indicator (fun _ => C)
  have it (i) : Integrable (f i) μ ∧ (∫ x, f i x ∂μ) = μ.real (X i) := by
    have a := (Report.kernel_mean mix ((integrable_const (1:ℝ)).indicator (m i))).2
    simpa only [integral_indicator (m i),setIntegral_const,smul_eq_mul,mul_one] using a
  have j (i) : Integrable (g i) μ := (integrable_const _).indicator (n i)
  simp_rw [←fun i => (it i).2]
  rw [←integral_finset_sum s (fun i _ => (it i).1)]
  have a : Integrable (fun x => ∑ j ∈ r, g j x) μ := integrable_finset_sum _ (fun i _ => j i)
  refine (integral_mono_ae (integrable_finset_sum s (fun i _ => (it i).1))
    ((integrable_const L).add a) bound).trans_eq ?_
  rw [integral_add' (integrable_const _) a,integral_const,probReal_univ,one_smul,
    integral_finset_sum _ (fun i _ => j i),Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    unfold g
    rw [integral_indicator (n i),setIntegral_const,smul_eq_mul]

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Arcs at the second scale are tested against precisely the
fine centers admitted by the first scale. -/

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

theorem arc_rate (d : IntegrableWords p S) (w : S.stable p W) (l : W < (S.carrier p).direction)
    (s : Zoom E b h) (col : Columns S p W R C h vᵢ) (pr : 1 ≤ R) (pc : 1 ≤ C)
    (pb : 0 < B) (bd : ∀ x, ‖S.Y x‖ ≤ B)
    (first : First p S W q u h (2*B+(R+(C+1))) κ t G)
    (second : Second p S (S.Lines p W) q u h (C+1+R) ξ t c H) (θ : ℝ) :
    ∑ i, p.μ.real (visits S W u h C (G ∩ H) (listed p S W u b θ) (vᵢ i)) ≤
      m * Real.exp (-(c*t)) +
      pop E (1+((2*B+(R+(C+1)))+B)) * Real.exp (θ*b) * Real.exp (-(κ*t)) *
        Real.exp (-(ξ*t)) := by
  let Λ := (target_fin d W u b θ).toFinset
  let M := 2*B+(R+(C+1))
  let T := pass q (u+h) 0
  obtain ⟨z,J,hJ,small⟩ := column_line w l col
  have mem (k) : k ∈ Λ ↔ k ∈ targets p S W u b θ := Set.Finite.mem_toFinset _
  have reach := first_price s (show 0 ≤ M by unfold M; linarith only [pr,pc,pb])
    (Λ:=Λ) (fun k hx => (mem k).mp hx) z bd first
  have row : ∀ᵐ x ∂p.μ,
      ∑ i, (T.rows p x).real (visits S W u h C (G ∩ H) (listed p S W u b θ) (vᵢ i)) ≤
        m * Real.exp (-(c*t)) + ∑ k ∈ Λ, (near S W u b h M G z k).indicator
          (fun _ => Real.exp (-(ξ*t))) x := by
    filter_upwards [clock_agree T p,second.2] with x hx hx'
    exact row_visit s col pc hJ.1 bd second.1 (fun k hk => (mem k).mpr hk) small first hx (hx' J hJ)
  have z' := weighted (T.total p) Finset.univ Λ
    (fun i => visits_m S W u h C (first.measurable.inter second.1) (listed p S W u b θ) (vᵢ i))
    (fun k => near_m S W u b h M first.measurable z k) row
  exact z'.trans (add_le_add_right (mul_le_mul_of_nonneg_right reach (Real.exp_pos _).le) _)

end CutOverlaps.History.Junction.Flight.Arc
end

/-! The margin in each exponent pays for the fixed offset
and the bounded rounding error. -/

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

theorem reserve (P U V T : ℝ) (e : U < T) :
    ∀ᶠ h : ℝ in atTop, P * Real.exp (U*h + V) ≤ Real.exp (T*h)/2 := by
  have lim := dying (a:=P*Real.exp V) (sub_neg.mpr e)
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with h g
  have l := mul_le_mul_of_nonneg_right g.le (Real.exp_pos (T*h)).le
  rw [mul_assoc,←Real.exp_add,show (U-T)*h+T*h = U*h by ring] at l
  rw [Real.exp_add]
  linarith only [l]

theorem low_fee {α χ : ℝ} (pd : 0 < δ) (l : α ≤ δ) (C : ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ᶠ h : ℝ in atTop, ∀ b : ℝ, Zoom E b h →
      penaltyFactor E C * Real.exp ((χ+δ-(χ+2*δ))*b) ≤ Real.exp (-(α*h)) := by
  filter_upwards [reserve (penaltyFactor E C) (-2*δ) 0 (-α) (by linarith only [l,pd])] with h g b s
  have t := mul_le_mul_of_nonneg_left s.low pd.le
  have n : 0 ≤ penaltyFactor E C := by unfold penaltyFactor pop; positivity
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) n).trans (g.trans ?_)
  · linarith only [t]
  rw [neg_mul]
  linarith only [Real.exp_pos (-(α*h))]

end CutOverlaps.History.Junction.Flight.Arc
end

/-! Combining the costs for the two scales, with t=h−L. The two
fine-center and deletion exponents are compared only after normalizing
by the minimum number of columns. -/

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

variable {α χ ρ : ℝ}

theorem both_prices (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : ℝ) (pp : 0 ≤ P) (L : ℝ)
    (l : α < c) (r : 2*θ - κ - ξ < 1-2*δ-α) :
    ∀ᶠ h : ℝ in atTop, ∀ b : ℝ, Zoom E b h → ∀ m : ℕ, Real.exp ((1-2*δ)*h) ≤ m →
      m * Real.exp (-(c*(h-L))) +
      P * Real.exp (θ*b) * Real.exp (-(κ*(h-L))) * Real.exp (-(ξ*(h-L))) ≤
        m * Real.exp (-(α*h)) := by
  let V := |θ| * Real.log (Mesh.width E+2) + (κ+ξ)*L
  filter_upwards [reserve 1 (-c) (c*L) (-α) (neg_lt_neg l),
    reserve P (2*θ-κ-ξ) V (1-2*δ-α) r] with h g f b s m m'
  have one : Real.exp (-(c*(h-L))) ≤ Real.exp (-(α*h))/2 := by
    rw [one_mul,neg_mul,neg_mul,show -(c*h)+c*L = -(c*(h-L)) by ring] at g
    exact g
  have two : P * Real.exp (θ*b) * Real.exp (-(κ*(h-L))) * Real.exp (-(ξ*(h-L))) ≤
      m * Real.exp (-(α*h))/2 := by
    have e := mul_le_mul_of_nonneg_right (le_abs_self θ) (sub_nonneg.mpr s.low)
    have k := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr s.high) (abs_nonneg θ)
    rw [mul_assoc P,←Real.exp_add,mul_assoc P,←Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) pp).trans (f.trans ?_)
    · unfold V
      linarith only [e,k]
    rw [sub_mul (1-2*δ),sub_eq_add_neg,Real.exp_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right m' (Real.exp_pos _).le)
      (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) m),two]

end CutOverlaps.History.Junction.Flight.Arc
end

/-! The finite-column estimate with uniform choices of true and
enlarged heavy sets, as well as a single retained event for every
admissible center, direction and column family. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction
open Similarities Clock Forecast Mesh Report Metric Flight Flight.Arc

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [FiniteDimensional ℝ E] [BorelSpace E] {S : Similarities A E}
variable {W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

theorem IntegrableWords.arcTest (d : IntegrableWords p S) (w : S.stable p W)
    (lt : W < (S.carrier p).direction) (strict : S.StrictAt p W) : Flight.ArcTest S p W := by
  obtain ⟨ρ,pρ,single,axes⟩ := d.deletion w lt strict d.pieces
  obtain ⟨a,q,_⟩ := crossings d
  obtain ⟨B,pb,bd⟩ := d.bounded
  let χ := S.D p W
  let δ := ρ/16
  let κ := χ-δ
  let ξ := χ-1+ρ-δ
  let θ := χ+2*δ
  have pd : 0 < δ := by unfold δ; positivity
  have one := single κ 1 zero_le_one (sub_lt_self _ pd)
  have lines := axes ξ 1 zero_le_one (sub_lt_self _ pd)
  obtain ⟨c,pc,both⟩ := together q w one
    (fun _ j => line_allows d.carrier_stable w le_rfl j) lines
  let α := min (c/2) δ
  have small : α ≤ δ := min_le_right _ _
  have room : 2*θ-κ-ξ < 1-2*δ-α := by
    unfold κ ξ θ
    unfold δ at small ⊢
    linarith only [small,pρ]
  refine ⟨δ,α,pd,lt_min (half_pos pc) pd,fun R C γ pr pC pg => ?_⟩
  let M := 2*B+(R+(C+1))
  let P := pop E (1+(M+B))
  obtain ⟨L,early⟩ := both M (C+1+R) γ pg
  have prices := both_prices E P (Nat.cast_nonneg _) L
    ((min_le_left _ _).trans_lt (half_lt_self pc)) room
  obtain ⟨b₀,g⟩ := eventually_atTop.mp (Flight.common d w (lt_add_of_pos_right χ pd) pg)
  filter_upwards [early,prices,low_fee (χ:=χ) pd small C E,
    eventually_ge_atTop b₀,eventually_ge_atTop (0:ℝ)] with h cuts fees off hh ph u pu
  obtain ⟨b,s⟩ := zoom E ph
  obtain ⟨G,H,high,first,second⟩ := cuts u pu
  refine ⟨listed p S W u b (χ+δ),listed p S W u b θ,G ∩ H,listed_m ..,listed_m ..,
    first.measurable.inter second.1,?_,high,?_,?_⟩
  · simp only [label_iff s.scale]
    exact g b (by linarith only [hh,ph,s.low]) s.scale u pu
  · exact fun v => (off_rate d s pC W u (χ+δ) θ v).trans (off b s)
  exact fun m m' _ col =>
    (arc_rate d w lt s col pr pC pb bd first second θ).trans (fees b s m m')

end CutOverlaps.History.Junction
end
