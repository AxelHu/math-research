import ThreeIndicators

/-! Independent statement and definition checks for Theorem 1,
Proposition 5 and the addendum. -/

open ThreeIndicators MeasureTheory

#print gain
#print chi
#print penalty
#print rootIntegral
#print Allocation
#print assignments
#print ratio
#print attainable
#print K
#print regions
#print optimal
#print clock
#print block
#print gamma
#print delta
#print lineLoss

#check exact_calculation
#check valid_sound
#check polynomial_residual
#check polynomial_strict
#check majorant_bound
#check majorant_strict
#check clock_eq
#check clock_bound
#check clock_strict
#check integral_score
#check assignment_maximum
#check optimal_supremum
#check probability_witness
#check equal_height_maximum
#check K_equal
#check K_arbitrary
#check line_estimates
#check gamma_best
#check delta_best

variable {x y z : ℝ}

example : gain = 63+6*Real.sqrt 3-18*Real.sqrt 2-18*Real.sqrt 6 ∧
    chi = (102*Real.sqrt 2+78*Real.sqrt 6-270-37*Real.sqrt 3)/12 := by
  have h : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [h]
  unfold gain chi
  constructor <;> ring

example (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x) :
    3*K x y z ≤ gain - chi*((1-y/x)^2+(1-y/x)*(1-z/y)+(1-z/y)^2) :=
  K_bound hz hyz hxy

example (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x) (hne : z < x) :
    3*K x y z < gain - chi*((1-y/x)^2+(1-y/x)*(1-z/y)+(1-z/y)^2) :=
  K_strict hz hyz hxy hne

example (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    K x y z ≤ gain/3 ∧ (K x y z = gain/3 ↔ x = y ∧ y = z) :=
  K_arbitrary hx hy hz

example : IsGreatest {c : ℝ | ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x →
    clock x y z ≤ gain - c*((1-y/x)^2+(1-y/x)*(1-z/y)+(1-z/y)^2)} chi :=
  clock_best

example {u : ℝ} (hu : 0 ≤ u) :
    gamma*u^3-delta*u^4 ≤ (gain-clock (1+u) 1 1)*(1+u)^2-chi*u^2 ∧
    (gain-clock (1+u) 1 1)*(1+u)^2-chi*u^2 ≤ gamma*u^3 ∧
    (gain-clock (1+u) 1 1)*(1+u)^2-chi*u^2 ≤ gamma*u^3-delta*u^4+10*u^5 :=
  line_estimates hu

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {T U V : Set Ω}

example (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hd : 0 < sSup (assignments μ x y z T U V)) :
    3*ratio μ x y z T U V = gain ↔
      x = y ∧ y = z ∧ ∃ k > 0, regions μ T U V =
        ⟨k*g₃,k*g₃,k*g₃,k*(g₂-g₃),k*(g₂-g₃),k*(g₂-g₃),k*(g₁-2*g₂+g₃)⟩ :=
  measurable_rigidity hz hyz hxy hT hU hV hd

section General

open ThreeIndicators.Priority

#print Priority.weight
#print Priority.alternating
#print Priority.coefficient
#print Priority.edges
#print Priority.remaining
#print Priority.event
#print Priority.objective
#print Priority.spend
#print Priority.costs
#check Priority.integral_expansion
#check Priority.expected_spend
#check Priority.weighted_holder
#check Priority.priority_bound

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α]
variable {A : ι → Set Ω} {q : ℝ} {w h : ι → ℝ} {ρ : α → ℝ} {π : α → Equiv.Perm ι}

example (hq : 1 < q) (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i)
    (hA : ∀ i, MeasurableSet (A i)) (hρ : ∀ a, 0 ≤ ρ a) (hs : ∑ a, ρ a = 1)
    (hπ : ∀ e ∈ Priority.edges ι, 0 < Priority.event ρ π e)
    (hd : 0 < sSup (Priority.costs μ q h A)) :
    let p := q/(q-1)
    ((∫ ω, (∑ i : ι, (A i).indicator (fun _ => w i*h i) ω)^p⁻¹ ∂μ)^q /
      sSup (Priority.costs μ q h A))^((q-1)⁻¹) ≤
      ∑ e ∈ Priority.edges ι, |Priority.coefficient q w h e|^p / (Priority.event ρ π e)^(p-1) :=
  Priority.priority_bound hq hw hh hA hρ hs hπ hd

end General
