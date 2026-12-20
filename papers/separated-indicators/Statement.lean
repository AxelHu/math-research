import SeparatedIndicators

/-! Separate statement checks for the original measurable upper bound,
the block and threshold tests, and the finite assignment duality. -/

open SeparatedIndicators ThreeIndicators.Priority Finset MeasureTheory
noncomputable section

#print price
#print merge
#print lastBlock
#print separated
#print natural
#print tailWeight
#print ordered
#print cutoff
#print balanced
#print slot
#print mixture
#print support
#print row
#print expense
#print gradient

#check criterion
#check block_strict
#check safe_of_cutoff
#check projected_upper
#check projected_value
#check tied_delta
#check two_pool_loss
#check adjacent_capacity
#check mixture_sum
#check marginal
#check no_conflict
#check support_bound
#check active_support

variable {q p M u : ℝ} {ι κ α Ω : Type*} [Fintype ι] [Fintype κ] [Fintype α]

example {a b c : Layer} {xs : List Layer} (hq : 1 < q)
    (ht : separated q a (b::c::xs)) :
    price q (lastBlock a (b::c::xs)) < natural q a (b::c::xs) :=
  block_strict hq ht

example (hpq : p.HolderConjugate q) (hu : 0 < u) (hM : 0 < M) :
    (u+(M*u)^q⁻¹)^q ≤ u+((M*u)^q⁻¹)^q ↔
      u ≤ ((1+M)^q⁻¹-M^q⁻¹)^p :=
  cutoff_iff hpq hu hM

example [LinearOrder ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : ι → Set Ω} {w h : ι → ℝ} (hpq : p.HolderConjugate q)
    (hw : ∀ i, 0 < w i) (hh : ∀ i, 0 < h i) (hT : ∀ i, MeasurableSet (T i))
    (hd : 0 < sSup (costs μ q h T)) :
    ((∫ ω, (∑ i, (T i).indicator (fun _ => w i*h i) ω)^p⁻¹ ∂μ)^q /
      sSup (costs μ q h T))^((q-1)⁻¹) ≤
    ∑ i, (∑ j ∈ univ.filter (fun j => i ≤ j), w j*h j) / h i :=
  ordered_bound hpq hw hh hT hd

example {A : α → κ → ι → ℝ} {c x : ι → ℝ} {P : ℝ}
    (hpq : p.HolderConjugate q) (hP : 0 ≤ P) (hA : ∀ a j i, 0 ≤ A a j i)
    (hx : ∀ i, 0 ≤ x i) (hl : ∑ i, x i*c i = P)
    (hb : ∀ a, expense q (A a) x ≤ P) :
    (∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → ∃ a,
      ∑ i, z i*c i ≤ P^p⁻¹ * (∑ j, (∑ i, A a j i*z i)^q)^q⁻¹) ↔
    ∃ (δ : Type) (_ : Fintype δ) (π : δ → ℝ) (a : δ → α),
      (∀ k, 0 ≤ π k) ∧ ∑ k, π k = 1 ∧
      (∀ k, ∑ j, (∑ i, A (a k) j i*x i)^q = P) ∧
      ∀ i, c i ≤ ∑ k, π k*∑ j, A (a k) j i*(∑ i', A (a k) j i'*x i')^(q-1) :=
  controls_iff hpq hP hA hx hl hb
