import OptimalGrids

/-! The exact types of five interfaces. The finite heat estimate takes
the rectangle selection and kernel smoothness bound as inputs. -/

open OptimalGrids Finset

example {ι : Type*} [Fintype ι] (T : Equiv.Perm ι) (u : ℕ → ι → ℝ) (h₀ : ∀ j, u 0 j = 0) (N : ℕ) :
    (∑ i ∈ range N, l2sq (accel T (u (i+1)))) ≤
      64 * ∑ i ∈ range N, l2sq (forcing T (u i) (u (i+1))) :=
  heat_square T u h₀ N

example {Ω Ξ ι : Type*} [DecidableEq Ω] [Fintype Ω] [DecidableEq Ξ] [Fintype Ξ]
    (K : Ξ → Ω → ℝ) (f : Ω → ℝ)
    (h₂ : ∀ g, l2sq (act K g) ≤ 64*l2sq g)
    {v A H : ℝ} (hv : 0 < v) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (J : Finset ι) (B : ι → Finset Ω) (E : Finset Ξ) (r : ι → Ω)
    (hdis : (J : Set ι).PairwiseDisjoint B)
    (hlow : ∀ i ∈ J, v*(B i).card ≤ weight (B i) f)
    (hhigh : ∀ i ∈ J, weight (B i) f ≤ 8*v*(B i).card)
    (ho : ∀ x ∉ J.biUnion B, |f x| ≤ v)
    (hsize : (E.card:ℝ) ≤ A * ∑ i ∈ J, ((B i).card:ℝ))
    (hker : ∀ i ∈ J, ∀ y ∈ B i, ∑ x ∈ univ \ E, |K x y-K x (r i)| ≤ H) :
    v * ((univ.filter fun x => v < |act K f x|).card : ℝ) ≤
      (A+2048+4*H) * weight univ f :=
  weak_estimate K f h₂ hv hA hH J B E r hdis hlow hhigh ho hsize hker

example {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x)
    {E : ℂ} (hE : ‖E‖ = 1) (he : E^2 = 1)
    (P : ℕ) (z : Ω → ℂ) (hz : ∀ x ∈ s, ‖z x‖ = 1)
    {C D : ℝ}
    (hheat : ∀ v > 0, v * tail s w (lapSize P ∘ z) v ≤ C * D)
    (hcost : ∑ x ∈ s, w x * energy P E (z x ^ (P+1)) ≤ 3 * D)
    {v : ℝ} (hv : 0 < v) :
    v * tail s w (divisionDist P ∘ z) v ≤ (C/2 + 21) * D :=
  division_tail hw hE he P z hz hheat hcost hv

example {a : ℝ} (ha : 0 < a) {n : ℕ} {X Y : ℕ → ℕ → ℝ}
    (h₀ : ∀ j ≤ n, |X 0 j - Y 0 j| ≤ 1)
    (hc : ∀ i j, i+j < n → carry a X i j = carry a Y i j) :
    |X n 0 - Y n 0| ≤ (2/a)^n :=
  cone_diameter ha h₀ hc

example {h s r j : ℕ} (hs : 0 < s) (hh : r+s=h) (hj : j<h) :
    r*j/h = r*(j+1)/h ↔ ∃ l < s, h*l/s = j :=
  double_cell hs hh hj

#check OptimalGrids.drift
#check OptimalGrids.heat_defect
#check OptimalGrids.phase_recovery
#check OptimalGrids.cancel_kernel
#check OptimalGrids.coded_grid
#check OptimalGrids.corrected_gibbs
#check OptimalGrids.haar_cap
#check OptimalGrids.contact_budget
#check OptimalGrids.rational_limit
#check OptimalGrids.aligned_count
#check OptimalGrids.aligned_label
#check OptimalGrids.aligned_node
#check OptimalGrids.separated_pairs

#print axioms OptimalGrids.heat_square
#print axioms OptimalGrids.weak_estimate
#print axioms OptimalGrids.division_tail
#print axioms OptimalGrids.cone_diameter
#print axioms OptimalGrids.double_cell
