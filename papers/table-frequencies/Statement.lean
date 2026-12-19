import TableFrequencies

/-! Independent checks of the main mathematical interfaces.
Run after building the library. No proof module imports this file. -/

open TableFrequencies

#check plane_identity
#check plane_lower
#check curvature_nonneg
#check second_difference
#check combine_moments
#check bias_pos
#check bias_strict
#check failure_sandwich
#check coincident_order

example {ι : Type*} [Fintype ι] {a c : ι → ℝ} {r t u : ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (he : equation c r u = 0) :
    plane a c r t ≤ scale a r t * u :=
  plane_lower ha hc hr ht hu he

example {l m H a b : ℝ} (hl : 0 ≤ l) (hm : l < m)
    (hH : 0 ≤ H) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < H + (l^2+l+1)*(a+2*b)/18 ∧
      H + (l^2+l+1)*(a+2*b)/18 < H + (m^2+m+1)*(a+2*b)/18 :=
  ⟨bias_pos hl hH ha hb, bias_strict H hl hm ha hb⟩

section
open TableFrequencies.Grid

#print row
#print charge
#print coarse
#print Controlled
#print Band
#print winners
#print shifts
#check mem_shifts
#check checked_spacing
#check Band.nearby
#check seven
#check seven_from_tests
#check seven_from_order
#check seven_from_band

example {b : Point} {f : Point → Point}
    (hx : Controlled (fun v => (row v).x) (fun v => (f v).x) sameX b.x)
    (hy : Controlled (fun v => (row v).y) (fun v => (f v).y) sameXY b.y)
    (hz : Controlled (fun v => (row v).z) (fun v => (f v).z) sameXYZ b.z)
    (hj : charge f origin ≤ 4)
    (hmin : ∀ v, Grid.Small v → charge f origin ≤ charge f v) :
    charge f origin ≤ 3 ∧
      (shifts.filter fun v => decide (charge f v = charge f origin)).length ≤ 7 :=
  seven_from_band (b := b) ⟨hx,hy,hz⟩ hj hmin

end

#print UniformFrequency
#print wordAt
#print strip
#print predicted
#print gaps
#check UniformFrequency.bounded_gaps
#check word_frequency_transfer
#check frequency_from_strips
#check disagreement_strip
#check coded_frequencies

example {ι σ : Type*} {d : ℕ} {g : ℕ → (ι → ℕ) → σ} {D : ι → ℕ → ℝ}
    {J : ι → ℕ → ℕ} {word : Fin d → σ} {ρ C : ℝ} {N : ℕ}
    (h : ∀ t, N ≤ t → ∀ i,
      predicted (D i t-C/t) ≤ J i t ∧ J i t ≤ predicted (D i t))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ δ μ : ℝ,
      0 < δ ∧ μ ≤ ε ∧ UniformFrequency (strip (gaps D) δ) μ)
    (hy : UniformFrequency (wordAt (model g D) word) ρ) (hp : 0 < ρ) :
    UniformFrequency (wordAt (encode g J) word) ρ ∧
    ∃ L : ℕ, ∀ m : ℕ, ∃ t < L, wordAt (encode g J) word (m+t) := by
  have hw := coded_frequencies h hf hy
  exact ⟨hw,hw.bounded_gaps hp⟩
