import SeparatedIndicators.CappedIndicators

/-! Independent theorem and signature checks for the second supplement. -/

open SeparatedIndicators.Obstacle Finset
noncomputable section

#print target
#print energy
#print field
#print score
#print row
#print green
#print width
#print flat
#print allowed
#print action
#print exactMinimum

#check box_minimum
#check witness
#check gain
#check long_loss
#check terminal_mean
#check gap_mean
#check raised_price
#check tag_assignment
#check tag_gain
#check difference_bound
#check two_sources
#check flat_value
#check complete_minimum

example {t w z u b : ℝ} (h : w^2+2*w*t = 1)
    (hw : 0 ≤ w) (hu : u ≤ z) (hb : b ≤ t*z+(w+t)*u) :
    u^2+(b+w*(z-u))^2 ≤ z^2+b^2 :=
  cost_le h hw hu hb

example {n : ℕ} {t : ℝ} {α B z u : ℕ → ℝ}
    (ha : α 0 = 0) (han : α n = 0)
    (hf : ∀ i < n, z i = B i-α i+t*α (i+1))
    (hc : ∀ i < n, α (i+1)*(z (i+1)-t*z i) = (B i-1)*u i) :
    ∑ i ∈ range n, (B i*z i-(B i-1)*u i) = ∑ i ∈ range n, (z i)^2 :=
  witness ha han hf hc

example {x u θ : ℝ} (hx : 0 < x) (ht : 0 < θ) :
    Real.sqrt (1+x^2) ≤ 1+θ*max 0 (x-u) ↔
      u-x+(Real.sqrt (1+x^2)-1)/θ ≤ 0 :=
  terminal_iff hx ht

example {t : ℝ} {n : ℕ} {f z : ℕ → ℝ}
    (ht : 0 < t) (hl : t < 1) (hz : z 0 = 0) (hn : z n = 0)
    (hr : ∀ i, 0 < i → i < n →
      (1+t^2)*z i - t*(z (i-1)+z (i+1)) = f i) :
    ∀ i ≤ n, z i = ∑ j ∈ range n, f j*green t n j i :=
  inverse ht hl hz hn hr

example {X Y d u v ε : ℝ}
    (he : 0 ≤ ε) (hv : 0 ≤ v)
    (hu : u ≤ X+ε) (hw : v ≤ Y+ε)
    (hc : u-v ≤ d+ε) (ha : 0 < v → d-ε ≤ u-v)
    (hh : X ≤ u+ε ∨ (0 < v ∧ Y ≤ v+ε)) :
    |u+v-min (X+max 0 (X-d)) (2*Y+d)| ≤ 3*ε :=
  width_stability he hv hu hw hc ha hh

example (n : ℕ) {δ h : ℝ} (hd : 0 < δ) (hh : 0 < h) :
    (δ*(↑(n^2/4 : ℕ) : ℝ) ≤ 2*h ∧
      exactMinimum n δ h (2*δ*n*h-δ^2*n*((n:ℝ)^2-1)/12)) ∨
    (2*h < δ*(↑(n^2/4 : ℕ) : ℝ) ∧
      ∃ m : ℕ, 0 < m ∧ 2*m ≤ n ∧
        δ*m*((m:ℝ)-1) < 2*h ∧ 2*h ≤ δ*m*((m:ℝ)+1) ∧
        exactMinimum n δ h (2*δ*m*h+2*h^2/m-δ^2*m*((m:ℝ)^2-1)/6)) :=
  complete_minimum n hd hh
