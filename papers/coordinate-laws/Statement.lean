import CoordinateLaws

#check CoordinateLaws.prob_sum
#check CoordinateLaws.entropy_eq
#check CoordinateLaws.pressure_eq
#check CoordinateLaws.extract
#check CoordinateLaws.extract_infinity
#check CoordinateLaws.row_extraction
#check CoordinateLaws.row_infinity
#check CoordinateLaws.rowError_vanish
#check CoordinateLaws.moment_abel
#check CoordinateLaws.extract_threshold
#check CoordinateLaws.threshold_zero
#check CoordinateLaws.threshold_one
#check CoordinateLaws.optimal_order
#check CoordinateLaws.realize_counts
#check CoordinateLaws.sharp_row_extraction

#print CoordinateLaws.counts
#print CoordinateLaws.entropy
#print CoordinateLaws.prob
#print CoordinateLaws.score
#print CoordinateLaws.pressure
#print CoordinateLaws.scoreInfinity
#print CoordinateLaws.line
#print CoordinateLaws.limitLine
#print CoordinateLaws.rowError
#print CoordinateLaws.threshold

#check CoordinateLaws.Optimal.improve
#check CoordinateLaws.Optimal.cap_improves
#check CoordinateLaws.Optimal.prefix_improves
#check CoordinateLaws.Optimal.strict_gain
#check CoordinateLaws.Optimal.optimal_cap
#check CoordinateLaws.Optimal.optimal_prefix
#check CoordinateLaws.Optimal.optimal_shape
#check CoordinateLaws.Optimal.finite_maximum
#check CoordinateLaws.Optimal.exact_loss
#check CoordinateLaws.Optimal.row_difference
#check CoordinateLaws.Optimal.optimal_rows
#check CoordinateLaws.Optimal.exact_rows

#print CoordinateLaws.Optimal.gain
#print CoordinateLaws.Optimal.cutoff
#print CoordinateLaws.Optimal.fullPrefix
#print CoordinateLaws.Optimal.cap
#print CoordinateLaws.Optimal.candidate
#print CoordinateLaws.Optimal.levels
#print CoordinateLaws.Optimal.Feasible
#print CoordinateLaws.Optimal.Maximizes
#print CoordinateLaws.Optimal.logValue
#print CoordinateLaws.Optimal.value

#check CoordinateLaws.Optimal.slope_mono
#check CoordinateLaws.Optimal.left_vertex
#check CoordinateLaws.Optimal.right_vertex
#check CoordinateLaws.Optimal.gap_step
#check CoordinateLaws.Optimal.loss_value
#check CoordinateLaws.Optimal.vertex_dominates
#check CoordinateLaws.Optimal.worst_order
#check CoordinateLaws.Optimal.vertices_le_pool
#check CoordinateLaws.Optimal.pool_le_rows
#check CoordinateLaws.Optimal.vertices_le_rows
#check CoordinateLaws.Optimal.strictly_dominated
#check CoordinateLaws.Optimal.loss_zero
#check CoordinateLaws.Optimal.loss_one
#check CoordinateLaws.Optimal.every_worst_order

#print CoordinateLaws.Optimal.pool
#print CoordinateLaws.Optimal.crossing
#print CoordinateLaws.Optimal.Critical
#print CoordinateLaws.Optimal.vertices
#print CoordinateLaws.Optimal.gap
#print CoordinateLaws.Optimal.loss
#print CoordinateLaws.Optimal.Unequal

section
open CoordinateLaws CoordinateLaws.Optimal

#check CoordinateLaws.Optimal.leadsBelow_iff
#check CoordinateLaws.Optimal.GapFit.last_test
#check CoordinateLaws.Optimal.GapFit.block
#check CoordinateLaws.Optimal.GapFit.sandwich
#check CoordinateLaws.Optimal.GapFit.nine_tests
#check CoordinateLaws.Optimal.tail_surcharge
#check CoordinateLaws.Optimal.stability_budget
#check CoordinateLaws.Optimal.four_rigidity
#print CoordinateLaws.Optimal.LeadsBelow
#print CoordinateLaws.Optimal.Separated
#print CoordinateLaws.Optimal.GapFit
#print CoordinateLaws.Optimal.missingCaps
#print CoordinateLaws.Optimal.penalty
#print CoordinateLaws.Optimal.fourDeviation
#print CoordinateLaws.Optimal.tailCost

example {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℕ} {k : ℕ}
    (hc : ∀ i, 0 < c i) (hk : k ∈ levels c) :
    (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ q : ℝ, a < q → q < b → ∀ d, Maximizes q c d ↔ d = cap c k) ↔
    (∀ j ∈ levels c, k < j → 0 < secant (capLog c) (capEntropy c) k j ∧
      ∀ i ∈ levels c, i < k →
        secant (capLog c) (capEntropy c) i k < secant (capLog c) (capEntropy c) k j) :=
  leadsBelow_iff hc hk

example {D : ℕ → ℕ → ℝ} {L : ℕ} {d ε : ℝ} (hL : 9 ≤ L) (hd : d + ε ≤ 7)
    (h : ∀ l ∈ Finset.Icc 1 L, ∀ j ∈ Finset.Icc 1 l, ∃ C : ℝ, 0 < C ∧
      |D l j / C - ((l : ℝ) - d + (1 - (j : ℝ)) / 3)| < ε) :
    missingCaps D L = missingCaps D 9 :=
  GapFit.nine_tests h hL hd

example {α : Type*} {s : Finset α} {c : α → ℕ} {a : Fin 4 → ℕ} {p : Fin 4 → ℝ}
    {T N K B C η : ℝ} (hη : 0 < η) (hT : 1 ≤ T)
    (hc : ∀ i ∈ s, 1 ≤ (c i : ℝ) ∧ (c i : ℝ) ≤ T)
    (hlog : (B + C) / η < 1 + Real.log T) (hp : ∀ i, (B + C) / η < p i * T)
    (hnear : K * T - B ≤ N)
    (hstab : N ≤ K * T + C - η * (fourDeviation T a p + min T (tailCost T c s))) :
    s = ∅ ∧ ∀ i, 0 < a i ∧ |(a i : ℝ) - p i * T| ≤ (B + C) / η :=
  four_rigidity hη hT hc hlog hp hnear hstab

end

section
open CoordinateLaws CoordinateLaws.Optimal

#check CoordinateLaws.Optimal.cap_stationary_window
#check CoordinateLaws.Optimal.cap_one_advantage
#check CoordinateLaws.Optimal.cap_one_necessary
#check CoordinateLaws.Optimal.cap_one_exclusion
#print CoordinateLaws.Optimal.capProfile
#print CoordinateLaws.Optimal.stationaryOrder
#print CoordinateLaws.Optimal.capOneTest

variable {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℕ}

example {q : ℝ} {k : ℕ} (hq : 0 ≤ q) (hq' : q < 1) (hk : 0 < k) (ht : k < largest c)
    (hm : Maximizes q c (cap c k)) :
    |q / (1-q) - (Real.log k - meanLog (cap c k))| < 1 / (k : ℝ) ∧
    |q - stationaryOrder c k| < 1 / (k : ℝ) :=
  cap_stationary_window hq hq' hk ht hm

example {k : ℕ} (hc : ∀ i, 0 < c i) (hk : 1 < k) (ht : k < largest c)
    (h : capOneTest c k ≤ - (Real.log k / k)) : ¬ LeadsBelow c k :=
  cap_one_exclusion hc hk ht h

end

section
open CoordinateLaws CoordinateLaws.Optimal Classical

#check CoordinateLaws.Optimal.equal_slope_max
#check CoordinateLaws.Optimal.max_between
#check CoordinateLaws.Optimal.count_active
#check CoordinateLaws.Optimal.count_caps_upper
#check CoordinateLaws.Optimal.GapFit.separated_iff
#check CoordinateLaws.Optimal.GapFit.chain
#check CoordinateLaws.Optimal.regularGap.count
#check CoordinateLaws.Optimal.four_prefix_count
#check CoordinateLaws.Optimal.count_three_gaps
#check CoordinateLaws.Optimal.four_height_count
#check CoordinateLaws.Optimal.rounded_upper
#check CoordinateLaws.Optimal.rounded_budget
#check CoordinateLaws.Optimal.three_integers
#check CoordinateLaws.Optimal.inverse_offset_bound
#check CoordinateLaws.Optimal.Rounding.binary_lower
#check CoordinateLaws.Optimal.Rounding.Competitive.right
#check CoordinateLaws.Optimal.Rounding.Competitive.exchange
#check CoordinateLaws.Optimal.Rounding.Competitive.down
#check CoordinateLaws.Optimal.Rounding.move_inside
#check CoordinateLaws.Optimal.Rounding.BinaryModel.lower
#check CoordinateLaws.Optimal.Rounding.eight_reduction
#check CoordinateLaws.Optimal.Rounding.eight_and_three
#check CoordinateLaws.Optimal.Rounding.penalty_transport
#check CoordinateLaws.Optimal.Rounding.mem_choices
#check CoordinateLaws.Optimal.Rounding.eight_choices
#check CoordinateLaws.Optimal.Rounding.finite_rounding

#print CoordinateLaws.Optimal.activeLines
#print CoordinateLaws.Optimal.leadingCaps
#print CoordinateLaws.Optimal.properUpper
#print CoordinateLaws.Optimal.gapDelta
#print CoordinateLaws.Optimal.RecordStep
#print CoordinateLaws.Optimal.regularGap
#print CoordinateLaws.Optimal.skippedNine
#print CoordinateLaws.Optimal.orderedPrefixes
#print CoordinateLaws.Optimal.Rounding.first
#print CoordinateLaws.Optimal.Rounding.second
#print CoordinateLaws.Optimal.Rounding.third
#print CoordinateLaws.Optimal.Rounding.Binary
#print CoordinateLaws.Optimal.Rounding.Admits
#print CoordinateLaws.Optimal.Rounding.Ticket
#print CoordinateLaws.Optimal.Rounding.Competitive
#print CoordinateLaws.Optimal.Rounding.CountEq
#print CoordinateLaws.Optimal.Rounding.UpperPenalties
#print CoordinateLaws.Optimal.Rounding.LowerPenalties
#print CoordinateLaws.Optimal.Rounding.BinaryModel

variable {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℕ}

example (hc : ∀ i, 0 < c i) :
    (vertices c).card =
      ((pool c).filter fun d => ∃ q : ℝ, 0 < q ∧ ∀ e, Maximizes q c e ↔ e = d).card :=
  count_active hc

example {a b t : ℕ} (hc : ∀ i, 0 < c i)
    (hset : ∀ i, c i = a ∨ c i = b ∨ c i = t ∨ c i = largest c)
    (h₁ : regularGap c a b) (h₂ : regularGap c b t) (h₃ : regularGap c t (largest c))
    (horder : orderedPrefixes c b t) :
    (vertices c).card + (skippedNine c b).card + (skippedNine c t).card +
      (skippedNine c (largest c)).card = 4 + largest c - a :=
  four_height_count hc hset h₁ h₂ h₃ horder

example {N : ℤ} {x : ℝ} (hl : 2151/1000 ≤ (N : ℝ) - x)
    (hu : (N : ℝ) - x < 515/100) :
    N ∈ Finset.Icc ⌊x + 315/100⌋ (⌊x + 315/100⌋ + 2) :=
  three_integers hl hu


open CoordinateLaws.Optimal.Rounding

example {p q r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (a b c : ℤ) (i j k : ℕ), Binary a b c ∧
      2*(a : ℝ) + b + c + i + j + k ≤ 2*p+q+r+1849/1000 ∧
      Admits (a-p) (b-q) (c-r) i j k :=
  binary_lower hp hq hr

example {p q r x : ℝ} {a b c : ℤ} {i j k : ℕ} {N : ℤ → ℤ → ℤ → ℤ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hm : BinaryModel x p q r N) (he : CountEq x p q r a b c i j k (N a b c))
    (hpen : LowerPenalties p q r a b c i j k)
    (hmax : ∀ u v w, Binary u v w → N u v w ≤ N a b c) :
    2151/1000 ≤ (N a b c : ℝ)-x ∧
      ∃ u v w, Binary u v w ∧ N u v w = N a b c :=
  eight_reduction hp hq hr hm he hpen hmax

end

section
open CoordinateLaws.Optimal.Rounding

#check CoordinateLaws.Optimal.Rounding.row_tolerance
#check CoordinateLaws.Optimal.Rounding.scale_bound
#check CoordinateLaws.Optimal.Rounding.localize
#check CoordinateLaws.Optimal.Rounding.direct_cost
#check CoordinateLaws.Optimal.Rounding.candidateBox_card
#check CoordinateLaws.Optimal.Rounding.candidate_box
#check CoordinateLaws.Optimal.Rounding.direct_rounding
#print CoordinateLaws.Optimal.Rounding.radius
#print CoordinateLaws.Optimal.Rounding.tolerance
#print CoordinateLaws.Optimal.Rounding.RowBounds
#print CoordinateLaws.Optimal.Rounding.candidateBox

example {x y z i j k : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h : RowBounds x y z i j k (1/100000 + (|x| + |y| + |z|)/10000000))
    (hc : 2*x+y+z+i+j+k ≤ 1849/1000) :
    |x| + |y| + |z| < 10 ∧ tolerance x y z < 1/10000 ∧
    |x| < 4 ∧ |y| < 4 ∧ |z| < 4 ∧ RowBounds x y z i j k (1/10000) :=
  localize hi hj hk h hc

example {p q r t : ℝ} {N : ℤ → ℤ → ℤ → ℤ} {a b c : ℤ} {u v w : ℕ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hq : q ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hm : BinaryModel t p q r N)
    (he : CountEq t p q r a b c u v w (N a b c))
    (hmax : ∀ a' b' c', Binary a' b' c' → N a' b' c' ≤ N a b c)
    (hrows : RowBounds (a-p) (b-q) (c-r) u v w (tolerance (a-p) (b-q) (c-r))) :
    (a,b,c) ∈ candidateBox ∧ radius (a-p) (b-q) (c-r) < 10 ∧ u+v+w ≤ 4 ∧
    (∃ a' b' c', Binary a' b' c' ∧ N a' b' c' = N a b c) ∧
    N a b c ∈ Finset.Icc ⌊t+315/100⌋ (⌊t+315/100⌋+2) :=
  direct_rounding hp hq hr hm he hmax hrows

end
