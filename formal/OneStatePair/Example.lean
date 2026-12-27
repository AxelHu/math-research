import OneStatePair.PairRational
import OneStatePair.PairLine

/-!
# A rational system where finite decisions can differ
-/

/-! ## Entropy and dimension from a single row -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Alternating

variable {L : Bit → ℕ} (inj : Function.Injective L)
    (ph : ∀ i : Bit, ∀ᵐ x ∂noise, law.state (mark i x) = L i)
    {r : ℝ} (hr : 0 < r) (lt : r < 1) (rat : ∃ a : ℚ, (a:ℝ) = r)

def report (r : ℝ) (hr : 0 < r) (lt : r < 1) :=
  let S := (input r hr lt).system
  S.scheme (S.bottom law)

include inj ph rat in
theorem bits (i j : Bit) (m : ℕ) (ok : i + (m:Bit) = j) :
    (report r hr lt).free (ProbabilityTheory.cond law.μ (edge law (L i) (L j) m)) m = m := by
  subst j
  rw [condition rfl inj ph]
  exact word_bits law i m (active rfl inj ph _) (ends ph i m) hr lt rat

include rat in
theorem rate : (report r hr lt).rate = 1 := by
  obtain ⟨F,one,marking⟩ := phases law rfl
  have yes := active rfl one marking 0
  haveI := Rows.often yes yes
  apply tendsto_nhds_unique (Rows.conditional_rate (report r hr lt) yes yes)
  apply tendsto_const_nhds.congr'
  filter_upwards [Rows.live law (F 0) (F 0),
    (Rows.large law (F 0) (F 0)).eventually (eventually_gt_atTop (0:ℕ))] with m h hm
  have ok : 0 + (m:Bit) = 0 := by
    by_contra no
    rw [mass rfl one marking, if_neg no] at h
    exact lt_irrefl _ h
  change 0 < m at hm
  rw [bits one marking hr lt rat 0 0 m ok,div_self (by positivity)]

theorem exponent : Trip.chi law (input r hr lt).system.ρ = Real.log r⁻¹ := by
  change (∫ _ : Path Letter, -Real.log r ∂law.μ) = _
  rw [integral_const, probReal_univ, one_smul, Real.log_inv]

include rat in
theorem dimension :
    Ball.Hausdorff ((input r hr lt).system.measure law) (min 1 (Real.log 2 / Real.log r⁻¹)) := by
  let g := input r hr lt
  let S := g.system
  let T := S.bottom law
  let D := S.relative T
  have dim : Ball.Hausdorff (S.measure law) D := (g.compatible law).exact
  obtain ⟨F,one,marking⟩ := phases law rfl
  have yes := active rfl one marking 0
  have least : IsLeast (S.scores T (F 0)) D := ((g.compatible law).relative T _ yes).1
  have h := short_value yes (line_bound T _) least
  change D = min 1 ((report r hr lt).rate * factor law (input r hr lt).system) at h
  rw [rate hr lt rat,one_mul,factor,exponent] at h
  rw [←h]
  exact dim

end CutOverlaps.History.Junction.Witness.Windows.Alternating
end

/-! ## Exact triangular average at width two -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Alternating

variable {L : Bit → ℕ} (inj : Function.Injective L)
    (ph : ∀ i : Bit, ∀ᵐ x ∂noise, law.state (mark i x) = L i)
    {r : ℝ} (hr : 0 < r) (lt : r < 1) (rat : ∃ a : ℚ, (a:ℝ) = r)

include inj ph rat in
theorem weighted_bits (i j : Bit) (m : ℕ) :
    row (report r hr lt) (L i) (L j) m =
      if i + (m:Bit) = j then (m:ℝ)/2 else 0 := by
  change Rows.mass law (L i) (L j) m *
    (report r hr lt).free (ProbabilityTheory.cond law.μ (edge law (L i) (L j) m)) m = _
  rw [mass rfl inj ph]
  split
  · rename_i ok
    rw [bits inj ph hr lt rat i j m ok]
    ring
  · exact zero_mul _

include inj ph rat in
theorem width_two (i j : Bit) (n : ℕ) :
    mean (report r hr lt) (L i) (L j) n 2 = ((n:ℝ)+2)/4 := by
  simp only [mean,pairs,Finset.sum_product,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,length,weighted_bits inj ph hr lt rat]
  simp only [Nat.sub_zero,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
    Nat.cast_ofNat,show 2 - 1 = (1:ℕ) by decide]
  generalize (n : Bit) = k
  have a : ∀ i j k : Bit, i + (2 + k + 0) = j ↔ i + k = j := by decide
  have b : ∀ i j k : Bit, i + (1 + k + 1) = j ↔ i + k = j := by decide
  have c : ∀ i j k : Bit, i + (2 + k + 1) = j ↔ i + k ≠ j := by decide
  have d : ∀ i j k : Bit, i + (1 + k + 0) = j ↔ i + k ≠ j := by decide
  simp only [a,b,c,d]
  by_cases h : i+k=j
  · simp [h]
    ring
  · simp [h]
    ring

include inj ph rat in
theorem read_two (i j : Bit) (n : ℕ) :
    reading (report r hr lt) (L i) (L j) n 2 = ((n:ℝ)+2)/n := by
  rw [reading,width_two inj ph hr lt rat,share,marginal rfl inj ph,marginal rfl inj ph]
  ring_nf

end CutOverlaps.History.Junction.Witness.Windows.Alternating
end

/-! ## The first and second scores -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Alternating

variable {L : Bit → ℕ} (inj : Function.Injective L)
    (ph : ∀ i : Bit, ∀ᵐ x ∂noise, law.state (mark i x) = L i)
    {r : ℝ} (hr : 0 < r) (lt : r < 1) (rat : ∃ a : ℚ, (a:ℝ) = r)

include rat in
theorem distinct :
    let S := (input r hr lt).system
    S.bottom law ≠ entire law S := by
  obtain ⟨F,one,marking⟩ := phases law rfl
  have h := weighted_bits one marking hr lt rat 0 1 1
  dsimp only
  intro eq
  unfold report at h
  dsimp only at h
  rw [eq,row_entire] at h
  norm_num at h

include inj ph rat in
theorem exact_row (i j : Bit) (m : ℕ) (hm : 0 < m) (ok : i + (m:Bit) = j) :
    let S := (input r hr lt).system
    let T := S.bottom law
    let q := Rows.single law (L i) (L j)
    let a := Real.log 2 / Real.log r⁻¹
    q.first (L i) (L j) T m = min 1 a ∧
      q.second (L i) (L j) T m = max 1 a := by
  let S := (input r hr lt).system
  let T := S.bottom law
  let q := Rows.single law (L i) (L j)
  have yes := active rfl inj ph i
  have pos : 0 < Rows.mass law (L i) (L j) m := by
    rw [mass rfl inj ph,if_pos ok]
    norm_num
  have a : q.price (L i) (L j) T T m = Real.log 2 / Real.log r⁻¹ := by
    rw [show q = Rows.single law (L i) (L j) from rfl,Rows.one_price _ _ _ _ hm,
      sub_self,zero_add,Rows.read_eq _ pos]
    change (report r hr lt).free _ _ / _ * factor law (input r hr lt).system = _
    rw [bits inj ph hr lt rat i j m ok,div_self (by positivity),one_mul,factor,exponent]
  change q.first _ _ T _ = _ ∧ q.second _ _ T _ = _
  rw [Schedule.first,Schedule.second,short_first yes (line_bound T _) _ _ _ (q.nonneg m),
    short_second yes (line_bound T _) (distinct hr lt rat) _ _ _ (q.nonneg m)]
  exact ⟨congrArg (min 1) a,congrArg (max 1) a⟩

include inj ph rat in
theorem exact_window (i j : Bit) (n : ℕ) :
    let S := (input r hr lt).system
    let T := S.bottom law
    let a := ((n:ℝ)+2)/n * (Real.log 2 / Real.log r⁻¹)
    score (L i) (L j) T T n 2 = a ∧
      firstScore (L i) (L j) T n 2 = min 1 a ∧
      secondScore (L i) (L j) T n 2 = max 1 a := by
  let S := (input r hr lt).system
  let T := S.bottom law
  have yes := active rfl inj ph i
  have nn : 0 ≤ share law (L i) (L j) * n :=
    mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (Nat.cast_nonneg _)
  have h : score (L i) (L j) T T n 2 = ((n:ℝ)+2)/n * (Real.log 2 / Real.log r⁻¹) := by
    rw [score,sub_self,zero_add]
    change reading (report r hr lt) _ _ _ _ * factor law (input r hr lt).system = _
    rw [read_two inj ph hr lt rat,factor,exponent]
  refine ⟨h,?_⟩
  rw [firstScore,secondScore,short_first yes (line_bound T _) _ _ _ nn,
    short_second yes (line_bound T _) (distinct hr lt rat) _ _ _ nn]
  exact ⟨congrArg (min 1) h,congrArg (max 1) h⟩

end CutOverlaps.History.Junction.Witness.Windows.Alternating
end

/-! ## No uniform finite threshold -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal Fin.CommRing
namespace CutOverlaps.History.Junction.Witness.Windows.Alternating

variable {L : Bit → ℕ} (inj : Function.Injective L)
    (ph : ∀ i : Bit, ∀ᵐ x ∂noise, law.state (mark i x) = L i)
    {r : ℝ} (hr : 0 < r) (lt : r < 1) (rat : ∃ a : ℚ, (a:ℝ) = r)

include inj ph rat in
theorem combine (i : Bit) (m : ℕ) :
    row (report r hr lt) (L i) (L 0) m + row (report r hr lt) (L i) (L 1) m = (m:ℝ)/2 := by
  rw [weighted_bits inj ph hr lt rat,weighted_bits inj ph hr lt rat]
  generalize i + (m:Bit) = j
  fin_cases j <;> simp

private theorem length_sum (n w : ℕ) :
    (∑ u ∈ pairs w, (length n w u : ℝ)) = (w:ℝ)^2 * (n+w) := by
  have e : (∑ u ∈ pairs w, (length n w u.swap : ℝ)) =
      ∑ u ∈ pairs w, (length n w u : ℝ) := by
    simp only [pairs,Finset.sum_product,Prod.swap_prod_mk]
    rw [Finset.sum_comm]
  have two : (∑ u ∈ pairs w, (length n w u : ℝ)) +
      (∑ u ∈ pairs w, (length n w u.swap : ℝ)) = (w:ℝ)^2 * (2*(n+w)) := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _u ∈ pairs w, (2:ℝ)*(n+w) := by
        apply Finset.sum_congr rfl
        rintro ⟨a,b⟩ h
        simp only [pairs,Finset.mem_product,Finset.mem_range] at h
        dsimp only [length]
        exact_mod_cast (show w-a+n+b+(w-b+n+a) = 2*(n+w) by omega)
      _ = _ := by simp [pairs,pow_two]
  rw [e] at two
  linarith only [two]

include inj ph rat in
theorem total_reading (i : Bit) (n w : ℕ) (hw : 0 < w) :
    reading (report r hr lt) (L i) (L 0) n w + reading (report r hr lt) (L i) (L 1) n w =
      2 * (((n:ℝ)+w)/n) := by
  simp only [reading,share,marginal rfl inj ph,mean]
  rw [←add_div,←add_div,←Finset.sum_add_distrib]
  simp only [combine inj ph hr lt rat,←Finset.sum_div,length_sum]
  have pw : (w:ℝ) ≠ 0 := by positivity
  by_cases hn : n = 0
  · simp [hn]
  field_simp

theorem late_ratio (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    let x := 2 + (n:ℝ)⁻¹
    1 < x ∧ Real.log 2 / Real.log x < 1 ∧ 1 < ((n:ℝ)+w)/n * (Real.log 2 / Real.log x) := by
  have npos : (0:ℝ) < n := by positivity
  have h : 2 < 2 + (n:ℝ)⁻¹ := by simp [npos]
  have big : 1 < 2 + (n:ℝ)⁻¹ := by linarith
  have log := Real.log_pos big
  refine ⟨big, (div_lt_one log).mpr (Real.log_lt_log (by norm_num) h),?_⟩
  have half := Real.log_lt_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num) (by norm_num)
  rw [Real.log_inv] at half
  have step := Real.log_le_sub_one_of_pos (show 0 < (2+(n:ℝ)⁻¹)/2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at step
  have cost : Real.log (2+(n:ℝ)⁻¹) - Real.log 2 < Real.log 2 / n := by
    apply step.trans_lt
    field_simp
    linarith only [half]
  have wpos : 1 ≤ (w:ℝ) := by exact_mod_cast hw
  have raw := cost.trans_le
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le wpos) npos.le)
  rw [←mul_div_assoc,lt_div_iff₀ log,one_mul]
  rw [div_mul_eq_mul_div,lt_div_iff₀ npos]
  linarith only [(lt_div_iff₀ npos).mp raw]

include inj ph rat in
theorem high_window (i : Bit) (n w : ℕ) (hw : 0 < w)
    (bad : 1 < ((n:ℝ)+w)/n * (Real.log 2 / Real.log r⁻¹)) :
    let S := (input r hr lt).system
    let T := S.bottom law
    ∃ j : Bit, 1 < score (L i) (L j) T T n w ∧
      firstScore (L i) (L j) T n w = 1 ∧ 1 < secondScore (L i) (L j) T n w := by
  let S := (input r hr lt).system
  let T := S.bottom law
  have price (j : Bit) : score (L i) (L j) T T n w =
      reading (report r hr lt) (L i) (L j) n w * (Real.log 2 / Real.log r⁻¹) := by
    rw [score,sub_self,zero_add,factor]
    unfold S
    rw [exponent]
    rfl
  have large : ∃ j : Bit, 1 < score (L i) (L j) T T n w := by
    have sum : 2 < score (L i) (L 0) T T n w + score (L i) (L 1) T T n w := by
      rw [price,price,←add_mul,total_reading inj ph hr lt rat i n w hw,mul_assoc]
      linarith only [bad]
    by_contra! small
    linarith only [sum,small 0,small 1]
  obtain ⟨j,big⟩ := large
  have nn : 0 ≤ share law (L i) (L j) * n :=
    mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) (Nat.cast_nonneg _)
  have yes := active rfl inj ph i
  refine ⟨j,big,?_⟩
  rw [firstScore,secondScore,short_first yes (line_bound T _) _ _ _ nn,
    short_second yes (line_bound T _) (distinct hr lt rat) _ _ _ nn]
  exact ⟨min_eq_left big.le,big.trans_le (le_max_right _ _)⟩

theorem unique_minimum {r : ℝ} (hr : 0 < r) (lt : r < 1)
    (rat : ∃ a : ℚ, (a:ℝ) = r) (low : Real.log 2 / Real.log r⁻¹ < 1)
    {s : ℕ} (hs : s ∈ law.active) :
    let S := (input r hr lt).system
    let T := S.bottom law
    value s T T = Real.log 2 / Real.log r⁻¹ ∧ value s T T < 1 ∧
    ∀ W, T ≤ W → W ≠ T → 1 ≤ value s T W := by
  let S := (input r hr lt).system
  let T := S.bottom law
  have base : value s T T = Real.log 2 / Real.log r⁻¹ := by
    rw [value_eq,sub_self,zero_add]
    change (report r hr lt).rate * factor law (input r hr lt).system = _
    rw [rate hr lt rat,one_mul,factor,exponent]
  refine ⟨base,base.trans_lt low,?_⟩
  intro W tw ne
  have plus : (height s T : ℝ) + 1 ≤ height s W := by
    exact_mod_cast height_strict hs (lt_of_le_of_ne tw ne.symm)
  rw [value_eq]
  linarith only [plus,mul_nonneg (rate_nn (S.scheme W)) (factor_pos law S).le]

/-- For any chosen finite width and central length there is a rational
contraction where a strict finite window decision is opposite to the
single-row decision at every admissible positive length. For n ≥ 2 the
whole alphabet is free of exact overlaps at equal length. -/
theorem reversal (n w : ℕ) (hn : 0 < n) (hw : 0 < w) :
    ∃ (r : ℝ) (hr : 0 < r) (lt : r < 1), r = (2 + (n:ℝ)⁻¹)⁻¹ ∧ (∃ a : ℚ, (a:ℝ) = r) ∧
    let S := (input r hr lt).system
    let T := S.bottom law
    let a := Real.log 2 / Real.log r⁻¹
    a < 1 ∧ Ball.Hausdorff (S.measure law) a ∧
    (∀ s ∈ law.active, value s T T = a ∧ value s T T < 1 ∧
      ∀ W, T ≤ W → W ≠ T → 1 ≤ value s T W) ∧
    (2 ≤ n → ∀ (m : ℕ) (x y : Path Letter) (z : ℝ),
      points S.f (chunk m x) z = points S.f (chunk m y) z → block 0 m x = block 0 m y) ∧
      ∃ L : Bit → ℕ, Function.Injective L ∧
        (∀ i : Bit, ∀ᵐ x ∂noise, law.state (mark i x) = L i) ∧
        (∀ i j : Bit, ∀ m : ℕ, Rows.mass law (L i) (L j) m =
          if i + (m:Bit) = j then (1:ℝ)/2 else 0) ∧
      ∀ i : Bit, ∃ j : Bit, 1 < score (L i) (L j) T T n w ∧ firstScore (L i) (L j) T n w = 1 ∧
        1 < secondScore (L i) (L j) T n w ∧
        ∀ m : ℕ, 0 < m → i + (m:Bit) = j →
          let q := Rows.single law (L i) (L j)
          q.first (L i) (L j) T m = a ∧ q.second (L i) (L j) T m = 1 := by
  obtain ⟨big,low,h⟩ := late_ratio n w hn hw
  let r := (2 + (n:ℝ)⁻¹)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have lt : r < 1 := inv_lt_one_of_one_lt₀ big
  have rat : ∃ a : ℚ, (a:ℝ) = r := ⟨(2 + (n:ℚ)⁻¹)⁻¹,by push_cast; rfl⟩
  have inv : r⁻¹ = 2 + (n:ℝ)⁻¹ := inv_inv _
  rw [←inv] at h low
  have dim := dimension hr lt rat
  rw [min_eq_right low.le] at dim
  obtain ⟨L,inj,ph⟩ := phases law rfl
  refine ⟨r,hr,lt,rfl,rat,low,dim,fun _ hs => unique_minimum hr lt rat low hs,
    fun hn' _ _ _ _ e => late_unique hr lt hn' rfl e,L,inj,ph,mass rfl inj ph,?_⟩
  intro i
  obtain ⟨j,high,one,larger⟩ := high_window inj ph hr lt rat i n w hw h
  refine ⟨j,high,one,larger,?_⟩
  intro m hm ok
  have a := exact_row inj ph hr lt rat i j m hm ok
  simpa only [min_eq_right low.le,max_eq_left low.le] using a

end CutOverlaps.History.Junction.Witness.Windows.Alternating
end
