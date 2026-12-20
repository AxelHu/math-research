import QuarterSlices.GraphCheck
import SliceOscillations.Certified.Products
import SliceOscillations.Certified.Check

/-! Transfer the graph bound to arbitrary localizations of actual Gaussian slices.
Both chart endpoints and one-sided continuations at cuts are included. -/

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace QuarterSlices.Graph

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open SliceOscillations SliceOscillations.Rotation SliceOscillations.Branches
open SliceOscillations.Strips SliceOscillations.Certified

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tree Lattice

def floorWeight : ℕ := P * bottom

theorem floor_pos : 0 < floorWeight := Nat.mul_pos pos base_pos

def Progress (v : Circle) (d : ℕ) : Prop :=
  (floorWeight ≤ d ∧ d ≤ 11^83 * floorWeight) ∧
  ∃ m g : ℕ, Children.Cap v m ∧
    SliceOscillations.Certified.Dynamics.frame (decorate scores Data.chart) (v * spin 1) g ∧
    m^83 * d ≤ P * g

theorem advance {T : Table} {l h : ℤ} {t : ℝ} {v : Circle} {d : ℕ}
    (old : Tree.valid Data.chart T l h) (ok : good scores T)
    (q : Tree.located (decorate scores T) l h t d) (c : Chart.coordinate v t) :
    Progress v d := by
  induction T generalizing l h with
  | fork k a b ih jh =>
    rw [Tree.valid,Bool.and_eq_true] at old
    rw [good,Bool.and_eq_true] at ok
    rw [decorate,Tree.located] at q
    rcases q with u|u
    · exact ih old.1 ok.1 u
    exact jh old.2 ok.2 u
  | leaf e =>
    rw [Tree.valid] at old
    simp only [Bool.and_eq_true] at old
    obtain ⟨⟨⟨⟨⟨⟨src,dst⟩,_⟩,rad⟩,row⟩,rot⟩,_⟩ := old
    rw [good] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨bd,nxt⟩ := ok
    obtain ⟨small,large⟩ := of_decide_eq_true bd
    rw [decorate,Tree.located] at q
    obtain ⟨u,rfl⟩ := q
    have t₀ := Image.bounded src u
    have est := Lattice.strip c t₀ u rad
    obtain ⟨z,x,a⟩ := Image.next src rot u c
    have t₁ : z ∈ Icc (scaled (-den)) (scaled den) := by
      rw [Lattice.left,Lattice.right]
      exact abs_le.mp (Image.bounded dst x)
    obtain ⟨g,j,r⟩ := Tree.next_weight nxt t₁ x
    refine ⟨⟨Nat.mul_le_mul_left P small,?_⟩, e.capacity,g,?_,⟨z,a,j⟩,?_⟩
    · change P * scores.weight e.low ≤ 11^83 * (P * bottom)
      exact (Nat.mul_le_mul_left P large).trans_eq (by ring)
    · intro y
      rw [← Rows.card]
      exact Colour.cap row (Rows.rows v y) u (Signed.signed c t₀ y) est
    have p : e.capacity^83 * scores.weight e.low ≤ g :=
      Nat.le_of_mul_le_mul_left r (by decide)
    change e.capacity^83 * (P * scores.weight e.low) ≤ P * g
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ p

theorem step {v : Circle} {d : ℕ}
    (f : SliceOscillations.Certified.Dynamics.frame (decorate scores Data.chart) v d) :
    Progress v d := by
  obtain ⟨t,c,a⟩ := f
  exact advance Check.accepted verified a c

theorem scaled_count (v : Circle) (y : ℝ) (U : Set ℂ) (n k d : ℕ)
    (a : SliceOscillations.Certified.Dynamics.frame (decorate scores Data.chart) (v * spin n) d) :
    count v y U (n+k)^83 * d ≤ count v y U n^83 * P^k * (11^83 * floorWeight) := by
  induction k generalizing n d with
  | zero =>
    rw [Nat.add_zero,pow_zero,mul_one]
    exact Nat.mul_le_mul_left _ (step a).1.2
  | succ k ih =>
    obtain ⟨_,m,g,b,j,t⟩ := step a
    rw [mul_assoc,← spin_add] at j
    have u := ih (n+1) g j
    have r := Products.refine_one v y U n m b
    have q : 0 < g := floor_pos.trans_le (step j).1.1
    apply Nat.le_of_mul_le_mul_right _ q
    calc
      _ = count v y U (n+1+k)^83 * g * d := by
        rw [show n+(k+1) = n+1+k by omega,mul_right_comm]
      _ ≤ count v y U (n+1)^83 * P^k * (11^83 * floorWeight) * d :=
        Nat.mul_le_mul_right _ u
      _ ≤ (count v y U n * m)^83 * P^k * (11^83 * floorWeight) * d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left r _)))
      _ = count v y U n^83 * P^k * (11^83 * floorWeight) * (m^83 * d) := by
        rw [mul_pow]; ring
      _ ≤ count v y U n^83 * P^k * (11^83 * floorWeight) * (P * g) :=
        Nat.mul_le_mul_left _ t
      _ = _ := by rw [pow_succ]; ring

theorem count_power (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    count v y U (n+k)^83 ≤ (11 * count v y U n)^83 * P^k := by
  obtain ⟨d,j⟩ := SliceOscillations.Certified.Dynamics.start (decorate scores Data.chart)
    (v * spin n)
  apply Nat.le_of_mul_le_mul_right _ floor_pos
  calc
    _ ≤ count v y U (n+k)^83 * d := Nat.mul_le_mul_left _ (step j).1.1
    _ ≤ count v y U n^83 * P^k * (11^83 * floorWeight) := scaled_count v y U n k d j
    _ = _ := by rw [mul_pow]; ring

def growth : ℝ := Real.exp (Real.log P / 83)

theorem growth_pos : 0 < growth := Real.exp_pos _

theorem growth_eq : growth^83 = (P:ℝ) := by
  rw [growth,← Real.exp_nat_mul]
  norm_num only [Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by norm_num : (83:ℝ) ≠ 0)]
  exact Real.exp_log (by exact_mod_cast pos)

theorem improvement : growth < 14999985/4000000 := by
  by_contra! h
  have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 14999985/4000000) h 83
  rw [div_pow,growth_eq,div_le_iff₀ (by positivity),mul_comm] at v
  exact (not_le_of_gt ratio) (by exact_mod_cast v)

theorem explicit (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    (count v y U (n+k):ℝ) ≤ 11 * count v y U n * growth^k := by
  have p := growth_pos
  refine le_of_pow_le_pow_left₀ (by decide : 83 ≠ (0:ℕ)) (by positivity) ?_
  rw [mul_pow, ← pow_mul, mul_comm k 83, pow_mul, growth_eq]
  exact_mod_cast count_power v y U n k

theorem optimal {C r : ℝ} (hr : 0 ≤ r)
    (h : ∀ (i j : ℤ) (n m : ℕ), Walk i n j m → (m:ℝ) ≤ C * r^n) :
    growth ≤ r := by
  by_contra! g
  have pg : 0 < (P:ℝ) := by exact_mod_cast pos
  have lt : r^83 < (P:ℝ) := by
    rw [← growth_eq]
    exact pow_lt_pow_left₀ g hr (by decide)
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (pow_nonneg hr 83) pg.le)
    ((div_lt_one pg).mpr lt)
  have u := t.const_mul C
  rw [mul_zero] at u
  obtain ⟨k,a⟩ := (u.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  have b := h _ _ _ _ (repeats cycle k)
  rw [Nat.cast_pow,pow_mul] at b
  change C * (r^83/(P:ℝ))^k < 1 at a
  rw [div_pow, ← mul_div_assoc,div_lt_one (by positivity)] at a
  exact a.not_ge b

end QuarterSlices.Graph
