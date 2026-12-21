import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secant tests at a fixed lower Lipschitz threshold

The integer-time counting and record argument in Section 3 of preprint 179.
A state gives a relation on pairs. The geometric inputs are a finite cylinder
cover at each integer scale, the pullbacks of pairs in each cylinder, and
a bounded delay for sending each state to the original relation.
-/

noncomputable section

namespace SecantThresholds

open Finset Filter Real Topology

variable {X J : Type*}

/-- Counting a table by a cover allows overlaps, including multiple addresses. -/
theorem card_from_cover {ι : Type*} (T : Finset X) (I : Finset ι) (piece : ι → Finset X)
    {b : ℕ} (hc : ∀ x ∈ T, ∃ i ∈ I, x ∈ piece i)
    (hb : ∀ i ∈ I, (piece i).card ≤ b) : T.card ≤ I.card * b := by
  classical
  have hs : T ⊆ I.biUnion piece := fun x hx => mem_biUnion.mpr (hc x hx)
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  simpa only [smul_eq_mul] using sum_le_card_nsmul I (fun i => (piece i).card) b hb

def radius (n : ℕ) : ℝ := exp (-(n : ℝ))

theorem radius_pos (n : ℕ) : 0 < radius n := exp_pos _

theorem radius_add (m n : ℕ) : radius (m + n) = radius m * radius n := by
  unfold radius
  rw [Nat.cast_add, neg_add, exp_add]

variable [MetricSpace X]

/-- Distinct points must pass the test, with equality allowed at the scale. -/
def Table (D : X → X → Prop) (n : ℕ) (T : Finset X) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → D x y ∧ radius n ≤ dist x y

def sizes (D : J → X → X → Prop) (n : ℕ) : Set ℕ :=
  {q | ∃ j T, Table (D j) n T ∧ q = T.card}

def optimum (D : J → X → X → Prop) (n : ℕ) : ℕ := sSup (sizes D n)

/-- A maximal coarse subtable covers the original table by closed balls. -/
theorem coarse_cover {D : X → X → Prop} {n : ℕ} {T : Finset X} (hT : Table D n T)
    (m : ℕ) : ∃ S : Finset X, S ⊆ T ∧ Table D m S ∧
      ∀ x ∈ T, ∃ y ∈ S, dist y x ≤ radius m := by
  classical
  let F := T.powerset.filter (Table D m)
  have he : (∅ : Finset X) ∈ F := by simp [F, Table]
  obtain ⟨S, hs, hmax⟩ := exists_max_image F Finset.card ⟨∅, he⟩
  obtain ⟨hst, hv⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hst
  refine ⟨S, hsub, hv, ?_⟩
  intro x hx
  by_contra h
  have far : ∀ y ∈ S, radius m < dist y x :=
    fun y hy => lt_of_not_ge fun hyx => h ⟨y, hy, hyx⟩
  have hxS : x ∉ S := by
    intro hxs
    have hl := far x hxs
    rw [dist_self] at hl
    exact (radius_pos m).not_ge hl.le
  have hin : insert x S ⊆ T := insert_subset hx hsub
  have hv' : Table D m (insert x S) := by
    intro u hu v hv' huv
    refine ⟨(hT u (hin hu) v (hin hv') huv).1, ?_⟩
    rcases mem_insert.mp hu with rfl | hus <;> rcases mem_insert.mp hv' with rfl | hvs
    · exact (huv rfl).elim
    · rw [dist_comm]
      exact (far _ hvs).le
    · exact (far _ hus).le
    · exact (hv _ hus _ hvs huv).2
  have hle := hmax (insert x S) (mem_filter.mpr ⟨mem_powerset.mpr hin, hv'⟩)
  rw [card_insert_of_notMem hxS] at hle
  exact (Nat.not_succ_le_self _) hle

/-- Transport a table without identifying any two of its points. -/
theorem transport {D : X → X → Prop} {n : ℕ} {T : Finset X} (f : X → X)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → D (f x) (f y) ∧ radius n ≤ dist (f x) (f y)) :
    ∃ S : Finset X, Table D n S ∧ S.card = T.card := by
  classical
  refine ⟨T.image f, ?_, card_image_iff.mpr ?_⟩
  · intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    exact h x hx y hy (fun he => huv (congrArg f he))
  · intro x hx y hy he
    by_contra hxy
    have hl := (h x hx y hy hxy).2
    rw [he, dist_self] at hl
    exact (radius_pos n).not_ge hl

section Compact

variable [CompactSpace X]

theorem bounded_sizes (D : J → X → X → Prop) (n : ℕ) : BddAbove (sizes D n) := by
  classical
  obtain ⟨F, hf, hc⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := X)).totallyBounded (radius n / 2) (half_pos (radius_pos n))
  refine ⟨hf.toFinset.card * 1, ?_⟩
  rintro _ ⟨j, T, ht, rfl⟩
  let piece := fun x : X => T.filter (fun y => dist y x < radius n / 2)
  apply card_from_cover T hf.toFinset piece
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ x))
    exact ⟨y, hf.mem_toFinset.mpr hy, mem_filter.mpr ⟨hx, Metric.mem_ball.mp hxy⟩⟩
  · intro z _
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxt, hxz⟩ := mem_filter.mp hx
    obtain ⟨hyt, hyz⟩ := mem_filter.mp hy
    by_contra hxy
    have hl := (ht x hxt y hyt hxy).2
    have hu := dist_triangle x z y
    rw [dist_comm z y] at hu
    linarith

theorem table_le {D : J → X → X → Prop} {n : ℕ} {j : J} {T : Finset X}
    (ht : Table (D j) n T) : T.card ≤ optimum D n :=
  le_csSup (bounded_sizes D n) ⟨j, T, ht, rfl⟩

theorem attained (D : J → X → X → Prop) (j₀ : J) (n : ℕ) :
    ∃ j T, Table (D j) n T ∧ optimum D n = T.card := by
  have he : (sizes D n).Nonempty :=
    ⟨_, j₀, ∅, by simp [Table], rfl⟩
  exact Nat.sSup_mem he (bounded_sizes D n)

theorem optimum_pos [Nonempty X] (D : J → X → X → Prop) (j₀ : J) (n : ℕ) :
    0 < optimum D n := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have ht : Table (D j₀) n {x} := by simp [Table]
  simpa using (table_le (D := D) ht)

theorem optimum_mono (D : J → X → X → Prop) (j₀ : J) : Monotone (optimum D) := by
  intro m n hmn
  obtain ⟨j, T, ht, he⟩ := attained D j₀ m
  rw [he]
  apply table_le (D := D) (j := j)
  intro x hx y hy hxy
  obtain ⟨h, hl⟩ := ht x hx y hy hxy
  exact ⟨h, (exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hmn))).trans hl⟩

end Compact


/-- At a given scale a cylinder is its point set. A finset counts equal sets once. -/
def hits (C : Finset (Set X)) (n : ℕ) (x : X) : Finset (Set X) := by
  classical
  exact C.filter fun U => ∃ y ∈ U, dist x y ≤ radius n

theorem mem_hits {C : Finset (Set X)} {n : ℕ} {x : X} {U : Set X} :
    U ∈ hits C n x ↔ U ∈ C ∧ ∃ y ∈ U, dist x y ≤ radius n := by
  classical
  exact mem_filter

def localTable (T : Finset X) (m : ℕ) (x : X) : Finset X := by
  classical
  exact T.filter fun y => dist x y ≤ radius m

theorem mem_localTable {T : Finset X} {m : ℕ} {x y : X} :
    y ∈ localTable T m x ↔ y ∈ T ∧ dist x y ≤ radius m := by
  classical
  exact mem_filter

/-- Geometric data for the orbit. The pullback on a cylinder may be extended
arbitrarily outside it. The map returning to the base state is a prefix.
Its uniform time delay is the only finiteness input needed for that step. -/
structure Orbit (X J : Type*) [MetricSpace X] where
  base : J
  test : J → X → X → Prop
  cylinders : ℕ → Finset (Set X)
  cover (m : ℕ) (x : X) : ∃ U ∈ cylinders m, x ∈ U
  B : ℕ → ℕ
  overlap (m : ℕ) (x : X) : (hits (cylinders m) m x).card ≤ B m
  pull (m : ℕ) (U : Set X) (_ : U ∈ cylinders m) (j : J) :
    ∃ (k : J) (f : X → X), ∀ x ∈ U, ∀ y ∈ U, test j x y →
      test k (f x) (f y) ∧ dist x y ≤ radius m * dist (f x) (f y)
  delay : ℕ
  toBase (j : J) : ∃ f : X → X, ∀ x y, test j x y →
    test base (f x) (f y) ∧ radius delay * dist x y ≤ dist (f x) (f y)

namespace Orbit

variable (O : Orbit X J)

def A : ℕ → ℕ := optimum O.test

def M : ℕ → ℕ := optimum (fun _ : Unit => O.test O.base)

theorem B_pos [Nonempty X] (n : ℕ) : 0 < O.B n := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hu, hx⟩ := O.cover n x
  have hi : U ∈ hits (O.cylinders n) n x :=
    mem_hits.mpr ⟨hu, x, hx, by rw [dist_self]; exact (radius_pos n).le⟩
  exact (card_pos.mpr ⟨U, hi⟩).trans_le (O.overlap n x)

variable [CompactSpace X]

theorem A_pos [Nonempty X] (n : ℕ) : 0 < O.A n := optimum_pos _ O.base n

theorem M_pos [Nonempty X] (n : ℕ) : 0 < O.M n :=
  optimum_pos (fun _ : Unit => O.test O.base) () n

theorem A_mono : Monotone O.A := optimum_mono _ O.base

theorem M_le_A (n : ℕ) : O.M n ≤ O.A n := by
  obtain ⟨_, T, ht, he⟩ := attained (fun _ : Unit => O.test O.base) () n
  exact he.le.trans (table_le (D := O.test) (j := O.base) ht)

theorem A_le_shift (n : ℕ) : O.A n ≤ O.M (n + O.delay) := by
  obtain ⟨j, T, ht, he⟩ := attained O.test O.base n
  obtain ⟨f, hf⟩ := O.toBase j
  have hpush : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → O.test O.base (f x) (f y) ∧
      radius (n + O.delay) ≤ dist (f x) (f y) := by
    intro x hx y hy hxy
    obtain ⟨ha, hd⟩ := ht x hx y hy hxy
    obtain ⟨hb, hl⟩ := hf x y ha
    refine ⟨hb, ?_⟩
    rw [Nat.add_comm, radius_add]
    exact (mul_le_mul_of_nonneg_left hd (radius_pos _).le).trans hl
  obtain ⟨S, hs, hc⟩ := transport f hpush
  exact (he.trans hc.symm).le.trans
    (table_le (D := fun _ : Unit => O.test O.base) (j := ()) hs)

/-- Pull one piece of the table back to the state of a representing word. -/
theorem cylinder_bound {m n : ℕ} {j : J} {T : Finset X}
    (ht : Table (O.test j) (m + n) T) {U : Set X} (hu : U ∈ O.cylinders m)
    (S : Finset X) (hs : S ⊆ T) (hc : ∀ x ∈ S, x ∈ U) : S.card ≤ O.A n := by
  obtain ⟨k, f, hf⟩ := O.pull m U hu j
  have hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      O.test k (f x) (f y) ∧ radius n ≤ dist (f x) (f y) := by
    intro x hx y hy hxy
    obtain ⟨ha, hd⟩ := ht x (hs hx) y (hs hy) hxy
    obtain ⟨hb, hl⟩ := hf x (hc x hx) y (hc y hy) ha
    rw [radius_add] at hd
    exact ⟨hb, (mul_le_mul_iff_right₀ (radius_pos m)).mp (hd.trans hl)⟩
  obtain ⟨V, hv, he⟩ := transport f hp
  exact he.symm.le.trans (table_le (D := O.test) (j := k) hv)

/-- The local counting bound on a single closed ball. -/
theorem ball_bound {m n : ℕ} {j : J} {T : Finset X}
    (ht : Table (O.test j) (m + n) T) (x : X) :
    (localTable T m x).card ≤ O.B m * O.A n := by
  classical
  let piece := fun U : Set X => T.filter fun y => y ∈ U
  apply le_trans _ (Nat.mul_le_mul_right _ (O.overlap m x))
  apply card_from_cover (localTable T m x) _ piece
  · intro y hy
    obtain ⟨hyt, hd⟩ := mem_localTable.mp hy
    obtain ⟨U, hu, hyu⟩ := O.cover m y
    exact ⟨U, mem_hits.mpr ⟨hu, y, hyu, hd⟩, mem_filter.mpr ⟨hyt, hyu⟩⟩
  · intro U hu
    exact O.cylinder_bound ht (mem_hits.mp hu).1 (piece U)
      (filter_subset _ _) (fun _ hy => (mem_filter.mp hy).2)

/-- Coarse subtable, then cylinder, then the next state. -/
theorem subproduct (m n : ℕ) : O.A (m + n) ≤ O.B m * O.A m * O.A n := by
  obtain ⟨j, T, ht, he⟩ := attained O.test O.base (m + n)
  obtain ⟨S, _, hs, hc⟩ := coarse_cover ht m
  have hsc : S.card ≤ O.A m := table_le (D := O.test) (j := j) hs
  calc
    O.A (m + n) = T.card := he
    _ ≤ S.card * (O.B m * O.A n) := by
      apply card_from_cover T S (localTable T m)
      · intro x hx
        obtain ⟨y, hy, hd⟩ := hc x hx
        exact ⟨y, hy, mem_localTable.mpr ⟨hx, hd⟩⟩
      · exact fun x _ => O.ball_bound ht x
    _ ≤ O.A m * (O.B m * O.A n) := Nat.mul_le_mul_right _ hsc
    _ = O.B m * O.A m * O.A n := by ac_rfl

end Orbit


section Rates

/-- The cost of the best integer block, including its local overlap. -/
def costs (a b : ℕ → ℝ) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ r = (a n + b n) / (n : ℝ)}

def rate (a b : ℕ → ℝ) : ℝ := sInf (costs a b)

variable {a b : ℕ → ℝ}

/-- Iterating one fixed block only pays the defect at the chosen length. -/
theorem fixed_block (hm : Monotone a) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (h : ∀ m n, a (m + n) ≤ a m + b m + a n)
    (n k : ℕ) (hk : 0 < k) :
    a n ≤ ((n : ℝ) / k + 1) * (a k + b k) := by
  have hq (q : ℕ) : a ((q + 1) * k) ≤ ((q : ℝ) + 1) * (a k + b k) := by
    induction q with
    | zero => simpa using hb k
    | succ q ih =>
      have he : (q.succ + 1) * k = k + (q + 1) * k := by
        rw [Nat.succ_eq_add_one]
        ring
      rw [he, Nat.cast_succ]
      linarith [h k ((q + 1) * k)]
  have hn : n ≤ (n / k + 1) * k := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ n hk).le
  exact ((hm hn).trans (hq (n / k))).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left Nat.cast_div_le _) (add_nonneg (ha k) (hb k)))

/-- Almost submultiplicativity in logarithms, with a one-sided sublinear error. -/
theorem rate_limit (hm : Monotone a) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (h : ∀ m n, a (m + n) ≤ a m + b m + a n)
    (hz : Tendsto (fun n => b n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 (rate a b)) := by
  have hne : (costs a b).Nonempty := ⟨_, 1, Nat.one_pos, rfl⟩
  have hbd : BddBelow (costs a b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    exact div_nonneg (add_nonneg (ha k) (hb k)) (Nat.cast_nonneg _)
  apply tendsto_order.mpr
  constructor
  · intro u hu
    have hd := (tendsto_order.mp hz).2 _ (sub_pos.mpr hu)
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hh : rate a b ≤ (a n + b n) / (n : ℝ) :=
      csInf_le hbd ⟨n, hn0, rfl⟩
    rw [add_div] at hh
    linarith
  · intro v hv
    obtain ⟨_, ⟨k, hk, rfl⟩, hvk⟩ := exists_lt_of_csInf_lt hne hv
    have htail : Tendsto (fun n : ℕ => (a k + b k) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hd := (tendsto_order.mp htail).2 _ (sub_pos.mpr hvk)
    filter_upwards [hd, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    calc
      a n / (n : ℝ) ≤ ((n : ℝ) / k + 1) * (a k + b k) / n :=
        div_le_div_of_nonneg_right (fixed_block hm ha hb h n k hk) hn'.le
      _ = (a k + b k) / k + (a k + b k) / n := by
        field_simp
      _ < v := by linarith

/-- A bounded delay in returning a state to the base does not affect the rate. -/
theorem delayed_limit {u : ℕ → ℝ} {L : ℝ}
    (hl : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 L))
    (hlo : ∀ n, u n ≤ a n) (C : ℕ) (hhi : ∀ n, a n ≤ u (n + C)) :
    Tendsto (fun n => u n / (n : ℝ)) atTop (𝓝 L) := by
  have hdown : Tendsto (fun n => a n / ((n + C : ℕ) : ℝ)) atTop (𝓝 L) := by
    have hprod := hl.mul (tendsto_natCast_div_add_atTop (C : ℝ))
    rw [mul_one] at hprod
    apply hprod.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [Nat.cast_add, ← mul_div_assoc, div_mul_cancel₀ _ hn']
  apply (tendsto_add_atTop_iff_nat C).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hdown
    ((tendsto_add_atTop_iff_nat C).mpr hl)
  · exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (hhi n) (Nat.cast_nonneg _)
  · exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (hlo (n + C)) (Nat.cast_nonneg _)

/-- For every strictly smaller nonnegative slope, arbitrarily late records exist. -/
theorem late_record {L s : ℝ} (hm : Monotone a)
    (hl : Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 L))
    (hs : 0 ≤ s) (hsL : s < L) (N : ℕ) :
    ∃ t : ℕ, N < t ∧ ∀ k ≤ t, a k - s * k ≤ a t - s * t := by
  let p := (s + L) / 2
  have hsp : 0 < p - s := by dsimp [p]; linarith
  have hpL : p < L := by dsimp [p]; linarith
  have hu : ∀ᶠ n : ℕ in atTop, a N / (p - s) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n, h₁, h₂, h₃⟩ :=
    (hu.and (((tendsto_order.mp hl).1 p hpL).and (eventually_gt_atTop (0 : ℕ)))).exists
  have h₄ := (div_lt_iff₀ hsp).mp h₁
  have h₅ := (lt_div_iff₀ (Nat.cast_pos.mpr h₃ : (0 : ℝ) < n)).mp h₂
  have hbig : a N < a n - s * n := by linarith
  obtain ⟨t, ht, he⟩ := exists_max_image (Iic n) (fun k => a k - s * k)
    ⟨n, mem_Iic.mpr le_rfl⟩
  refine ⟨t, ?_, fun k hk => he k (mem_Iic.mpr (hk.trans (mem_Iic.mp ht)))⟩
  by_contra! htt
  have hn := he n (mem_Iic.mpr le_rfl)
  have hsub := sub_le_self (a t) (mul_nonneg hs (Nat.cast_nonneg t))
  exact hbig.not_ge (hn.trans (hsub.trans (hm htt)))

end Rates


/-- Logarithm of a counting function. -/
def logCount (a : ℕ → ℕ) (n : ℕ) : ℝ := log (a n : ℝ)

theorem logCount_nonneg {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (n : ℕ) :
    0 ≤ logCount a n := by
  have h : 1 ≤ a n := ha n
  apply log_nonneg
  exact_mod_cast h

theorem logCount_le {a b : ℕ → ℕ} {m n : ℕ} (ha : 0 < a m) (h : a m ≤ b n) :
    logCount a m ≤ logCount b n :=
  log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr h)

/-- Exponentiating the comparison with an earlier integer time. -/
theorem record_ratio {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) {s : ℝ} {t m : ℕ} (hm : m ≤ t)
    (hr : ∀ k ≤ t, logCount a k - s * k ≤ logCount a t - s * t) :
    (a (t - m) : ℝ) ≤ exp (-s * m) * (a t : ℝ) := by
  have h := hr (t - m) (Nat.sub_le _ _)
  rw [Nat.cast_sub hm] at h
  have hlog : logCount a (t - m) ≤ -s * m + logCount a t := by linarith
  unfold logCount at hlog
  have hv := exp_le_exp.mpr hlog
  rw [exp_log (Nat.cast_pos.mpr (ha _)), exp_add, exp_log (Nat.cast_pos.mpr (ha _))] at hv
  exact hv

namespace Orbit

variable (O : Orbit X J)

/-- The infimum of integer block costs of the orbit, including overlap. -/
def L : ℝ := rate (logCount O.A) (logCount O.B)

variable [CompactSpace X] [Nonempty X]

theorem log_mono : Monotone (logCount O.A) :=
  fun m _ h => logCount_le (O.A_pos m) (O.A_mono h)

theorem log_subproduct (m n : ℕ) :
    logCount O.A (m + n) ≤ logCount O.A m + logCount O.B m + logCount O.A n := by
  have hb : 0 < (O.B m : ℝ) := Nat.cast_pos.mpr (O.B_pos m)
  have hm : 0 < (O.A m : ℝ) := Nat.cast_pos.mpr (O.A_pos m)
  have hn : 0 < (O.A n : ℝ) := Nat.cast_pos.mpr (O.A_pos n)
  have h := log_le_log (Nat.cast_pos.mpr (O.A_pos (m + n)) : (0 : ℝ) < _)
    (Nat.cast_le.mpr (O.subproduct m n))
  rw [Nat.cast_mul, Nat.cast_mul, log_mul (mul_pos hb hm).ne' hn.ne',
    log_mul hb.ne' hm.ne', add_comm (log (O.B m : ℝ))] at h
  exact h

/-- The orbit maximum and the original test have the same integer-time exponent. -/
theorem limits (hz : Tendsto (fun n => logCount O.B n / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => logCount O.A n / (n : ℝ)) atTop (𝓝 O.L) ∧
    Tendsto (fun n => logCount O.M n / (n : ℝ)) atTop (𝓝 O.L) := by
  have hl := rate_limit O.log_mono (logCount_nonneg O.A_pos) (logCount_nonneg O.B_pos)
    O.log_subproduct hz
  refine ⟨hl, delayed_limit hl ?_ O.delay ?_⟩
  · exact fun n => logCount_le (O.M_pos n) (O.M_le_A n)
  · exact fun n => logCount_le (O.A_pos n) (O.A_le_shift n)

/-- Arbitrarily late maximizing tables satisfy all coarser ball estimates at once.
These are the finite probabilities used before passage to a weak limit. -/
theorem record_tables
    (hz : Tendsto (fun n => logCount O.B n / (n : ℝ)) atTop (𝓝 0))
    {s : ℝ} (hs : 0 ≤ s) (hsL : s < O.L) (N : ℕ) :
    ∃ (t : ℕ) (j : J) (T : Finset X), N < t ∧ Table (O.test j) t T ∧ T.card = O.A t ∧
      ∀ m ≤ t, ∀ x : X,
        ((localTable T m x).card : ℝ) / T.card ≤ (O.B m : ℝ) * exp (-s * m) := by
  obtain ⟨t, hNt, hr⟩ := late_record O.log_mono (O.limits hz).1 hs hsL N
  obtain ⟨j, T, ht, he⟩ := attained O.test O.base t
  have hc : T.card = O.A t := he.symm
  refine ⟨t, j, T, hNt, ht, hc, ?_⟩
  intro m hm x
  have ht' : Table (O.test j) (m + (t - m)) T := by
    rwa [Nat.add_sub_of_le hm]
  have hb : ((localTable T m x).card : ℝ) ≤ (O.B m : ℝ) * (O.A (t - m) : ℝ) := by
    exact_mod_cast O.ball_bound ht' x
  have hratio := record_ratio O.A_pos hm hr
  rw [hc, div_le_iff₀ (Nat.cast_pos.mpr (O.A_pos t) : (0 : ℝ) < _), mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _))

end Orbit

end SecantThresholds
