import DistinctPressure.PressureSeries

/-! Count distinct stopped maps by their parents. A parent above r is
charged to the pressure sum, and has at most as many children as the
alphabet has letters. No lower bound for appending a letter is needed. -/

noncomputable section
namespace DistinctPressure.Pressure.System
open Finset
open scoped Classical Pointwise

variable {α : Type*} [Monoid α] (S : System α)

def active (r : ℝ) (n : ℕ) : Finset α :=
  (S.maps n).filter (fun g => r < S.scale g)

def edge (r : ℝ) (n : ℕ) : Finset α :=
  (S.active r n * S.letters).filter (fun g => S.scale g ≤ r)

def stopped (r : ℝ) (N : ℕ) : Finset α :=
  (range N).biUnion (S.edge r)

theorem edge_member {r : ℝ} {n : ℕ} {g : α} (h : g ∈ S.edge r n) :
    g ∈ S.maps (n+1) ∧ S.scale g ≤ r := by
  obtain ⟨hg, hr⟩ := mem_filter.mp h
  obtain ⟨a, ha, x, hx, rfl⟩ := mem_mul.mp hg
  refine ⟨?_, hr⟩
  rw [maps_add, maps, maps, pow_one]
  exact mem_mul.mpr ⟨a, (mem_filter.mp ha).1, x, hx, rfl⟩

theorem stopped_member {r : ℝ} {N : ℕ} {g : α} (h : g ∈ S.stopped r N) :
    (∃ n, g ∈ S.maps n) ∧ S.scale g ≤ r := by
  obtain ⟨_, _, he⟩ := mem_biUnion.mp h
  obtain ⟨hm, hu⟩ := S.edge_member he
  exact ⟨⟨_, hm⟩, hu⟩

theorem stopped_mono (r : ℝ) (N : ℕ) : S.stopped r N ⊆ S.stopped r (N+1) := by
  intro g hg
  obtain ⟨n, hn, h⟩ := mem_biUnion.mp hg
  exact mem_biUnion.mpr ⟨n, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hn)), h⟩

theorem active_cost {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (n : ℕ) :
    (S.active r n).card * r ^ s ≤ S.Z s n := by
  calc
    _ = ∑ _x ∈ S.active r n, r ^ s := by simp
    _ ≤ ∑ x ∈ S.active r n, S.scale x ^ s := by
      refine sum_le_sum ?_
      intro x hx
      exact Real.rpow_le_rpow hr (mem_filter.mp hx).2.le hs
    _ ≤ S.Z s n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ hx _ => Real.rpow_nonneg (S.scale_pos hx).le s)

theorem edge_cost {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (n : ℕ) :
    (S.edge r n).card * r ^ s ≤ S.letters.card * S.Z s n := by
  have hcard : (S.edge r n).card ≤ (S.active r n).card * S.letters.card :=
    (card_filter_le _ _).trans card_mul_le
  calc
    _ ≤ (↑((S.active r n).card * S.letters.card) : ℝ) * r ^ s :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Real.rpow_nonneg hr s)
    _ = S.letters.card * ((S.active r n).card * r ^ s) := by rw [Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (S.active_cost hs hr n) (Nat.cast_nonneg _)

/-- Quantitative upper box estimate in terms of the pressure series. -/
theorem stopped_cost {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hz : Summable (S.Z s)) (N : ℕ) :
    (S.stopped r N).card * r ^ s ≤ S.letters.card * ∑' n, S.Z s n := by
  have hc : (S.stopped r N).card ≤ ∑ n ∈ range N, (S.edge r n).card :=
    card_biUnion_le
  calc
    _ ≤ (↑(∑ n ∈ range N, (S.edge r n).card) : ℝ) * r ^ s :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Real.rpow_nonneg hr s)
    _ = ∑ n ∈ range N, (S.edge r n).card * r ^ s := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ∑ n ∈ range N, S.letters.card * S.Z s n :=
      sum_le_sum fun n _ => S.edge_cost hs hr n
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hz.sum_le_tsum _ (fun n _ => (S.Z_pos s n).le)) (Nat.cast_nonneg _)

section Action

variable {X : Type*} [MulAction α X] {K : Set X}

/-- The backwards inclusion in the invariant set equation. -/
def Preimages (K : Set X) : Prop :=
  ∀ z ∈ K, ∃ a ∈ S.letters, ∃ y ∈ K, a • y = z

theorem fixed_cover (hK : S.Preimages K) (n : ℕ) {z : X} (hz : z ∈ K) :
    ∃ g ∈ S.maps n, ∃ y ∈ K, g • y = z := by
  induction n with
  | zero =>
    refine ⟨1, ?_, z, hz, one_smul _ _⟩
    rw [maps, pow_zero]
    exact mem_one.mpr rfl
  | succ n ih =>
    obtain ⟨g, hg, y, hy, rfl⟩ := ih
    obtain ⟨a, ha, x, hx, rfl⟩ := hK y hy
    refine ⟨g*a, ?_, x, hx, mul_smul _ _ _⟩
    rw [maps_add]
    exact mem_mul.mpr ⟨g, hg, a, by simpa [maps] using ha, rfl⟩

theorem stopped_or_active (hK : S.Preimages K) {r : ℝ} (hr : r < 1) (N : ℕ)
    {z : X} (hz : z ∈ K) :
    (∃ g ∈ S.stopped r N, ∃ y ∈ K, g • y = z) ∨
    (∃ g ∈ S.active r N, ∃ y ∈ K, g • y = z) := by
  induction N with
  | zero =>
    refine Or.inr ⟨1, ?_, z, hz, one_smul _ _⟩
    rw [active, maps, pow_zero]
    exact mem_filter.mpr ⟨mem_one.mpr rfl, S.unit_scale.symm ▸ hr⟩
  | succ N ih =>
    rcases ih with ⟨g, hg, y, hy, h⟩ | ⟨g, hg, y, hy, h⟩
    · exact Or.inl ⟨g, S.stopped_mono r N hg, y, hy, h⟩
    obtain ⟨a, ha, x, hx, rfl⟩ := hK y hy
    have heq : (g*a) • x = z := (mul_smul _ _ _).trans h
    rcases le_or_gt (S.scale (g*a)) r with he | he
    · refine Or.inl ⟨g*a, ?_, x, hx, heq⟩
      refine mem_biUnion.mpr ⟨N, mem_range.mpr (Nat.lt_succ_self N), ?_⟩
      exact mem_filter.mpr ⟨mem_mul.mpr ⟨g, hg, a, ha, rfl⟩, he⟩
    · refine Or.inr ⟨g*a, mem_filter.mpr ⟨?_, he⟩, x, hx, heq⟩
      rw [maps_add]
      exact mem_mul.mpr ⟨g, (mem_filter.mp hg).1, a, by simpa [maps] using ha, rfl⟩

theorem stopped_cover (hK : S.Preimages K) {r : ℝ} (hr : r < 1)
    {N : ℕ} (hN : S.hi ^ N ≤ r) {z : X} (hz : z ∈ K) :
    ∃ g ∈ S.stopped r N, ∃ y ∈ K, g • y = z := by
  rcases S.stopped_or_active hK hr N hz with h | ⟨g, hg, _⟩
  · exact h
  obtain ⟨hgm, hgr⟩ := mem_filter.mp hg
  exact (hgr.not_ge ((S.scale_bounds hgm).2.trans hN)).elim

end Action
end DistinctPressure.Pressure.System
