import CoordinateLaws.OrderCandidates

/-! A finite strict secant criterion. The parameter u is q/(1-q).
A tie at a single parameter does not constitute a leading interval. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical

def secant (S H : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (H i - H j) / (S j - S i)

def Supports (s : Finset ℕ) (S H : ℕ → ℝ) (k : ℕ) (u : ℝ) : Prop :=
  ∀ i ∈ s, i ≠ k → H i + u * S i < H k + u * S k

def Separated (s : Finset ℕ) (S H : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ j ∈ s, k < j → 0 < secant S H k j ∧
    ∀ i ∈ s, i < k → secant S H i k < secant S H k j

variable {s : Finset ℕ} {S H : ℕ → ℝ} {i j k : ℕ} {u : ℝ}

theorem secant_left (h : S i < S k) :
    secant S H i k < u ↔ H i + u * S i < H k + u * S k := by
  rw [secant, div_lt_iff₀ (sub_pos.mpr h)]
  constructor <;> intro hh <;> linarith only [hh]

theorem secant_right (h : S k < S j) :
    u < secant S H k j ↔ H j + u * S j < H k + u * S k := by
  rw [secant, lt_div_iff₀ (sub_pos.mpr h)]
  constructor <;> intro hh <;> linarith only [hh]

theorem Supports.separated (h : Supports s S H k u) (hu : 0 < u)
    (hs : StrictMonoOn S (s : Set ℕ)) (hk : k ∈ s) : Separated s S H k := by
  intro j hj hkj
  have hr := (secant_right (hs hk hj hkj)).mpr (h j hj hkj.ne')
  refine ⟨hu.trans hr, fun i hi hik => ?_⟩
  exact ((secant_left (hs hi hk hik)).mpr (h i hi hik.ne)).trans hr

theorem Separated.interval (h : Separated s S H k)
    (hs : StrictMonoOn S (s : Set ℕ)) (hk : k ∈ s) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ ∀ u : ℝ, a < u → u < b → Supports s S H k u := by
  let A := insert (0 : ℝ) ((s.filter (· < k)).image fun i => secant S H i k)
  have h0 : (0 : ℝ) ∈ A := mem_insert_self _ _
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image id ⟨0, h0⟩
  let B := insert (a + 1) ((s.filter (k < ·)).image (secant S H k))
  obtain ⟨b, hb, hmin⟩ := B.exists_min_image id ⟨a + 1, mem_insert_self _ _⟩
  refine ⟨a, b, hmax 0 h0, ?_, ?_⟩
  · rcases mem_insert.mp hb with he | he
    · rw [he]
      exact lt_add_one a
    obtain ⟨j, hj, rfl⟩ := mem_image.mp he
    obtain ⟨hj', hkj⟩ := mem_filter.mp hj
    rcases mem_insert.mp ha with ha' | ha'
    · exact ha'.trans_lt (h j hj' hkj).1
    obtain ⟨i, hi, heq⟩ := mem_image.mp ha'
    obtain ⟨hi', hik⟩ := mem_filter.mp hi
    exact heq.symm.trans_lt ((h j hj' hkj).2 i hi' hik)
  intro u hau hub i hi hne
  rcases lt_or_gt_of_ne hne with hik | hki
  · apply (secant_left (hs hi hk hik)).mp
    exact lt_of_le_of_lt (hmax _ (mem_insert.mpr (Or.inr
      (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hik⟩, rfl⟩)))) hau
  apply (secant_right (hs hk hi hki)).mp
  exact lt_of_lt_of_le hub (hmin _ (mem_insert.mpr (Or.inr
    (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hki⟩, rfl⟩))))

theorem support_iff (hs : StrictMonoOn S (s : Set ℕ)) (hk : k ∈ s) :
    (∃ u : ℝ, 0 < u ∧ Supports s S H k u) ↔ Separated s S H k := by
  constructor
  · rintro ⟨u, hu, h⟩
    exact h.separated hu hs hk
  intro h
  obtain ⟨a,b,ha,hab,hs'⟩ := h.interval hs hk
  obtain ⟨u,hau,hub⟩ := exists_between hab
  exact ⟨u,ha.trans_lt hau,hs' u hau hub⟩

end CoordinateLaws.Optimal
