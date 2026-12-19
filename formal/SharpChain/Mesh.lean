import SharpChain.Augmented

noncomputable section

namespace SharpChain

open scoped Classical

/-- A finite quadrature for initial intervals, exact at all prescribed endpoints. -/
structure Mesh where
  points : Finset ℝ
  width : ℝ → ℝ
  positive : ∀ t ∈ points, 0 ≤ width t
  upper : ∀ z : ℝ, 0 ≤ z → ∑ t ∈ points, width t * cell (t ≤ z) ≤ z
  hits : ∀ z ∈ points, ∑ t ∈ points, width t * cell (t ≤ z) = z

namespace Mesh

private theorem widths (s : Finset ℝ) (hs : ∀ z ∈ s, 0 ≤ z) :
    ∃ d : ℝ → ℝ, (∀ t ∈ s, 0 ≤ d t) ∧
      (∀ z : ℝ, 0 ≤ z → ∑ t ∈ s, d t * cell (t ≤ z) ≤ z) ∧
      (∀ z ∈ s, ∑ t ∈ s, d t * cell (t ≤ z) = z) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨u, hu, hmax⟩ := s.exists_max_image id he
      simp only [id_eq] at hmax
      obtain ⟨d, hp, hb, hx⟩ := ih (s.erase u) (Finset.erase_ssubset hu)
        (fun z hz => hs z (Finset.mem_of_mem_erase hz))
      let m := ∑ t ∈ s.erase u, d t
      let f := fun t => if t = u then u - m else d t
      have sat (z : ℝ) (h : u ≤ z) : ∑ t ∈ s.erase u, d t * cell (t ≤ z) = m := by
        apply Finset.sum_congr rfl
        intro t ht
        simp [cell, (hmax t (Finset.mem_of_mem_erase ht)).trans h]
      have decomp (z : ℝ) :
          ∑ t ∈ s, f t * cell (t ≤ z) =
            (u - m) * cell (u ≤ z) + ∑ t ∈ s.erase u, d t * cell (t ≤ z) := by
        rw [← Finset.add_sum_erase s _ hu]
        have hfu : f u = u - m := if_pos rfl
        rw [hfu]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        simp [f, (Finset.mem_erase.mp ht).1]
      have hsaturated (z : ℝ) (h : u ≤ z) : ∑ t ∈ s, f t * cell (t ≤ z) = u := by
        rw [decomp, sat z h]
        simp [cell, h]
      have hlow (z : ℝ) (h : z < u) : ∑ t ∈ s, f t * cell (t ≤ z) =
          ∑ t ∈ s.erase u, d t * cell (t ≤ z) := by
        rw [decomp]
        simp [cell, not_le.mpr h]
      refine ⟨f, ?_, ?_, ?_⟩
      · intro t ht
        by_cases h : t = u
        · subst t
          have hsum := hb u (hs u hu)
          rw [sat u le_rfl] at hsum
          simpa only [f, if_true] using sub_nonneg.mpr hsum
        · rw [show f t = d t from if_neg h]
          exact hp t (Finset.mem_erase.mpr ⟨h, ht⟩)
      · intro z hz
        rcases le_or_gt u z with h | h
        · exact (hsaturated z h).trans_le h
        · exact (hlow z h).trans_le (hb z hz)
      · intro z hz
        rcases lt_or_eq_of_le (hmax z hz) with h | h
        · exact (hlow z h).trans (hx z (Finset.mem_erase.mpr ⟨h.ne, hz⟩))
        · subst z
          exact hsaturated u le_rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      exact ⟨fun _ => 0, by simp, by simp, by simp⟩

theorem exists_on (s : Finset ℝ) (hs : ∀ z ∈ s, 0 ≤ z) : ∃ L : Mesh, L.points = s := by
  obtain ⟨d, h1, h2, h3⟩ := widths s hs
  exact ⟨⟨s, d, h1, h2, h3⟩, rfl⟩

def total (L : Mesh) (f : ℝ → ℝ) : ℝ := ∑ t ∈ L.points, L.width t * f t

variable (L : Mesh)

theorem indicator {z : ℝ} (hz : z ∈ L.points) :
    L.total (fun t => cell (t ≤ z)) = z := L.hits z hz

theorem indicator_le {z : ℝ} (hz : 0 ≤ z) :
    L.total (fun t => cell (t ≤ z)) ≤ z := L.upper z hz

theorem inter {z w : ℝ} (hz : z ∈ L.points) (hw : w ∈ L.points) :
    L.total (fun t => cell (t ≤ z) * cell (t ≤ w)) = min z w := by
  have he : (fun t => cell (t ≤ z) * cell (t ≤ w)) = (fun t => cell (t ≤ min z w)) := by
    funext t
    simp only [le_min_iff, cell]
    split_ifs <;> simp_all
  rw [he]
  apply L.indicator
  rcases min_choice z w with h|h
  · rwa [h]
  · rwa [h]

end Mesh

end SharpChain
