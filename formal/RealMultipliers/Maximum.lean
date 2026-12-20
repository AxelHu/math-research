import RealMultipliers.Slope
import RealMultipliers.Probe
import RealMultipliers.Ratios

/-! Maximal log derivative at an arbitrary base point. -/
noncomputable section
open Filter Set Topology
namespace RealMultipliers

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {x : ℂ}

def score (φ : ι → ℂ → ℂ) (x : ℂ) (w : List ι) : ℝ :=
  Real.log ‖deriv (word φ w) x‖

def scores (φ : ι → ℂ → ℂ) (x : ℂ) (n : ℕ) : Set ℝ :=
  range (fun a : Fin n → ι => score φ x (List.ofFn a))

def logMax (φ : ι → ℂ → ℂ) (x : ℂ) (n : ℕ) : ℝ := sSup (scores φ x n)

theorem score_le [Finite ι] (φ : ι → ℂ → ℂ) (x : ℂ) (w : List ι) :
    score φ x w ≤ logMax φ x w.length := by
  apply le_csSup (Set.finite_range _).bddAbove
  exact ⟨w.get, by simp only [List.ofFn_get]⟩

namespace Family
variable [Finite ι] (F : Family Ω φ)
include F

theorem maximizing (x : ℂ) (n : ℕ) :
    ∃ w : List ι, w.length = n ∧ score φ x w = logMax φ x n := by
  obtain ⟨z, hz⟩ := F.domain.conn.nonempty
  obtain ⟨i, _⟩ := F.moves z hz
  have hn : (scores φ x n).Nonempty := ⟨_, fun _ => i, rfl⟩
  have hc : IsCompact (scores φ x n) := (Set.finite_range _).isCompact
  obtain ⟨a, ha, hmax⟩ := hc.exists_isMaxOn hn continuousOn_id
  have he : a = logMax φ x n := le_antisymm (le_csSup hc.bddAbove ha)
    (csSup_le hn (fun _ hb => hmax hb))
  obtain ⟨b, rfl⟩ := ha
  exact ⟨List.ofFn b, List.length_ofFn, he⟩

theorem score_concat (hx : x ∈ Ω) :
    ∃ B : ℝ, 0 < B ∧ ∀ u v : List ι,
      |score φ x (u ++ v) - (score φ x u + score φ x v)| ≤ B := by
  let K := insert x (core Ω φ)
  have hsub : K ⊆ Ω := insert_subset hx F.core_subset
  obtain ⟨B, hB, he⟩ := F.log_oscillation (F.core_compact.insert x) hsub
  refine ⟨B, hB, fun u v => ?_⟩
  have hK : word φ v x ∈ K := by
    by_cases hv : v = []
    · subst v; exact mem_insert _ _
    · exact mem_insert_of_mem _ (F.maps_core ⟨v, hv, rfl⟩ hx)
  have hb := (he _ hK x (mem_insert _ _) u).log_norm (F.word_regular u hx)
  unfold score
  rw [F.append_deriv _ _ hx, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (F.word_regular u (F.maps v hx)))
    (norm_ne_zero_iff.mpr (F.word_regular v hx)), add_sub_add_right_eq_sub]
  exact hb

theorem defect (hx : x ∈ Ω) :
    ∃ B : ℝ, 0 < B ∧ DefectBound (logMax φ x) B := by
  obtain ⟨B, hB, he⟩ := F.score_concat hx
  refine ⟨B, hB, fun n m => abs_le.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu, eu⟩ := F.maximizing x n
    obtain ⟨v, hv, ev⟩ := F.maximizing x m
    have h1 := (abs_le.mp (he u v)).1
    have h2 := score_le φ x (u ++ v)
    rw [List.length_append, hu, hv] at h2
    linarith
  · obtain ⟨w, hw, ew⟩ := F.maximizing x (n+m)
    have h1 := (abs_le.mp (he (w.take n) (w.drop n))).2
    rw [List.take_append_drop] at h1
    have h2 := score_le φ x (w.take n)
    have h3 := score_le φ x (w.drop n)
    rw [List.length_take, hw, Nat.min_eq_left (by omega)] at h2
    rw [List.length_drop, hw, Nat.add_sub_cancel_left] at h3
    linarith

end Family
end RealMultipliers
