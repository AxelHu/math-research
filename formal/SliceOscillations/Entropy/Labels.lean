import SliceOscillations.Entropy.Coding

/-! Finite labels on a compact projected set and representatives
of the attained words. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Entropy.Labels

open Set Function Filter Topology Metric
open scoped NNReal ENNReal

open Dynamics

theorem finite {Q : Type*} [PseudoMetricSpace Q] {K : Set Q}
    (k : IsCompact K) (e : K.Nonempty) {δ : ℝ} (p : 0 < δ) :
    ∃ T : Set Q, T.Finite ∧ ∃ f : Q → T,
      ∀ x ∈ K, ∀ y ∈ K, f x = f y → dist x y ≤ δ := by
  obtain ⟨T,_,fin,m⟩ := k.finite_cover_balls (half_pos p)
  have one (x : Q) (a : x ∈ K) : ∃ w : T, dist x (w : Q) < δ/2 := by
    obtain ⟨z,b,h⟩ := mem_iUnion₂.mp (m a)
    exact ⟨⟨z,b⟩,h⟩
  obtain ⟨z,b⟩ := e
  obtain ⟨w,_⟩ := one z b
  have choose (x : Q) : ∃ u : T, x ∈ K → dist x (u : Q) < δ/2 := by
    by_cases a : x ∈ K
    · obtain ⟨v,g⟩ := one x a
      exact ⟨v,fun _ => g⟩
    exact ⟨w,fun h => (a h).elim⟩
  choose f g using choose
  refine ⟨T,fin,f,fun x a y b d => ?_⟩
  have c := g x a
  rw [d] at c
  exact (dist_triangle_right x y (f y : Q)).trans (by linarith [g y b])

theorem cover {X A : Type*} {T : X → X} {F : Set X} (e : F.Nonempty)
    {U : SetRel X X} {n : ℕ} (word : X → A) (S : Finset A)
    (all : ∀ x ∈ F, word x ∈ S)
    (close : ∀ x ∈ F, ∀ y ∈ F, word x = word y →
      ∀ i < n, (T^[i] x,T^[i] y) ∈ U) :
    ∃ s : Finset X, IsDynCoverOf T F U n s ∧ s.card ≤ S.card := by
  classical
  obtain ⟨z,b⟩ := e
  have choose (a : A) : ∃ x ∈ F, a ∈ word '' F → word x = a := by
    by_cases c : a ∈ word '' F
    · obtain ⟨x,u,rfl⟩ := c
      exact ⟨x,u,fun _ => rfl⟩
    exact ⟨z,b,fun t => (c t).elim⟩
  choose f m w using choose
  refine ⟨S.image f,?_,Finset.card_image_le⟩
  intro x a
  refine ⟨f (word x),Finset.mem_image_of_mem _ (all x a),mem_dynEntourage.mpr ?_⟩
  exact close x a _ (m _) (w _ (mem_image_of_mem word a)).symm

end SliceOscillations.Entropy.Labels
