import CutOverlaps.HeavyNeighbors

/-! Count occupied derivative-grid cells in a box. For a set
lying on both sides of a branch cut one may use several charts,
provided the diameter estimate holds separately in each chart. -/

noncomputable section
open Set
open scoped Classical
namespace CutOverlaps.Angles
open Phase

variable {X I T : Type*}

def tile (f : X → I → ℝ) (L : ℕ) (x : X) :=
  {u : X | (fun i => digit L 0 (f u i)) = fun i => digit L 0 (f x i)}

variable [Fintype I]

theorem tile_cover (f : X → I → ℝ) (z : I → ℝ) (L C : ℕ) :
    ∃ U : Finset (Set X), U.card ≤ boxes I C ∧
      ∀ x, (∀ i, |f x i - z i| ≤ C*period L) → tile f L x ∈ U := by
  let q (i) := digit L 0 (z i)
  let F (e : I → Fin (2*C+1)) :=
    {u : X | (fun i => digit L 0 (f u i)) = fun i => q i + ((e i).val:ℤ) - C}
  refine ⟨Finset.univ.image F,Finset.card_image_le.trans ?_,?_⟩
  · simp [boxes]
  intro x near
  let w (i) := digit L 0 (f x i)
  have lo (i) : q i ≤ w i + C := neighbor (by rw [abs_sub_comm]; exact near i)
  have hi (i) : w i ≤ q i + C := neighbor (near i)
  let e : I → Fin (2*C+1) := fun i =>
    ⟨(w i + C - q i).toNat,by have := hi i; omega⟩
  have eq : w = fun i => q i + ((e i).val:ℤ) - C := by
    funext i
    have := lo i
    dsimp only [e]
    omega
  refine Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩
  change {u : X | (fun i => digit L 0 (f u i)) = _} =
    {u : X | (fun i => digit L 0 (f u i)) = w}
  rw [eq]

theorem chart_cover [Fintype T] (f : X → I → ℝ) (tag : X → T) (L C : ℕ) (S : Set X)
    (close : ∀ x ∈ S, ∀ y ∈ S, tag x = tag y → ∀ i, |f x i - f y i| ≤ C*period L) :
    ∃ U : Finset (Set X), U.card ≤ Fintype.card T * boxes I C ∧
      ∀ x ∈ S, tile f L x ∈ U := by
  have per (t : T) : ∃ U : Finset (Set X), U.card ≤ boxes I C ∧
      ∀ x ∈ S, tag x = t → tile f L x ∈ U := by
    by_cases h : ∃ y ∈ S, tag y = t
    · obtain ⟨y,hy,rfl⟩ := h
      obtain ⟨U,cost,cover⟩ := tile_cover f (f y) L C
      exact ⟨U,cost,fun x hx eq => cover x (close x hx y hy eq)⟩
    exact ⟨∅,Nat.zero_le _,fun x hx eq => (h ⟨x,hx,eq⟩).elim⟩
  choose U cost cover using per
  refine ⟨Finset.univ.biUnion U,?_,fun x hx =>
    Finset.mem_biUnion.mpr ⟨tag x,Finset.mem_univ _,cover _ x hx rfl⟩⟩
  refine Finset.card_biUnion_le.trans ?_
  exact (Finset.sum_le_sum (fun t _ => cost t)).trans_eq (by simp)

end CutOverlaps.Angles
