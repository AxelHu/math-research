module

public import FourCount.Rank

@[expose] public section

open Module

namespace FourCount

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- A subspace on which the map is injective, disjoint from its image. -/
def FreePair (T : V →ₗ[F] V) (D : Submodule F V) : Prop :=
  ∀ y ∈ D, T y ∈ D → y = 0

lemma FreePair.dimension {T : V →ₗ[F] V} {D : Submodule F V} (h : FreePair T D) :
    finrank F (D ⊔ D.map T : Submodule F V) = 2 * finrank F D := by
  have hinj : Function.Injective (T.domRestrict D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change T x = 0 at hx
    exact Subtype.ext (h x x.2 (by rw [hx]; exact zero_mem _))
  have hi : D ⊓ D.map T = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hd, y, hy, rfl⟩ := Submodule.mem_inf.mp hx
    rw [h y hy hd, map_zero]
    exact zero_mem _
  have hr := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_domRestrict] at hr
  have he := D.finrank_sup_add_finrank_inf_eq (D.map T)
  rw [hi, finrank_bot, add_zero, hr, ← two_mul] at he
  exact he

lemma zero_or_one (a : F) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma adjoin_one {x : V} {D : Submodule F V} (hx : x ∉ D) :
    finrank F (D ⊔ (F ∙ x) : Submodule F V) = finrank F D + 1 := by
  have hi : D ⊓ (F ∙ x) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hd, hs⟩ := Submodule.mem_inf.mp hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hs
    rcases zero_or_one a with rfl | rfl
    · rw [zero_smul]
      exact zero_mem _
    · rw [one_smul] at hd
      exact (hx hd).elim
  have hne : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
  have he := D.finrank_sup_add_finrank_inf_eq (F ∙ x)
  rw [hi, finrank_bot, add_zero, finrank_span_singleton hne] at he
  exact he

omit [Module.Finite F V] in
lemma FreePair.grow {T : V →ₗ[F] V} {D : Submodule F V} (h : FreePair T D) {x : V}
    (hx : x ∉ (D ⊔ D.map T : Submodule F V))
    (ht : T x ∉ (D ⊔ D.map T : Submodule F V))
    (hs : x - T x ∉ (D ⊔ D.map T : Submodule F V)) :
    FreePair T (D ⊔ F ∙ x) := by
  let B := D ⊔ D.map T
  have h1 : D ≤ B := le_sup_left
  have h2 : D.map T ≤ B := le_sup_right
  intro w hw he
  obtain ⟨y,hy,y',hy',rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨z,hz,z',hz',eq⟩ := Submodule.mem_sup.mp he
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy'
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz'
  rw [map_add, map_smul] at eq
  have ht' : T y ∈ B := h2 ⟨y,hy,rfl⟩
  have hz' : z ∈ B := h1 hz
  have heq : b • x - a • T x = T y - z := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ z]
    exact eq
  have hm : b • x - a • T x ∈ B := by rw [heq]; exact B.sub_mem ht' hz'
  rcases zero_or_one a with rfl | rfl <;> rcases zero_or_one b with rfl | rfl
  · simp only [zero_smul, add_zero] at eq ⊢
    exact h y hy (eq ▸ hz)
  · simp only [one_smul, zero_smul, sub_zero] at hm
    exact (hx hm).elim
  · simp only [zero_smul, one_smul, zero_sub] at hm
    have r := B.neg_mem hm
    rw [neg_neg] at r
    exact (ht r).elim
  · simp only [one_smul] at hm
    exact (hs hm).elim

theorem exists_pair {n : ℕ} (H C : Mat n) (hH : IsUnit H)
    (hc : C.transpose * H + H * C = H) (s : ℕ) (hs : 4 * s ≤ n) :
    ∃ D : Submodule F (Space n), FreePair (Matrix.toLin' C) D ∧ finrank F D = s := by
  induction s with
  | zero =>
    refine ⟨⊥, ?_, finrank_bot _ _⟩
    intro x hx _
    simpa using hx
  | succ s ih =>
    let T := Matrix.toLin' C
    let S : Space n →ₗ[F] Space n := LinearMap.id - T
    obtain ⟨D,hd,he⟩ := ih (by omega)
    let B := D ⊔ D.map T
    have hb : finrank F B = 2 * s := hd.dimension.trans (by rw [he])
    obtain ⟨hk,hl⟩ := small_kernels H C hH hc
    change 2 * finrank F (LinearMap.ker T) ≤ n at hk
    change 2 * finrank F (LinearMap.ker S) ≤ n at hl
    have ba : finrank F B + 2 ≤ finrank F (Space n) := by
      rw [dim_space, hb]
      omega
    have bb : finrank F (B.comap T) + 2 ≤ finrank F (Space n) := by
      rw [dim_space]
      have hi := preimage_bound B T
      rw [hb] at hi
      linarith only [hi, hk, hl, hs]
    have bc : finrank F (B.comap S) + 2 ≤ finrank F (Space n) := by
      rw [dim_space]
      have hi := preimage_bound B S
      rw [hb] at hi
      linarith only [hi, hk, hl, hs]
    obtain ⟨x,hx,ht,hu⟩ := avoid_three _ _ _ ba bb bc
    have hdx : x ∉ D := fun h => hx ((show D ≤ B from le_sup_left) h)
    exact ⟨_,hd.grow hx ht hu, (adjoin_one hdx).trans (by rw [he])⟩

end

end FourCount
