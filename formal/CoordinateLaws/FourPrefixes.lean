import CoordinateLaws.CapLineCount

/-! Four possible input heights give at most four distinct upper
prefixes. Ordered adjacent crossings and increasing slopes certify
that all three proper prefixes lead above order one. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical
variable {ι : Type*} [Fintype ι] {c d e f : ι → ℕ} {q : ℝ} {a b t : ℕ}

theorem strict_before (h : meanLog d < meanLog e) (hq : q < crossing d e) :
    logValue q e < logValue q d :=
  lt_of_not_ge fun he => hq.not_ge ((right_iff h).mp he)

theorem strict_after (h : meanLog d < meanLog e) (hq : crossing d e < q) :
    logValue q d < logValue q e :=
  lt_of_not_ge fun he => hq.not_ge ((left_iff h).mp he)

theorem four_prefixes (hab : a < b) (hbt : b < t) (ht : t ≤ largest c)
    (hc : ∀ i, c i = a ∨ c i = b ∨ c i = t ∨ c i = largest c)
    {k : ℕ} (hk : k ∈ levels c) :
    fullPrefix c k = c ∨ fullPrefix c k = fullPrefix c b ∨
    fullPrefix c k = fullPrefix c t ∨ fullPrefix c k = fullPrefix c (largest c) := by
  have htop := (mem_Icc.mp hk).2
  rcases le_or_gt k a with h₁ | h₁
  · left
    funext i
    have hi := hc i
    exact if_pos (show k ≤ c i by omega)
  right
  rcases le_or_gt k b with h₂ | h₂
  · left
    funext i
    have hi := hc i
    simp only [fullPrefix,show k ≤ c i ↔ b ≤ c i by omega]
  right
  rcases le_or_gt k t with h₃ | h₃
  · left
    funext i
    have hi := hc i
    simp only [fullPrefix,show k ≤ c i ↔ t ≤ c i by omega]
  right
  funext i
  have hi := hc i
  simp only [fullPrefix,show k ≤ c i ↔ largest c ≤ c i by omega]

variable [Nonempty ι]

theorem upper_winner (hc : ∀ i, 0 < c i) (hq : 1 < q) (hd : d ∈ pool c)
    (hne : d ≠ c) (h : ∀ e, Maximizes q c e → e = d ∨ logValue q e < logValue q d) :
    d ∈ properUpper c := by
  have hq' := zero_le_one.trans hq.le
  have hu (e : ι → ℕ) (he : Maximizes q c e) : e = d :=
    (h e he).resolve_right (not_lt_of_ge (raw_max hq' he hd))
  obtain ⟨_,_,hm⟩ := finite_maximum hq' hc
  refine mem_filter.mpr ⟨hd,hne,q,hq,fun e => ⟨hu e,fun he => ?_⟩⟩
  rwa [he,← hu _ hm]

theorem count_prefix_chain (hc : ∀ i, 0 < c i) (hd : d ∈ pool c) (he : e ∈ pool c)
    (hf : f ∈ pool c)
    (hex : ∀ q : ℝ, 1 < q → ∀ g, Maximizes q c g → g = c ∨ g = d ∨ g = e ∨ g = f)
    (hm₁ : meanLog c < meanLog d) (hm₂ : meanLog d < meanLog e)
    (hm₃ : meanLog e < meanLog f) (h₀ : 1 < crossing c d)
    (h₁ : crossing c d < crossing d e) (h₂ : crossing d e < crossing e f) :
    (properUpper c).card = 3 := by
  have hdc : d ≠ c := fun h => hm₁.ne' (congrArg meanLog h)
  have hec : e ≠ c := fun h => (hm₁.trans hm₂).ne' (congrArg meanLog h)
  have hfc : f ≠ c := fun h => (hm₁.trans (hm₂.trans hm₃)).ne' (congrArg meanLog h)
  have hd' : d ∈ properUpper c := by
    obtain ⟨q, hq₁,hq₂⟩ := exists_between h₁
    have hq := h₀.trans hq₁
    apply upper_winner hc hq hd hdc
    intro g hg
    rcases hex q hq g hg with rfl | rfl | rfl | rfl
    · exact Or.inr (strict_after hm₁ hq₁)
    · exact Or.inl rfl
    · exact Or.inr (strict_before hm₂ hq₂)
    exact Or.inr ((strict_before hm₃ (hq₂.trans h₂)).trans (strict_before hm₂ hq₂))
  have he' : e ∈ properUpper c := by
    obtain ⟨q, hq₁,hq₂⟩ := exists_between h₂
    have hq := (h₀.trans h₁).trans hq₁
    apply upper_winner hc hq he hec
    intro g hg
    rcases hex q hq g hg with rfl | rfl | rfl | rfl
    · exact Or.inr ((strict_after hm₁ (h₁.trans hq₁)).trans (strict_after hm₂ hq₁))
    · exact Or.inr (strict_after hm₂ hq₁)
    · exact Or.inl rfl
    exact Or.inr (strict_before hm₃ hq₂)
  have hf' : f ∈ properUpper c := by
    let q := crossing e f + 1
    have hq₃ : crossing e f < q := lt_add_one _
    have hq₂ := h₂.trans hq₃
    have hq₁ := h₁.trans hq₂
    have hq := h₀.trans hq₁
    apply upper_winner hc hq hf hfc
    intro g hg
    rcases hex q hq g hg with rfl | rfl | rfl | rfl
    · exact Or.inr ((strict_after hm₁ hq₁).trans
        ((strict_after hm₂ hq₂).trans (strict_after hm₃ hq₃)))
    · exact Or.inr ((strict_after hm₂ hq₂).trans (strict_after hm₃ hq₃))
    · exact Or.inr (strict_after hm₃ hq₃)
    exact Or.inl rfl
  have hu : properUpper c = {d,e,f} := by
    ext g
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hg
      obtain ⟨_,hne,q,hq,h⟩ := mem_filter.mp hg
      exact (hex q hq g ((h g).mpr rfl)).resolve_left hne
    rintro (rfl | rfl | rfl)
    · exact hd'
    · exact he'
    exact hf'
  have hde : d ≠ e := fun h => hm₂.ne (congrArg meanLog h)
  have hdf : d ≠ f := fun h => (hm₂.trans hm₃).ne (congrArg meanLog h)
  have hef : e ≠ f := fun h => hm₃.ne (congrArg meanLog h)
  rw [hu]
  simp [hde,hdf,hef]

def orderedPrefixes (c : ι → ℕ) (b t : ℕ) : Prop :=
  let d := fullPrefix c b
  let e := fullPrefix c t
  let f := fullPrefix c (largest c)
  meanLog c < meanLog d ∧ meanLog d < meanLog e ∧ meanLog e < meanLog f ∧
    1 < crossing c d ∧ crossing c d < crossing d e ∧ crossing d e < crossing e f

theorem four_prefix_count (hc : ∀ i, 0 < c i) (hab : a < b) (hbt : b < t)
    (ht : t ≤ largest c) (hset : ∀ i, c i = a ∨ c i = b ∨ c i = t ∨ c i = largest c)
    (horder : orderedPrefixes c b t) : (properUpper c).card = 3 := by
  have hmem (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ largest c) : fullPrefix c k ∈ pool c :=
    mem_union.mpr (Or.inr (mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk,hk'⟩,rfl⟩))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := horder
  refine count_prefix_chain hc (hmem b (by omega) (by omega)) (hmem t (by omega) ht)
    (hmem (largest c) (by omega) le_rfl) ?_ h₁ h₂ h₃ h₄ h₅ h₆
  intro q hq g hg
  obtain ⟨k,hk,he⟩ := optimal_shape (zero_le_one.trans hq.le) hg
  rw [candidate,if_neg hq.not_ge] at he
  rw [he]
  exact four_prefixes hab hbt ht hset hk

end CoordinateLaws.Optimal
