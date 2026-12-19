import CoordinateLaws.GapChain
import CoordinateLaws.CapLineCount

/-! Count the leading caps in a whole gap from the nine comparisons at
its right end, including the left endpoint and excluding the right. -/

noncomputable section

namespace CoordinateLaws.Optimal
open Finset Real Classical

variable {ι : Type*} [Fintype ι] {c : ι → ℕ} {a b : ℕ}

def regularGap (c : ι → ℕ) (a b : ℕ) : Prop :=
  1 ≤ a ∧ b ≤ largest c ∧ ∃ (L : ℕ) (d ε : ℝ),
    10 ≤ L ∧ a + L < b ∧ ε ≤ 1/6 ∧ d + ε ≤ 7 ∧
    GapFit (gapDelta (capLog c) (capEntropy c) b) L d ε ∧
    (∀ n, a < n → n ≤ b-L → RecordStep (capLog c) (capEntropy c) n) ∧
    ∀ l ∈ Icc 1 L, ∀ j, b < j → j ≤ largest c →
      unitSecant (capLog c) (capEntropy c) (b-l) <
        secant (capLog c) (capEntropy c) (b-l) j

def skippedNine (c : ι → ℕ) (b : ℕ) : Finset ℕ :=
  (Icc 1 9).filter fun l =>
    secant (capLog c) (capEntropy c) (b-l) b ≤
    secant (capLog c) (capEntropy c) (b-l-1) (b-l)

theorem regularGap.length (h : regularGap c a b) : a + 10 < b := by
  obtain ⟨_,_,_,_,_,hL,hg,_⟩ := h
  omega

theorem skippedNine_eq (c : ι → ℕ) (hb : 9 ≤ b) :
    skippedNine c b = missingCaps (gapDelta (capLog c) (capEntropy c) b) 9 := by
  ext l
  by_cases hl : l ∈ Icc 1 9
  · have hlb := (mem_Icc.mp hl).2.trans hb
    simp only [skippedNine,missingCaps,mem_filter,gapDelta,Nat.sub_add_cancel hlb,sub_nonpos]
  simp only [skippedNine,missingCaps,mem_filter,hl,false_and]

variable [Nonempty ι]

theorem regularGap.leads (h : regularGap c a b) (hc : ∀ i, 0 < c i)
    {l : ℕ} (hl : l ∈ Icc 1 (b-a)) :
    b-l ∈ leadingCaps c ↔ l ∉ skippedNine c b := by
  obtain ⟨ha,hm,L,d,ε,hL,hg,he,hd,hfit,hfront,hfar⟩ := h
  obtain ⟨hl₁,hl₂⟩ := mem_Icc.mp hl
  have hk : b-l ∈ levels c := mem_Icc.mpr ⟨by omega,by omega⟩
  rw [leadingCaps,mem_filter,and_iff_right hk,leadsBelow_iff hc hk,
    skippedNine_eq c (by omega : 9 ≤ b)]
  exact hfit.chain (capLog_strict c) ha hg hm hL he hd hfront hfar hl

theorem regularGap.count (h : regularGap c a b) (hc : ∀ i, 0 < c i) :
    (leadingCaps c ∩ Ico a b).card + (skippedNine c b).card = b-a := by
  let S := Icc 1 (b-a) \ skippedNine c b
  have hg := h.length
  have hs : skippedNine c b ⊆ Icc 1 (b-a) := by
    intro l hl
    obtain ⟨hl₁,hl₂⟩ := mem_Icc.mp (mem_filter.mp hl).1
    exact mem_Icc.mpr ⟨hl₁,by omega⟩
  have he : leadingCaps c ∩ Ico a b = S.image (b - ·) := by
    ext k
    rw [mem_inter,mem_Ico,mem_image]
    constructor
    · rintro ⟨hk,hak,hkb⟩
      have hl : b-k ∈ Icc 1 (b-a) := mem_Icc.mpr ⟨by omega,by omega⟩
      have heq : b-(b-k) = k := by omega
      refine ⟨b-k,mem_sdiff.mpr ⟨hl,(h.leads hc hl).mp ?_⟩,heq⟩
      rwa [heq]
    rintro ⟨l,hl,rfl⟩
    obtain ⟨hl',hn⟩ := mem_sdiff.mp hl
    obtain ⟨hl₁,hl₂⟩ := mem_Icc.mp hl'
    exact ⟨(h.leads hc hl').mpr hn,by omega,by omega⟩
  have hinj : Set.InjOn (fun l => b-l) (S : Set ℕ) := by
    intro l hl r hr heq
    have hl' := (mem_Icc.mp (mem_sdiff.mp hl).1).2
    have hr' := (mem_Icc.mp (mem_sdiff.mp hr).1).2
    change b-l = b-r at heq
    omega
  rw [he,card_image_of_injOn hinj]
  simpa [S,Nat.card_Icc] using card_sdiff_add_card_eq_card hs

end CoordinateLaws.Optimal
