import RealMultipliers.Words
import AnalyticOverlaps.FieldAmbient

/-! A domain may be unbounded. The compactness condition is on
each generator image closure. The two word orders are related
by list reversal, including at the level of derivatives. -/

noncomputable section
open Set
namespace RealMultipliers

variable {ι : Type*}

structure OpenFamily (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Prop where
  op : IsOpen Ω
  conn : IsConnected Ω
  letter : ∀ i, Embeds Ω (φ i)
  compact : ∀ i, IsCompact (closure (φ i '' Ω))
  moves : ∀ p ∈ Ω, ∃ i, φ i p ≠ p

namespace OpenFamily

variable {Ω : Set ℂ} {φ : ι → ℂ → ℂ} (F : OpenFamily Ω φ)

include F in
theorem regular (i : ι) (z : ℂ) (hz : z ∈ Ω) : deriv (φ i) z ≠ 0 :=
  no_critical F.op (F.letter i).hol (F.letter i).inj hz

theorem field_word (φ : ι → ℂ → ℂ) (w : List ι) :
    AnalyticOverlaps.Field.word φ w = word φ w.reverse := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [AnalyticOverlaps.Field.word,ih,List.reverse_cons,word_append]
    rfl

include F in
theorem nonreal (no : ¬ AllReal Ω φ) :
    ∃ f o, o ∈ Ω ∧ AnalyticOverlaps.Field.word φ f o = o ∧
      (deriv (AnalyticOverlaps.Field.word φ f) o).im ≠ 0 := by
  have _ := F.op
  unfold AllReal at no
  push Not at no
  obtain ⟨w,_,o,ho,fix,ne⟩ := no
  refine ⟨w.reverse,o,ho,?_⟩
  rw [field_word,List.reverse_reverse]
  exact ⟨fix,ne⟩

end OpenFamily
end RealMultipliers
