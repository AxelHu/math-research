import CutOverlaps.HistoryCrowding

/-! Extract fast distinct pairs from planar product crowding.
The original observation set can be much smaller than the compact
domain on which inverse branches are tested. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open MobiusOverlaps.Cuts Components TestGeometry

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A}

theorem no_lower_complex [Nonempty A] (live : E.Nonempty) (crowd : Products.Crowding φ E) :
    ¬ ExponentialLower φ E := by
  rintro ⟨c,hc,bound⟩
  obtain ⟨t,ht,all⟩ := crowd
  obtain ⟨n,cloud,small⟩ := ((all 1 zero_lt_one).and (beat_power hc)).exists
  rw [one_mul,Real.rpow_natCast] at cloud
  obtain ⟨U,many,words,close⟩ := cloud
  have two : (1:ℝ) < U.card := (Real.one_le_rpow (by norm_num) (by positivity)).trans_lt many
  obtain ⟨F,hF,G,hG,ne⟩ := Finset.one_lt_card.mp (show 1 < U.card by exact_mod_cast two)
  have represent (F : E → ℂ) (h : F ∈ U) : ∃ p : List A, p.length = n ∧
      ∀ x : E, AnalyticOverlaps.Field.word φ p x = F x := by
    obtain ⟨u,hu⟩ := words F h
    refine ⟨letters (extend u) 0 n,letters_length _ _ _,?_⟩
    intro x
    rw [word_at,hu]
    rfl
  obtain ⟨p,lp,hp⟩ := represent F hF
  obtain ⟨q,lq,hq⟩ := represent G hG
  have different : ¬ EqOn (AnalyticOverlaps.Field.word φ p)
      (AnalyticOverlaps.Field.word φ q) E := by
    intro same
    apply ne
    funext x
    exact (hp x).symm.trans ((same x.property).trans (hq x))
  have low := bound p q (lp.trans lq.symm) different
  rw [lp] at low
  apply small.not_ge
  refine low.trans (csSup_le (live.image _) ?_)
  rintro _ ⟨x,hx,rfl⟩
  dsimp only
  rw [←dist_eq_norm]
  have result := close G hG F hF ⟨x,hx⟩
  rw [← hq,← hp] at result
  exact result

end CutOverlaps.History
