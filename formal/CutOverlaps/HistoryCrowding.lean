import CutOverlaps.HistoryReal

/-! A crowded report supplies distinct interval maps with no
exponential lower bound, even when many words agree exactly. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

open MobiusOverlaps.Cuts Components TestGeometry

variable {A : Type*} {f : A → ℝ → ℝ} {I : Set ℝ}
    {φ : A → ℂ → ℂ} {n : ℕ}

theorem beat_power {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, tolerance (magnitude n) < c^n := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1/2:ℝ) < 1)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 4] with n nk hn
  have hm : ((k*n:ℕ):ℝ) ≤ magnitude n := by
    apply le_trans _ (square hn)
    rw [Nat.cast_mul,sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr nk) (by positivity)
  refine (tolerance_anti hm).trans_lt ?_
  rw [tolerance_nat,pow_mul]
  exact pow_lt_pow_left₀ hk (by positivity) (by omega)

theorem word_at (φ : A → ℂ → ℂ) (x : Path A) (n : ℕ) :
    AnalyticOverlaps.Field.word φ (letters x 0 n) = composeMaps φ n x := by
  rw [act]
  simp

theorem no_lower [Nonempty A] (trace : Lift.Trace f φ I) (live : I.Nonempty)
    (inv : ∀ a, MapsTo (f a) I I) (crowd : Products.Crowding f I) :
    ¬ ExponentialLower φ (Lift.line I) := by
  rintro ⟨c,hc,bound⟩
  obtain ⟨t,ht,all⟩ := crowd
  obtain ⟨n,cloud,small⟩ := ((all 1 zero_lt_one).and (beat_power hc)).exists
  rw [one_mul,Real.rpow_natCast] at cloud
  obtain ⟨U,many,words,close⟩ := cloud
  have two : (1:ℝ) < U.card := (Real.one_le_rpow (by norm_num) (by positivity)).trans_lt many
  obtain ⟨F,hF,G,hG,ne⟩ := Finset.one_lt_card.mp (show 1 < U.card by exact_mod_cast two)
  have represent (F : I → ℝ) (h : F ∈ U) : ∃ p : List A, p.length = n ∧
      ∀ x, ∀ hx : x ∈ I, AnalyticOverlaps.Field.word φ p x = (F ⟨x,hx⟩:ℂ) := by
    obtain ⟨w,hw⟩ := words F h
    refine ⟨letters (extend w) 0 n,letters_length _ _ _,?_⟩
    intro x hx
    rw [word_at,trace.words inv _ _ hx,hw]
    rfl
  obtain ⟨p,lp,hp⟩ := represent F hF
  obtain ⟨q,lq,hq⟩ := represent G hG
  have different : ¬ EqOn (AnalyticOverlaps.Field.word φ p)
      (AnalyticOverlaps.Field.word φ q) (Lift.line I) := by
    intro same
    apply ne
    funext x
    have eq := same (show (x.val:ℂ) ∈ Lift.line I from ⟨x.val,x.property,rfl⟩)
    rw [hp _ x.property,hq _ x.property] at eq
    exact Complex.ofReal_injective eq
  have low := bound p q (lp.trans lq.symm) different
  rw [lp] at low
  apply small.not_ge
  refine low.trans (csSup_le ((Lift.line_live live).image _) ?_)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  dsimp only
  rw [←dist_eq_norm,hq x hx,hp x hx,Complex.isometry_ofReal.dist_eq]
  exact close G hG F hF ⟨x,hx⟩

end CutOverlaps.History
