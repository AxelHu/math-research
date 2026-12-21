import LocalPollard.PeriodicScoreCompression

/-! Finite-dimensional envelope of the periodic problem.
The hypotheses use the split masses, the four-term lower bound for J and
an upper bound on the sliding-window threshold. No realization theorem
for the underlying functions is assumed or asserted here. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

def envelope (θ r h : ℝ) (test : ℝ → ℝ) : Set ℝ :=
  {s | ∃ p x q y a b J : ℝ, Split θ p x ∧ Split θ q y ∧ a ∈ Icc (0 : ℝ) 1 ∧
    b ∈ Icc (0 : ℝ) (test a) ∧ splitCost θ r p x q y a ≤ J ∧
    (arcCost (splitMass θ r p x) (splitMass θ r q y) b - J)/h = s}

def centered (θ r h : ℝ) (test : ℝ → ℝ) : Set ℝ :=
  cubeScores (fun p q a => layerGap θ r p q a (test a)/h)

variable {θ r h p q x y a b J : ℝ} {test : ℝ → ℝ}

theorem centered_subset (hθ : 0 ≤ θ) (ht : ∀ a ∈ Icc (0 : ℝ) 1, test a ∈ Icc (0 : ℝ) 1)
    (r h : ℝ) : centered θ r h test ⊆ envelope θ r h test := by
  rintro _ ⟨p,hp,q,hq,a,ha,rfl⟩
  refine ⟨p,min p θ,q,min q θ,a,test a,layerCost θ r p q a,
    split_center hθ hp,split_center hθ hq,ha,⟨(ht a ha).1,le_rfl⟩,(layerCost_eq θ r p q a).ge,?_⟩
  dsimp only
  rw [layerGap,foldedMass_eq,foldedMass_eq]

theorem envelope_compress (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hh : 0 < h) {s : ℝ} (hs : s ∈ envelope θ r h test) :
    ∃ t ∈ centered θ r h test, s ≤ t := by
  obtain ⟨p,x,q,y,a,b,J,hx,hy,ha,hb,hj,rfl⟩ := hs
  obtain ⟨u,hu,v,hv,he,hf,hc⟩ := split_compress hθ hr hx hy ha
  refine ⟨layerGap θ r u v a (test a)/h,⟨u,hu,v,hv,a,ha,rfl⟩,?_⟩
  have hx' := (foldedMass_bounds hθ hr hu).1
  have hy' := (foldedMass_bounds hθ hr hv).1
  have htest := arcCost_mono hb.1 hb.2 hx' hy'
  rw [← arcCost_turn _ _ b, ← arcCost_turn _ _ (test a)] at htest
  rw [← he,← hf,layerGap]
  exact div_le_div_of_nonneg_right (sub_le_sub htest (hc.trans hj)) hh.le

theorem envelope_sup (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hh : 0 < h) (ht : ∀ a ∈ Icc (0 : ℝ) 1, test a ∈ Icc (0 : ℝ) 1)
    (hu : BddAbove (centered θ r h test)) :
    sSup (envelope θ r h test) = sSup (centered θ r h test) := by
  have hs : centered θ r h test ⊆ envelope θ r h test := centered_subset hθ.1 ht r h
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hn : (centered θ r h test).Nonempty :=
    ⟨_,0,hz,0,hz,0,hz,rfl⟩
  have hu' : sSup (centered θ r h test) ∈ upperBounds (envelope θ r h test) := by
    intro s hmem
    obtain ⟨t,ht',hle⟩ := envelope_compress hθ hr hh hmem
    exact hle.trans (le_csSup hu ht')
  exact le_antisymm (csSup_le (hn.mono hs) hu') (csSup_le_csSup ⟨_,hu'⟩ hn hs)

private theorem id_test : ∀ a ∈ Icc (0 : ℝ) 1, id a ∈ Icc (0 : ℝ) 1 := fun _ ha => ha

private theorem window_test (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) :
    ∀ a ∈ Icc (0 : ℝ) 1, window θ h a ∈ Icc (0 : ℝ) 1 := by
  intro a ha
  have hb := window_le hθ ⟨hh.1.le,hh.2⟩ ha
  exact ⟨hb.1,hb.2.trans ha.2⟩

theorem exact_envelope_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) :
    sSup (envelope θ h h id) ∈ Icc (periodValue θ-3*h/2) (periodValue θ+5*h/4) := by
  have hu : BddAbove (centered θ h h id) := by
    refine ⟨periodValue θ + 5*h/4,?_⟩
    rintro _ ⟨p,hp,q,hq,a,ha,rfl⟩
    exact exactRatio_le hθ hh hp hq ha
  rw [envelope_sup hθ ⟨hh.1.le,hh.2⟩ hh.1 id_test hu]
  exact exact_sup_bounds hθ hh

theorem short_envelope_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1) :
    sSup (envelope θ (shortPeriod θ h) h (window θ h)) ∈
      Icc (shortValue θ-25*h/16) (shortValue θ+7*h/4) := by
  have hr := (shortPeriod_bounds hθ ⟨hh.1.le,hh.2⟩).1
  have hu : BddAbove (centered θ (shortPeriod θ h) h (window θ h)) := by
    refine ⟨shortValue θ + 7*h/4,?_⟩
    rintro _ ⟨p,hp,q,hq,a,ha,rfl⟩
    exact shortRatio_le hθ hh hp hq ha
  rw [envelope_sup hθ hr hh.1 (window_test hθ hh) hu]
  exact short_sup_bounds hθ hh

/-- Direct use with an arbitrary split satisfying the four-cost lower bound. -/
theorem exact_split_bound (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hx : Split θ p x) (hy : Split θ q y) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) a) (hj : splitCost θ h p x q y a ≤ J) :
    (arcCost (splitMass θ h p x) (splitMass θ h q y) b - J)/h ≤ periodValue θ + 5*h/4 := by
  have hs : (arcCost (splitMass θ h p x) (splitMass θ h q y) b - J)/h ∈ envelope θ h h id :=
    ⟨p,x,q,y,a,b,J,hx,hy,ha,hb,hj,rfl⟩
  obtain ⟨_,⟨u,hu,v,hv,c,hc,rfl⟩,hle⟩ :=
    envelope_compress hθ ⟨hh.1.le,hh.2⟩ hh.1 hs
  exact hle.trans (exactRatio_le hθ hh hu hv hc)

theorem short_split_bound (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hx : Split θ p x) (hy : Split θ q y) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) (window θ h a)) (hj : splitCost θ (shortPeriod θ h) p x q y a ≤ J) :
    (arcCost (splitMass θ (shortPeriod θ h) p x) (splitMass θ (shortPeriod θ h) q y) b - J)/h ≤
      shortValue θ + 7*h/4 := by
  have hr := (shortPeriod_bounds hθ ⟨hh.1.le,hh.2⟩).1
  have hs : (arcCost (splitMass θ (shortPeriod θ h) p x) (splitMass θ (shortPeriod θ h) q y) b - J)/h
      ∈ envelope θ (shortPeriod θ h) h (window θ h) :=
    ⟨p,x,q,y,a,b,J,hx,hy,ha,hb,hj,rfl⟩
  obtain ⟨_,⟨u,hu,v,hv,c,hc,rfl⟩,hle⟩ := envelope_compress hθ hr hh.1 hs
  exact hle.trans (shortRatio_le hθ hh hu hv hc)

end LocalPollard.PeriodicScore
