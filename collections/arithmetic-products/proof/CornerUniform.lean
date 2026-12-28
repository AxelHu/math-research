import CornerMass
import CornerExact
import CornerGap

/-!
# Changing the order of quantifiers

Any violation of a first-generation gap at the upper endpoint produces
an exact coincidence at a (possibly smaller) parameter. Touching itself
is harmless. This argument uses neither external projection theorem.
-/

noncomputable section
namespace CornerProjection.Ratio
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal MeasureTheory

variable (p : Ratio)

theorem finite_root {b t : ℝ} (hb : 0 < b)
    (hs : (1-p.d)*b < p.d*(1+t)) :
    ∃ (q : Ratio) (n : ℕ), q.d ≤ p.d ∧ (1-q.d)*b = q.d*(1+t)*(1-q.d^n) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one p.pos.le p.lt_one
  have hl : Tendsto (fun n : ℕ => p.d*(1+t)*(1-p.d^n)) atTop (𝓝 (p.d*(1+t))) := by
    simpa only [sub_zero,mul_one] using ((hp.const_sub 1).const_mul (p.d*(1+t)))
  obtain ⟨n,hn⟩ := (hl.eventually_const_lt hs).exists
  let f (x : ℝ) := x*(1+t)*(1-x^n) - (1-x)*b
  have h₀ : f 0 < 0 := by simpa [f] using hb
  have h₁ : 0 < f p.d := sub_pos.mpr hn
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨x,⟨hx,hx'⟩,he⟩ :=
    intermediate_value_Icc p.pos.le hc.continuousOn (show (0:ℝ) ∈ Icc (f 0) (f p.d)
      from ⟨h₀.le,h₁.le⟩)
  have hx₀ : 0 < x := hx.lt_of_ne (fun hh => h₀.ne (hh.symm ▸ he))
  exact ⟨⟨x,hx₀,hx'.trans p.small⟩,n,hx',(sub_eq_zero.mp he).symm⟩

theorem gap_needed {i j : Fin 4} (hij : i ≠ j) {t b : ℝ} (hb : 0 ≤ b)
    (hgap : ∀ q : Ratio, q.offset t j - q.offset t i = (1-q.d)*b)
    (h : ∀ q : Ratio, q.d ≤ p.d → 0 < q.critical t) :
    p.d*(1+t) ≤ (1-p.d)*b := by
  by_contra! hh
  rcases hb.eq_or_lt with he|hb'
  · exact (h p le_rfl).ne' (p.overlap_root hij (n := 0) (by rw [hgap,← he]; ring))
  obtain ⟨q,n,hq,hr⟩ := p.finite_root hb' hh
  exact (h q hq).ne' (q.overlap_root hij (n := n) ((hgap q).trans hr))

theorem uniform_slopes {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∀ q : Ratio, q.d ≤ p.d → 0 < q.critical t) ↔
    t ∈ Icc (p.d/(1-2*p.d)) (1-2*p.d) := by
  have hd : 0 < 1-2*p.d := by linarith [p.small]
  constructor
  · intro h
    have hn : bottomLetter ≠ leftLetter := digits.symm.injective.ne (by decide)
    have hn' : leftLetter ≠ rightLetter := digits.symm.injective.ne (by decide)
    have h₁ := p.gap_needed hn ht.1 (by
      intro q
      norm_num [offset,bottomLetter,leftLetter,bit]
      ring) h
    have h₂ := p.gap_needed hn' (sub_nonneg.mpr ht.2) (by
      intro q
      norm_num [offset,leftLetter,rightLetter,bit]
      ring) h
    exact ⟨(div_le_iff₀ hd).mpr (by linarith), by linarith⟩
  · rintro ⟨hl,hu⟩ q hq
    have hq' : 0 < 1-2*q.d := by linarith
    apply q.hulls_positive ht.1
    apply q.folded_hulls _ (by linarith)
    rw [div_le_iff₀ hq']
    have h₁ := (div_le_iff₀ hd).mp hl
    linarith [mul_le_mul_of_nonneg_right hq ht.1]

theorem uniform_ninth {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∀ q : Ratio, q.d ≤ 1/9 → 0 < q.critical t) ↔ t ∈ Icc (1/7:ℝ) (7/9) := by
  let q : Ratio := ⟨1/9,by norm_num,by norm_num⟩
  convert q.uniform_slopes ht using 1
  norm_num [q]

theorem touching {p : Ratio} :
    (1-2*p.d)/p.d ∈ p.collisions ∧ 0 < p.critical ((1-2*p.d)/p.d) :=
  ⟨p.contact,p.contact_positive⟩

end CornerProjection.Ratio
