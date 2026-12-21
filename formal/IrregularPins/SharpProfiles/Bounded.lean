import IrregularPins.SharpProfiles.Disjoint
import IrregularPins.SharpProfiles.Envelope

/-! Uniform boundedness of scores with arbitrary anticipation. Only b-a is charged. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles


variable {d h q t x c a : ℝ} {f : ℝ → ℝ}

theorem Parameters.qle (P : Parameters d h q t) : q ≤ d-1 := by linarith [P.quota,P.dim]

theorem Parameters.alpha_cap (P : Parameters d h q t) : alpha h*d ≤ d-1 := by
  rw [alpha,div_mul_eq_mul_div,div_le_iff₀ P.hpos]
  linarith only [P.dim]

theorem M_anchor (P : Parameters d h q t) (F : Profile d t f) (hc : 0 ≤ c)
    (hca : c ≤ a) (ha : a ≤ 1) : M f h q c a ≤ L f (d-1) c a := by
  refine max_le (L_mono F hc hca ha P.qle) (max_le ?_ ?_)
  · refine L_lower F hc hca ha ?_
    intro u hu
    have h₁ := mul_le_mul_of_nonneg_right P.alpha_lt.le
      (sub_nonneg.mpr (F.mono (show c ∈ Icc (0:ℝ) 1 from ⟨hc,hca.trans ha⟩)
        ⟨hc.trans hu.1,hu.2.trans ha⟩ hu.1))
    have h₂ := mul_le_mul_of_nonneg_left (F.slope (hc.trans hu.1) hu.2 ha) P.alpha_pos.le
    have h₃ := mul_le_mul_of_nonneg_right P.alpha_cap (sub_nonneg.mpr hu.2)
    linarith only [h₁,h₂,h₃]
  · refine L_lower F hc hca ha ?_
    intro u hu
    linarith only [F.slope (hc.trans hu.1) hu.2 ha,hu.1]

theorem price_cap (P : Parameters d h q t) (F : Profile d t f) (hx : x ≤ 1)
    {z : Ticket} (H : Valid x z) : price f d h q z ≤ d*z.b - d*z.a := by
  have hb := H.right.trans hx
  have hl := H.length.le
  have ha := hl.trans hb
  have hs := F.slope H.start hl hb
  have hm := M_anchor P F H.left H.anchor ha
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂
  unfold price M
  rw [sub_le_iff_le_add]
  refine max_le ?_ (max_le ?_ ?_)
  · have ht : q ≤ d := P.floor.trans P.cap
    have hd := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hl)
    linarith only [h₁,hd,L_increment F q H.left H.anchor hl hb]
  · have hd := mul_le_mul_of_nonneg_right P.alpha_lt.le
      (sub_nonneg.mpr (F.mono ⟨H.start,ha⟩ ⟨H.start.trans hl,hb⟩ hl))
    linarith only [h₂,hd,hs]
  · linarith only [h₃,hs,hl]

theorem scores_bound (P : Parameters d h q t) (F : Profile d t f)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∀ v ∈ scores f d h q x, v ≤ d*x := by
  rintro _ ⟨l,H,rfl⟩
  have hm : Monotone (fun r => d*r) := fun _ _ hh => mul_le_mul_of_nonneg_left hh P.dpos.le
  simpa only [mul_zero,sub_zero] using disjoint_sum H hx (price f d h q) _ hm
    (fun z hz => price_cap P F hx' (H.valid z hz))

theorem scores_bdd (P : Parameters d h q t) (F : Profile d t f)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : BddAbove (scores f d h q x) :=
  ⟨d*x,fun _ hv => scores_bound P F hx hx' _ hv⟩

theorem scores_zero (f : ℝ → ℝ) (d h q x : ℝ) : 0 ∈ scores f d h q x :=
  ⟨[],⟨by simp,by simp⟩,rfl⟩

theorem scores_nonempty (f : ℝ → ℝ) (d h q x : ℝ) : (scores f d h q x).Nonempty :=
  ⟨0,scores_zero f d h q x⟩

theorem T_upper {d h q : ℝ} (f : ℝ → ℝ) (G : ℝ → ℝ) (hg : Monotone G)
    (hw : ∀ z, Valid 1 z → price f d h q z ≤ G z.b - G z.a) :
    T f d h q ≤ G 1 - G 0 := by
  apply csSup_le (scores_nonempty f d h q 1)
  rintro _ ⟨l,H,rfl⟩
  exact disjoint_sum H zero_le_one _ _ hg (fun z hz => hw z (H.valid _ hz))

end SharpProfiles
