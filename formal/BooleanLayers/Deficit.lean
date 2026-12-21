import BooleanLayers.Finite

/-! Keeping the strict loss on the right-hand prefix gives a finite-size
correction even before the escort order is fixed. -/

noncomputable section
namespace BooleanLayers

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem imbalance {P d w L g : ℝ} (hp : 0 < P) (hd : 0 < d) (hw : 0 < w)
    (hu : P ≤ L + d) (hg : 0 < g) (h₁ : g ≤ (P-L)*w)
    (h₂ : g ≤ (L+d-P)*(1/(P+d)-w)) :
    g + (d*w)^2 ≤ d*w*(1-P*w) := by
  have hz := add_pos hp hd
  have h₃ : 0 < 1/(P+d)-w :=
    pos_of_mul_pos_right (hg.trans_le h₂) (sub_nonneg.mpr hu)
  have h₄ : 0 < 1-(P+d)*w := by
    rw [sub_pos,mul_comm]
    exact (lt_div_iff₀ hz).mp (sub_pos.mp h₃)
  have h₅ := mul_le_mul_of_nonneg_left h₁ h₄.le
  have h₆ := mul_le_mul_of_nonneg_left h₂ (mul_pos hz hw).le
  have he : (P+d)*w*((L+d-P)*(1/(P+d)-w)) = (1-(P+d)*w)*((L+d-P)*w) := by
    field_simp
  rw [he] at h₆
  linarith only [h₅,h₆]

namespace Table

variable (T : Table ι) {P : ℝ} {A : Finset ι} {a : ι}

theorem deficit (hp : T.IsBest P) (ha : T.EventBest A)
    (hmax : ∀ i, T.p i ≤ T.p a) (hg : T.risk P < T.delta A) :
    ∃ i, (T.delta A-T.risk P) + (T.p i*T.w i)^2 ≤ T.p i*T.w i*(1-T.w i/T.w a) := by
  rcases T.candidate_iff.mp (T.best_on_list hp) with ⟨j,hj⟩|⟨⟨c,hc⟩,_⟩
  · have he := ha.2 _ (initial_nonempty j)
    rw [T.delta_initial,hj] at he
    exact (hg.not_ge he).elim
  obtain ⟨i,hl,hu⟩ := T.straddling hp.1 hp.2.1
  have h₁ : T.w i < T.w c := by
    have h := T.endpoint_ratio hp.1 hu
    rwa [← hc,one_div_one_div] at h
  have h₂ : c < i := lt_of_not_ge fun h => h₁.not_ge (T.antitone h)
  have h₀ := (T.ending_pos c).trans_le (T.ending_before h₂)
  have hw : 1/T.w a ≤ P := hc ▸ one_div_le_one_div_of_le (T.positive c) ((T.rank c a).mpr (hmax c))
  have h₃ : T.delta A-T.risk P ≤ (P-T.before i)*T.w i := by
    rcases T.before_cases i with he|⟨j,_,he⟩
    · exact (h₀.ne' he).elim
    have h := ha.2 _ (initial_nonempty j)
    rw [T.delta_initial,he,risk] at h
    unfold risk
    linarith only [h,T.score_left h₀ hl.le hu]
  have h₄ : T.delta A-T.risk P ≤ (T.ending i-P)*(1/(P+T.p i)-T.w i) := by
    have h := ha.2 _ (initial_nonempty i)
    rw [T.delta_initial,risk] at h
    unfold risk
    linarith only [h,T.score_right_fine hp.1 hl.le hu]
  refine ⟨i,(imbalance hp.1 (T.pos i) (T.positive i) (L := T.before i) hu
    (sub_pos.mpr hg) h₃ h₄).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (mul_pos (T.pos i) (T.positive i)).le
  apply sub_le_sub_left
  rw [show T.w i/T.w a = (1/T.w a)*T.w i by ring]
  exact mul_le_mul_of_nonneg_right hw (T.positive i).le

theorem finite_correction (hp : T.IsBest P) (ha : T.EventBest A)
    (hmax : ∀ i, T.p i ≤ T.p a) :
    T.delta A-T.risk P ≤ T.p a*T.w a/(4*(1+T.p a*T.w a)) := by
  let b := T.p a*T.w a
  have hb : 0 < b := mul_pos (T.pos a) (T.positive a)
  have hz : 0 < 4*(1+b) := by positivity
  rcases (T.best_lower hp ha.1).eq_or_lt with he|hg
  · rw [he,sub_self]
    exact (div_pos hb hz).le
  obtain ⟨i,hi⟩ := T.deficit hp ha hmax hg
  let t := T.p i*T.w i
  have ht : 0 < t := mul_pos (T.pos i) (T.positive i)
  have h₁ : t ≤ b*(T.w i/T.w a) := by
    have hw := T.positive a
    have he : b*(T.w i/T.w a) = T.p a*T.w i := by
      unfold b
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (hmax i) (T.positive i).le
  have h₂ : b*(T.delta A-T.risk P) ≤ b*t-(1+b)*t^2 := by
    change T.delta A-T.risk P + t^2 ≤ t*(1-T.w i/T.w a) at hi
    linarith only [mul_le_mul_of_nonneg_left hi hb.le,mul_le_mul_of_nonneg_left h₁ ht.le]
  apply (le_div_iff₀ hz).mpr
  apply le_of_mul_le_mul_left _ hb
  change b*((T.delta A-T.risk P)*(4*(1+b))) ≤ b*b
  linarith only [mul_le_mul_of_nonneg_left h₂ hz.le,sq_nonneg (2*(1+b)*t-b)]

end Table

namespace Source

variable (s : Source ι) {P q : ℝ} {A : Finset ι} {a : ι}

theorem quadratic (hq : 1 < q) (hmax : ∀ i, s.p i ≤ s.p a)
    (hp : (s.escort hq).IsBest P) (ha : (s.escort hq).EventBest A) :
    let g := (s.escort hq).delta A - (s.escort hq).risk P
    0 ≤ g ∧ g + g^2 ≤ s.p a ^ q / s.Z q * coefficient q ∧
      g < s.p a ^ q / s.Z q * coefficient q := by
  let T := s.escort hq
  have hb := T.best_lower hp ha.1
  refine ⟨sub_nonneg.mpr hb,?_⟩
  rcases hb.eq_or_lt with he|hg
  · have h := div_pos (Real.rpow_pos_of_pos (s.pos a) q) (s.Z_pos q)
    obtain ⟨hc,hl⟩ := center_bounds hq
    have hh := mul_pos h (mul_pos (Real.rpow_pos_of_pos hc (q/(q-1))) (sub_pos.mpr hl))
    change 0 < s.p a ^ q / s.Z q * coefficient q at hh
    change (T.delta A-T.risk P) + (T.delta A-T.risk P)^2 ≤ _ ∧ (T.delta A-T.risk P) < _
    rw [he,sub_self]
    simpa using And.intro hh.le hh
  · obtain ⟨i,hi⟩ := T.deficit hp ha (a := a) hmax hg
    have h := hi.trans (s.priced_atom hq hmax i)
    have ht := mul_pos (T.pos i) (T.positive i)
    have hh := div_pos (T.positive i) (T.positive a)
    have h₁ : T.delta A-T.risk P ≤ T.p i*T.w i := by
      linarith only [hi,sq_nonneg (T.p i*T.w i),mul_pos ht hh]
    have h₂ := mul_le_mul h₁ h₁ (sub_pos.mpr hg).le ht.le
    refine ⟨?_,(lt_add_of_pos_right _ (sq_pos_of_pos ht)).trans_le h⟩
    rw [sq] at h ⊢
    exact (add_le_add le_rfl h₂).trans h

end Source
end BooleanLayers
