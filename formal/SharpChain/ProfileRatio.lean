import SharpChain.ProfileRecursion

/-! The width profile can be imposed on the positive support alone.
The score estimate gives a homogeneous ratio bound by scaling the
original weights before any deletions. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
universe u
variable {α : Type u} [Lattice α] {r : α → ℕ} {w : α → ℝ}
    {S : Finset α} {W : ℕ → ℕ} {a b : α}

omit [Lattice α] in
def positiveLevel (S : Finset α) (r : α → ℕ) (w : α → ℝ) (j : ℕ) : Finset α :=
  (level S r j).filter (fun x => 0 < w x)

theorem positive_score (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x)
    (hW : ∀ j, 9600 ≤ W j) (hab : a ≤ b) (hd : 2 ≤ r b-r a)
    (hs : ∀ x ∈ S, x ∈ Set.Icc a b)
    (hl : ∀ j, r a < j → j < r b → (positiveLevel S r w j).card ≤ W j) :
    ScoreLE S w (value W (r b) - value W (r a)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ x ∈ S, 0 < w x
    · refine profile_score hr hw hW hab hd hs fun j hj h' => ?_
      have he : level S r j ⊆ positiveLevel S r w j := fun x hx =>
        Finset.mem_filter.mpr ⟨hx,h x (mem_level.mp hx).1⟩
      exact (Finset.card_le_card he).trans (hl j hj h')
    push Not at h
    obtain ⟨x,hx,hn⟩ := h
    have he : w x = 0 := le_antisymm hn (hw _)
    have hs' := Finset.erase_subset x S
    have hsub (j) : positiveLevel (S.erase x) r w j ⊆ positiveLevel S r w j := by
      intro y hy
      obtain ⟨hy',hw'⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨mem_level.mpr
        ⟨hs' (mem_level.mp hy').1,(mem_level.mp hy').2⟩,hw'⟩
    obtain ⟨T,ht,hc,hb⟩ := ih _ (Finset.erase_ssubset hx)
      (fun y hy => hs y (hs' hy))
      (fun j hj h' => (Finset.card_le_card (hsub j)).trans (hl j hj h'))
    refine ⟨T,ht.trans hs',hc,?_⟩
    rw [outside_erase hx ht,crossMass_erase hx,he]
    simpa only [zero_add,mul_zero,zero_mul,add_zero] using hb

theorem scale_cross (S : Finset α) (w : α → ℝ) (t : ℝ) :
    crossMass S S (fun x => t*w x) = t^2 * crossMass S S w := by
  unfold crossMass
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

omit [Lattice α] in
theorem scale_positive {t : ℝ} (ht : 0 < t) (S : Finset α) (r : α → ℕ)
    (w : α → ℝ) (j : ℕ) :
    positiveLevel S r (fun x => t*w x) j = positiveLevel S r w j := by
  ext x
  simp only [positiveLevel,Finset.mem_filter]
  exact and_congr_right fun _ => mul_pos_iff_of_pos_left ht

theorem score_to_distance {D : ℝ} (hD : 0 < D) (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ t : ℝ, 0 < t → ScoreLE S (fun x => t*w x) D) :
    ∃ K ⊆ S, LinearSet K ∧
      (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x) ∧
      (∑ x ∈ S \ K, w x)^2 ≤ D * crossMass S S w := by
  obtain ⟨K,hk,hc,hmin⟩ := best_on S w
  refine ⟨K,hk,hc,hmin,?_⟩
  let M := ∑ x ∈ S \ K, w x
  have h0 : 0 ≤ M := Finset.sum_nonneg fun x _ => hw x
  rcases h0.eq_or_lt with he|hm
  · have hn := crossMass_nonneg (S := S) (T := S) (fun x _ => hw x) (fun x _ => hw x)
    change M^2 ≤ _
    rw [← he]
    simpa using (mul_nonneg hD.le hn)
  let t := D/M
  have ht : 0 < t := div_pos hD hm
  have he : t*M = D := div_mul_cancel₀ D hm.ne'
  obtain ⟨T,hs,hT,hb⟩ := hf t ht
  rw [← Finset.mul_sum, scale_cross] at hb
  have hm' : t*M ≤ t * ∑ y ∈ S \ T, w y := mul_le_mul_of_nonneg_left (hmin _ hs hT) ht.le
  have hi : D ≤ t^2 * crossMass S S w := by linarith only [he,hm',hb]
  have hj := mul_le_mul_of_nonneg_right hi (sq_nonneg M)
  have he' : t^2 * M^2 = D^2 := by rw [← mul_pow,he]
  apply le_of_mul_le_mul_left _ hD
  change D * M^2 ≤ _
  linarith only [hj, congrArg (fun y => y * crossMass S S w) he']

end SharpChain.Profile
