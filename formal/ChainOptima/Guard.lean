import ChainOptima.Residual

/-! A finite set of possible pivots for each residual family. Avoiding
all pivots costs an arbitrary prescribed factor in the objective. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α ι : Type*} {P : Set (Finset α)} {R T : Finset α}
    {S : Finset ι} {W : ι → α → ℝ} {L : ℝ}

def Guard (P : Set (Finset α)) (R H : Finset α) (S : Finset ι)
    (W : ι → α → ℝ) (L : ℝ) : Prop :=
  ∀ a : ι → ℝ, (∀ x, 0 ≤ spanValue S W a x) →
    ∀ T ∈ residual P R, Disjoint T H →
      ∃ U ∈ residual P R, U ⊆ H ∧
        L * (∑ x ∈ T, spanValue S W a x) ≤ ∑ x ∈ U, spanValue S W a x

theorem guard_exists (h : System P) (hR : R ∈ P) (hw : ∀ i, Controlled P (W i))
    (S : Finset ι) (hL : 0 < L) : ∃ H, Guard P R H S W L := by
  obtain ⟨g,hg,he⟩ := envelope (allowed P R) S hw
  obtain ⟨F,hF⟩ := hg.tail _ (one_div_pos.mpr hL)
  let H := hg.small 1 one_pos
  refine ⟨F ∪ H.toFinset,?_⟩
  intro a ha T hT ht
  let f := spanValue S W a
  by_cases hp : ∃ x ∈ T, 0 < f x
  · obtain ⟨x,hx,hp⟩ := hp
    have hf : FiniteUpper f := ((span_controlled S hw a).small).mono fun _ => le_abs_self _
    obtain ⟨y,hy,hpos,hm⟩ := hf.max_on (residual_allowed h hT hx) hp
    have hu := he a (f y) hpos.le (fun z hz => by rw [abs_of_nonneg (ha z)]; exact hm z hz)
    have hh : 1 ≤ |g y| := by
      apply le_of_mul_le_mul_left _ hpos
      rw [mul_one]
      exact (le_abs_self (f y)).trans ((hu _ hy).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) hpos.le))
    refine ⟨{y},residual_single hy,Finset.singleton_subset_iff.mpr
      (Finset.mem_union_right F (H.mem_toFinset.mpr hh)),?_⟩
    rw [Finset.sum_singleton]
    have hb : (∑ x ∈ T, f x) ≤ f y * (1 / L) := by
      calc
        ∑ x ∈ T, f x ≤ ∑ z ∈ T, f y * |g z| := by
          exact Finset.sum_le_sum fun z hz => (le_abs_self _).trans
            ((hu z (residual_allowed h hT hz)).trans
              (mul_le_mul_of_nonneg_left (le_abs_self _) hpos.le))
        _ = f y * ∑ z ∈ T, |g z| := (Finset.mul_sum _ _ _).symm
        _ ≤ f y * (1 / L) := mul_le_mul_of_nonneg_left
          (hF T (residual_sub h hT) (ht.mono_right Finset.subset_union_left)) hpos.le
    rw [mul_one_div] at hb
    exact (le_div_iff₀' hL).mp hb
  refine ⟨∅,residual_empty hR,Finset.empty_subset _,?_⟩
  have hz : (∑ x ∈ T, spanValue S W a x) = 0 :=
    Finset.sum_eq_zero fun x hx => le_antisymm
      (le_of_not_gt fun h' => hp ⟨x,hx,h'⟩) (ha x)
  rw [hz,mul_zero,Finset.sum_empty]

end ChainOptima
