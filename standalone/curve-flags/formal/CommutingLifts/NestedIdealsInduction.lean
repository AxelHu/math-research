module

public import CommutingLifts.NestedIdealsStage

/-!
# Independence in the length induction

The new selected point is evaluated at each available letter. Group
columns by the exponent δ of its x-coordinate and the old position j.
A finite relation gives a polynomial H in the selected y-coordinate
for every (δ,j). The theorem proves all of these polynomials vanish
directly over the base ring, without reducing the relation to a field.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

namespace Stage

variable {J W : Type*} [Fintype ι] [LinearOrder J]

variable {B : Stage ι R J W} (hB : B.Triangular)
    {S : Finset (ℕ × J)} {H : ℕ × J → Column ι R}

include hB in
private theorem read_relation {p : ℕ × J} (hp : p ∈ S)
    (hmin : ∀ r ∈ S, H r ≠ 0 → toLex p ≤ toLex r) (i : ι)
    (hrel : ∑ r ∈ S, B.entry r (H r) (B.word p.2) i = 0)
    (I : Ideal (YRing ι R))
    (hlarger : ∀ r ∈ S, p.1 < r.1 →
      B.readAt p i (B.entry r (H r) (B.word p.2) i) ∈ I) :
    B.diagonal p.2 * (H p).eval (X i) ∈ I := by
  have he := congrArg (B.readAt p i) hrel
  unfold readAt at he
  rw [coeff_sum,← Finset.add_sum_erase _ _ hp] at he
  change B.readAt p i (B.entry p (H p) (B.word p.2) i) +
    ∑ r ∈ S.erase p, B.readAt p i (B.entry r (H r) (B.word p.2) i) = 0 at he
  rw [B.read_head hB,add_eq_zero_iff_eq_neg] at he
  rw [he]
  apply I.neg_mem
  apply I.sum_mem
  intro r hr
  obtain ⟨hne,hr⟩ := mem_erase.mp hr
  by_cases hzero : H r = 0
  · rw [hzero,entry,Polynomial.eval_zero,shifted,map_zero,zero_mul]
    exact I.zero_mem
  · rcases Prod.Lex.toLex_le_toLex.mp (hmin r hr hzero) with hk|⟨hk,hj⟩
    · exact hlarger r hr hk
    · have hlt : p.2 < r.2 := lt_of_le_of_ne hj (fun h => hne (Prod.ext hk h).symm)
      rw [B.read_later hB hk hlt]
      exact I.zero_mem

include hB in
theorem grouped_independence
    (hlegal : ∀ p ∈ S, Legal (B.Z p.2) (B.T p.2) (H p))
    (hrel : ∀ w i, i ∈ B.available w → ∑ r ∈ S, B.entry r (H r) w i = 0) :
    ∀ p ∈ S, H p = 0 := by
  by_contra! hn
  obtain ⟨r,hr,hn⟩ := hn
  let active := S.filter fun p => H p ≠ 0
  obtain ⟨p,hp,hfirst⟩ := active.exists_min_image toLex ⟨r,mem_filter.mpr ⟨hr,hn⟩⟩
  obtain ⟨hp,hne⟩ := mem_filter.mp hp
  have hmin : ∀ r ∈ S, H r ≠ 0 → toLex p ≤ toLex r :=
    fun r hr hz => hfirst r (mem_filter.mpr ⟨hr,hz⟩)
  apply hne
  apply extra_column (B.orderAt p.2) B.edges (B.exponent p.2)
    hB.distinct (B.disjoint_Z_T p.2) (hlegal p hp)
  · intro i hi
    apply Ideal.mem_bot.mp
    apply read_relation hB hp hmin i (hrel _ i (mem_filter.mp hi).1)
    intro q _ hq
    exact Ideal.mem_bot.mpr (B.read_zero hq _ hi)
  · intro i hi
    apply Ideal.mem_span_singleton.mp
    apply read_relation hB hp hmin i (hrel _ i (mem_filter.mp hi).1)
    intro q _ hq
    exact Ideal.mem_span_singleton.mpr (B.read_marked hB hq _ hi)

end Stage
end
end CommutingLifts.NestedIdeals
