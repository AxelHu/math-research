import CutOverlaps.CircleComparison

/-! For any positive starting size, some one of at most
n squared plus one consecutive geometric levels is missed
on the given set. -/

noncomputable section
open Finset Polynomial
namespace CutOverlaps.Barrier

variable {n : ℕ} {P : ℕ → ℂ[X]} {S : Set ℂ} {f : ℂ → ℂ}
    {K M H : ℝ}

theorem Coefficients.pair (h : Coefficients P n S K) {z : ℂ} (hz : z ∈ S)
    (positive : 0 < ‖f z‖) (eq : ∑ i ∈ range n, value P f z i = 0) :
    ∃ p ∈ range n ×ˢ range n, p.1 < p.2 ∧ 0 < ‖value P f z p.2‖ ∧
      ‖value P f z p.1‖ ≤ (n:ℝ)*‖value P f z p.2‖ ∧
      ‖value P f z p.2‖ ≤ (n:ℝ)*‖value P f z p.1‖ := by
  obtain ⟨i,hi,live⟩ := h.live z hz
  have good : 0 < ‖value P f z i‖ := by
    rw [value,norm_mul,norm_pow]
    exact mul_pos (norm_pos_iff.mpr live) (pow_pos positive _)
  obtain ⟨i,hi,j,hj,ord,yes,left,right⟩ := alternatives ⟨i,hi,good⟩ eq
  rw [card_range] at left right
  exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,ord,yes,left,right⟩

theorem repeated {α : Type*} {t : Finset α} {b : ℕ}
    (high : t.card < b) (u : ℕ → α) (hit : ∀ i ∈ range b, u i ∈ t) :
    ∃ i ∈ range b, ∃ j ∈ range b, i < j ∧ u i = u j := by
  obtain ⟨i,hi,j,hj,ne,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show t.card < (range b).card by rwa [card_range]) (f := u) (fun {_} hi => hit _ hi)
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨i,hi,j,hj,h,same⟩
  exact ⟨j,hj,i,hi,h,same.symm⟩

theorem Coefficients.missed (h : Coefficients P n S K)
    (eq : ∀ z ∈ S, ∑ i ∈ range n, value P f z i = 0)
    (kn : 0 ≤ K) (positive : 0 < M) (big : 1 < H) (gap : (K*n)^2 < H) :
    ∃ t ∈ range (n*n+1), ∀ z ∈ S, ‖f z‖ ≠ M * H^(t+1) := by
  by_contra! all
  choose! z valid level using all
  have pos := zero_lt_one.trans big
  have data (t) (ht : t ∈ range (n*n+1)) :=
    h.pair (valid t ht) (show 0 < ‖f (z t)‖ by rw [level t ht]; positivity) (eq _ (valid t ht))
  choose! p hit rest using data
  obtain ⟨a,ha,b,hb,lt,same⟩ := repeated
    (show (range n ×ˢ range n).card < n*n+1 by simp [card_product]) p hit
  obtain ⟨ord,live,low,_⟩ := rest a ha
  have high := (rest b hb).2.2.2
  rw [←same] at high
  have step : ‖f (z b)‖ = ‖f (z a)‖ * H^(b-a) := by
    rw [level _ hb,level _ ha,mul_assoc,←pow_add,show a+1+(b-a)=b+1 by omega]
  have wide : H ≤ H^(b-a) := by
    simpa only [pow_one] using pow_le_pow_right₀ big.le (show 1 ≤ b-a by omega)
  have diff (i) (hi : i ∈ range n) := h.compare (valid a ha) (valid b hb) hi step
  obtain ⟨left,right⟩ := mem_product.mp (hit a ha)
  exact collision ord kn (Nat.cast_nonneg _) (big.le.trans wide)
    (gap.trans_le wide) live low high (diff _ left).1 (diff _ right).2

end CutOverlaps.Barrier
