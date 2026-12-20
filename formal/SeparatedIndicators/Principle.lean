import SeparatedIndicators.Box

/-!
Discrete comparison on a finite interval, with no invertibility
hypothesis. We need the row comparison only at a positive difference.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle
open Finset

def row (t : ℝ) (r : ℕ → ℝ) (i : ℕ) :=
  (1+t^2)*r i - t*(r (i-1)+r (i+1))

theorem maximum {n : ℕ} {t : ℝ} {a b : ℕ → ℝ}
    (ht : 0 ≤ t) (hl : t < 1) (h0 : a 0 ≤ b 0) (hn : a n ≤ b n)
    (hr : ∀ i, 0 < i → i < n → b i < a i → row t a i ≤ row t b i) :
    ∀ i ≤ n, a i ≤ b i := by
  intro i hi
  obtain ⟨k,hk,hm⟩ := exists_max_image (range (n+1)) (fun j => a j-b j)
    ⟨i,mem_range.mpr (by omega)⟩
  have hne := hm i (mem_range.mpr (by omega))
  simp only at hne
  by_contra! he
  have hp : b k < a k := by linarith only [he,hne]
  have hk' := mem_range.mp hk
  have hk0 : 0 < k := by
    by_contra! hz
    have heq : k = 0 := by omega
    exact h0.not_gt (heq ▸ hp)
  have hkn : k < n := by
    by_contra! hz
    have heq : k = n := by omega
    exact hn.not_gt (heq ▸ hp)
  have hrow := hr k hk0 hkn hp
  unfold row at hrow
  have hm' := add_le_add (hm (k-1) (mem_range.mpr (by omega)))
    (hm (k+1) (mem_range.mpr (by omega)))
  have hd : 0 < (1-t)^2*(a k-b k) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hl)) (sub_pos.mpr hp)
  linarith only [hrow,mul_le_mul_of_nonneg_left hm' ht,hd]

theorem clipped_le {n : ℕ} {t : ℝ} {f a b : ℕ → ℝ}
    (ht : 0 ≤ t) (hl : t < 1) (h0 : a 0 = b 0) (hn : a n = b n)
    (ha : ∀ i, 0 < i → i < n → 0 < a i → row t a i ≤ f i)
    (hb : ∀ i, 0 < i → i < n → 0 ≤ b i ∧ f i ≤ row t b i) :
    ∀ i ≤ n, a i ≤ b i := by
  refine maximum ht hl h0.le hn.le ?_
  intro i hi hu he
  obtain ⟨hp,hr⟩ := hb i hi hu
  exact (ha i hi hu (hp.trans_lt he)).trans hr

theorem difference_bound {n : ℕ} {t : ℝ} {f a b G d : ℕ → ℝ}
    (ht : 0 ≤ t) (hl : t < 1) (h0 : a 0 = b 0) (hn : a n = b n)
    (ha : ∀ i, 0 < i → i < n → 0 ≤ a i ∧ f i-d i ≤ row t a i)
    (hb : ∀ i, 0 < i → i < n → 0 < b i → row t b i = f i)
    (hg : ∀ i ≤ n, 0 ≤ G i) (hs : ∀ i, 0 < i → i < n → row t G i = d i) :
    ∀ i ≤ n, b i-a i ≤ G i := by
  have hz : b 0-a 0 ≤ G 0 := by rw [h0,sub_self]; exact hg 0 (Nat.zero_le n)
  have he : b n-a n ≤ G n := by rw [hn,sub_self]; exact hg n le_rfl
  refine maximum (a := fun i => b i-a i) ht hl hz he ?_
  intro i hi hu hp
  obtain ⟨hnn,ha'⟩ := ha i hi hu
  have hpos := hg i hu.le
  have hb' := hb i hi hu (by linarith only [hp,hpos,hnn])
  rw [hs i hi hu]
  unfold row at ha' hb' ⊢
  linarith only [ha',hb']

end SeparatedIndicators.Obstacle
