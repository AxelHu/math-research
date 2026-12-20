import HolomorphicSpectra.Corner
import HolomorphicSpectra.Envelope

/-!
# The two endpoints of the interval

The constants depend only on the compact set of rate pairs.
-/

noncomputable section
namespace HolomorphicSpectra
open Set Filter Topology

def gap (A : Set Point) (d t : ℝ) : ℝ := stationary A d t - spatial A d t

def loss (d s t : ℝ) (x : Point) : ℝ := d - t * s - capped d t x

theorem loss_continuous (d s t : ℝ) : Continuous (loss d s t) :=
  continuous_const.sub (capped_continuous d t)

theorem loss_zero_iff (d s : ℝ) (x : Point) : loss d s 0 x = 0 ↔ d ≤ x.1 := by
  simp only [loss, capped, zero_mul, sub_zero, sub_eq_zero, eq_comm (a := d), min_eq_left_iff]

theorem loss_left (d s t : ℝ) (x : Point) :
    loss d s t x = loss d s 0 x + t * (x.2 - s) := by
  unfold loss capped
  ring

theorem loss_right (d s u t : ℝ) (x : Point) :
    loss d s (u - t) x = loss d s u x + t * (s - x.2) := by
  unfold loss capped
  ring

def First (A : Set Point) (d s a : ℝ) : Prop :=
  (∃ x ∈ A, d ≤ x.1 ∧ x.2 - s = a) ∧ ∀ x ∈ A, d ≤ x.1 → a ≤ x.2 - s

def Last (A : Set Point) (d u s a : ℝ) : Prop :=
  (∃ x ∈ A, x.1 ≤ d ∧ line u x = d - u * s ∧ s - x.2 = a) ∧
  ∀ x ∈ A, x.1 ≤ d → line u x = d - u * s → a ≤ s - x.2

variable {A : Set Point} {d u s a b c t : ℝ} {x : Point}

namespace Contact

theorem loss_end_iff (g : Contact A d u s) (hx : x ∈ A) :
    loss d s u x = 0 ↔ x.1 ≤ d ∧ line u x = d - u * s := by
  unfold loss
  rw [sub_eq_zero]
  have hs := g.support x hx
  have le := capped_le_line d u x
  constructor
  · intro he
    have eq : line u x = d - u * s := le_antisymm hs (he.trans_le le)
    have el : capped d u x = line u x := he.symm.trans eq.symm
    unfold capped line at el
    exact ⟨min_eq_right_iff.mp (sub_left_inj.mp el), eq⟩
  rintro ⟨hlo, he⟩
  simpa only [capped, min_eq_right hlo, line] using he.symm

theorem below_loss (g : Contact A d u s) (h : IsCompact A) (ht : t ∈ Icc 0 u) (hx : x ∈ A) :
    gap A d t ≤ loss d s t x := by
  unfold gap loss
  rw [g.value h ht.1 ht.2]
  exact sub_le_sub_left (le_spatial h hx d t) _

theorem min_loss (g : Contact A d u s) (h : IsCompact A) (ht : t ∈ Icc 0 u) :
    ∃ x ∈ A, gap A d t = loss d s t x := by
  obtain ⟨x, hx, he, _⟩ := spatial_attained h g.nonempty d t
  refine ⟨x, hx, ?_⟩
  unfold gap loss
  rw [g.value h ht.1 ht.2, he]

theorem initial (g : Contact A d u s) (h : IsCompact A) :
    Envelope A u (loss d s 0) (fun x => x.2 - s) (gap A d) := by
  refine ⟨g.positive, loss_continuous .., continuous_snd.sub continuous_const, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hi, _⟩ := g.right
    have ht : (0 : ℝ) ∈ Icc 0 u := ⟨le_rfl, g.positive.le⟩
    have le := g.below_loss h ht hx
    rw [(loss_zero_iff d s x).mpr hi.le] at le
    exact le_antisymm le (sub_nonneg.mpr (spatial_le_stationary h g.nonempty d 0))
  · intro t ht x hx
    rw [← loss_left]
    exact g.below_loss h ht hx
  intro t ht
  obtain ⟨x, hx, he⟩ := g.min_loss h ht
  exact ⟨x, hx, he.trans (loss_left ..)⟩

theorem terminal (g : Contact A d u s) (h : IsCompact A) :
    Envelope A u (loss d s u) (fun x => s - x.2) (fun t => gap A d (u - t)) := by
  have flip : ∀ t ∈ Icc 0 u, u - t ∈ Icc 0 u :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine ⟨g.positive, loss_continuous .., continuous_const.sub continuous_snd, ?_, ?_, ?_⟩
  · obtain ⟨e, e'⟩ := g.after h (le_refl u)
    rw [sub_zero, gap, e, e', sub_self]
  · intro t ht x hx
    rw [← loss_right]
    exact g.below_loss h (flip t ht) hx
  intro t ht
  obtain ⟨x, hx, he⟩ := g.min_loss h (flip t ht)
  exact ⟨x, hx, he.trans (loss_right ..)⟩

theorem first (g : Contact A d u s) (h : IsCompact A) :
    ∃ a > 0, First A d s a ∧ Active A (loss d s 0) (fun x => x.2 - s) a := by
  obtain ⟨a, ha⟩ := (g.initial h).active h
  obtain ⟨x, hx, h0, ex⟩ := ha.point
  have hi := (loss_zero_iff d s x).mp h0
  have p : s < x.2 := by
    have hp := g.support x hx
    unfold line at hp
    by_contra! he
    have eqx : x.1 = d := by linarith only [hp, hi, mul_le_mul_of_nonneg_left he g.positive.le]
    have eqy : x.2 = s := mul_left_cancel₀ g.positive.ne' (by
      linarith only [hp, hi, mul_le_mul_of_nonneg_left he g.positive.le])
    exact g.missing ((show x = (d, s) from Prod.ext eqx eqy) ▸ hx)
  exact ⟨a, ex ▸ sub_pos.mpr p, ⟨⟨x, hx, hi, ex⟩,
    fun y hy ey => ha.least y hy ((loss_zero_iff d s y).mpr ey)⟩, ha⟩

theorem last (g : Contact A d u s) (h : IsCompact A) :
    ∃ b > 0, Last A d u s b ∧ Active A (loss d s u) (fun x => s - x.2) b := by
  obtain ⟨b, hb⟩ := (g.terminal h).active h
  obtain ⟨x, hx, h0, ex⟩ := hb.point
  obtain ⟨hl, he⟩ := (g.loss_end_iff hx).mp h0
  have lt : x.1 < d := by
    apply lt_of_le_of_ne hl
    intro ee
    unfold line at he
    have ey : x.2 = s := mul_left_cancel₀ g.positive.ne' (by linarith only [he, ee])
    exact g.missing ((show x = (d, s) from Prod.ext ee ey) ▸ hx)
  have p := left_cost g.positive lt he
  exact ⟨b, ex ▸ sub_pos.mpr p, ⟨⟨x, hx, hl, he, ex⟩,
    fun y hy yl ye => hb.least y hy ((g.loss_end_iff hy).mpr ⟨yl, ye⟩)⟩, hb⟩

theorem lower (g : Contact A d u s) (h : IsCompact A) (hc : c ∈ Ioo 0 u)
    (ht : t ∈ Icc 0 u) :
    gap A d c * min (t / c) ((u - t) / (u - c)) ≤ gap A d t := by
  have pos : 0 ≤ gap A d c := sub_nonneg.mpr (spatial_le_stationary h g.nonempty d c)
  rcases le_total t c with he | he
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) pos).trans
      ((g.initial h).chord ht.1 he ⟨hc.1, hc.2.le⟩)
  have flip := (g.terminal h).chord (sub_nonneg.mpr ht.2) (sub_le_sub_left he u)
    ⟨sub_pos.mpr hc.2, sub_le_self u hc.1.le⟩
  rw [sub_sub_cancel, sub_sub_cancel] at flip
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) pos).trans flip

theorem slopes (g : Contact A d u s) (h : IsCompact A) :
    ∃ a b, 0 < a ∧ 0 < b ∧ First A d s a ∧ Last A d u s b ∧
      (∀ t ∈ Icc 0 u, gap A d t ≤ min (t * a) ((u-t) * b)) ∧
      Tendsto (fun t => gap A d t / t) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun t => gap A d (u - t) / t) (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨a, pa, fa, ha⟩ := g.first h
  obtain ⟨b, pb, fb, hb⟩ := g.last h
  refine ⟨a, b, pa, pb, fa, fb, ?_, (g.initial h).limit h ha, (g.terminal h).limit h hb⟩
  intro t ht
  have right := (g.terminal h).ray (t := u - t)
    ⟨sub_nonneg.mpr ht.2, sub_le_self u ht.1⟩ hb
  rw [sub_sub_cancel] at right
  exact le_min ((g.initial h).ray ht ha) right

end Contact
end HolomorphicSpectra
