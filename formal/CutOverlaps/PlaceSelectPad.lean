import CutOverlaps.PlaceSelectMount
import CutOverlaps.PlaceSelectBase

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

namespace Prox
variable {D : Finset Mat} {v : Place} {g : Prox v D}

theorem escape (g : Prox v D) (u w : ℂ) (h : u ≠ 0 ∨ w ≠ 0) :
    ∀ᶠ n : ℕ in atTop, g.a^n*u + g.b^n*w ≠ 0 := by
  have back (n : ℕ) (e : g.a^n*u + g.b^n*w = 0) :
      (g.b/g.a)^n*w = -u := by
    rw [div_pow]
    have a := g.an
    field_simp
    linear_combination e
  by_cases p : ∃ n : ℕ, g.a^n*u + g.b^n*w = 0
  · obtain ⟨n,e⟩ := p
    have nw : w ≠ 0 := by
      intro z
      have t := back n e
      simp [z] at t
      exact (h.resolve_right (not_not.mpr z)) t
    filter_upwards [eventually_gt_atTop n] with m gt
    intro em
    exact gt.ne (small_injective v g.bn g.gt
      (mul_right_cancel₀ nw ((back n e).trans (back m em).symm)))
  exact Eventually.of_forall fun n e => p ⟨n,e⟩

theorem avoid_zero (g : Prox v D) {T : Mat} (full : ∀ i j, g.coords T i j ≠ 0)
    (Y : Mat) (u : Signed Y) :
    ∀ᶠ n : ℕ in atTop, g.coords (Y*(g.G^n*T)) 0 0 ≠ 0 := by
  have nz : g.coords Y 0 0 ≠ 0 ∨ g.coords Y 0 1 ≠ 0 := by
    by_contra! bad
    have e : (g.coords Y).det ≠ 0 := by rw [coords,coord_det g.p]; exact u.ne
    apply e
    rw [det_fin_two,bad.1,bad.2,zero_mul,zero_mul,sub_self]
  have h := g.escape (g.coords Y 0 0*g.coords T 0 0) (g.coords Y 0 1*g.coords T 1 0)
    (nz.imp (fun x => mul_ne_zero x (full _ _)) (fun x => mul_ne_zero x (full _ _)))
  filter_upwards [h] with m hm
  rw [coords_mul,coords_mul,coords_power,mul_entry,diag_left,diag_left]
  simpa only [if_true, if_false, one_ne_zero,mul_left_comm] using hm

theorem pad (g : Prox v D) (d : Frame D) (u : ∀ X ∈ D, Signed X) :
    ∃ Z ∈ words D, ∀ Y ∈ insert (1:Mat) D, g.coords (Y*Z) 0 0 ≠ 0 := by
  obtain ⟨T,t,full⟩ := d.full (adj_ne g.p) g.p
  have m : ∀ᶠ n : ℕ in atTop, ∀ Y ∈ insert (1:Mat) D, g.coords (Y*(g.G^n*T)) 0 0 ≠ 0 := by
    rw [eventually_all_finset]
    intro Y hy
    apply g.avoid_zero (T:=T) full Y
    rcases Finset.mem_insert.mp hy with rfl|s
    · exact Signed.one
    exact u Y s
  obtain ⟨n,hn⟩ := m.exists
  exact ⟨_,mul_mem (pow_mem (pos_word g.g) n) (Submonoid.subset_closure t),hn⟩

end Prox

end CutOverlaps.PlaceSelect
