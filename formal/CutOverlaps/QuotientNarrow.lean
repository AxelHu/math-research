import CutOverlaps.QuotientPull

/-! The dynamic prefix geometry reduces to static lists for Q
on one block. Each prefix and each target may have its own list. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
    {Q B : Endo K}

open Finset
variable [Fintype A]

theorem branch_narrow {a k d e m : ℕ} {C : ℝ}
    (inv : respects s Q) (cpt : ‖Q‖ ≤ 1) (close : ‖Q-B‖ ≤ period d)
    (big : C ≤ (2:ℝ)^e) (g : Word A a → ℝ)
    (prices : ∀ T : Finset (Word A a), narrow r norm Q d T → ∑ w ∈ T, tolerance (g w) ≤ 1)
    (S : Set (Path A)) (time : ∀ y ∈ S, Natural.L s (m*a) y + (d+e) ≤ k)
    (near : ∀ x ∈ S, ∀ y ∈ S, dist (shadow r norm B y) (shadow r norm B x) ≤ C * period k) :
    Past.branch g S m := by
  intro i lt v
  let j := i*a
  let T := univ.filter fun w : Word A a => ∃ y ∈ S,
    block 0 j y = block 0 j v ∧ block j a y = w
  refine ⟨T,prices T ?_,fun y hy ey => mem_filter.mpr ⟨mem_univ _,y,hy,ey,rfl⟩⟩
  intro x tx lx y ty ly
  obtain ⟨x',hx,ex,wx⟩ := (mem_filter.mp tx).2
  obtain ⟨y',hy,ey,wy⟩ := (mem_filter.mp ty).2
  have room : Natural.L s j y' + d + e ≤ k := by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_right (level_order r (Nat.mul_le_mul_right a lt.le) y') _).trans
      (time y' hy)
  have h := pull r norm inv close big (ex.trans ey.symm) room (near _ hy _ hx)
  have l := cylinder_close r norm cpt
    (wx.symm.trans (read_shift j a x').symm) lx
  have v := cylinder_close r norm cpt
    (wy.symm.trans (read_shift j a y').symm) ly
  rw [dist_comm] at v
  refine (dist_triangle4 _ (shadow r norm Q (shift j x'))
    (shadow r norm Q (shift j y')) _).trans ?_
  linarith only [l,v,h]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] (p : Process A)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [Fintype A] in
theorem one_list (a d : ℕ) (w : Word A a) (cpt : ‖Q‖ ≤ 1) :
    narrow r norm Q d {w} := by
  intro x tx lx y ty _
  have h := cylinder_close r norm cpt ((mem_singleton.mp tx).trans (mem_singleton.mp ty).symm) lx
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (period_pos _).le)

def bright (Q : Endo K) (d : ℕ) (t : ℝ) {a : ℕ} (w : Word A a) :=
  d ≤ Natural.L s a (extend w) ∧ ∃ x : Path A, block 0 a x = w ∧
    localMass p.law (shadow r norm Q) (9*period d) x ≤ tolerance t

omit [Fintype A] in
theorem bright_total {d a : ℕ} {T : Finset (Word A a)} (h : narrow r norm Q d T) (t : ℝ) :
    ∑ w ∈ T.filter (bright r norm p Q d t), wordProb p w ≤ tolerance t := by
  rw [mass_words]
  let G := {x : Path A | block 0 a x ∈ T.filter (bright r norm p Q d t)}
  change p.law.real G ≤ _
  rcases G.eq_empty_or_nonempty with empty|⟨x,hx⟩
  · rw [empty,measureReal_empty]
    exact (tolerance_pos _).le
  obtain ⟨inT,long,y,spell,cap⟩ := mem_filter.mp hx
  have ly : d ≤ Natural.L s a y := by
    rwa [time_same (s := s) ((read_extend _).trans spell.symm)] at long
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans cap
  intro z hz
  obtain ⟨inU,lz,_⟩ := mem_filter.mp hz
  rw [time_same (s := s) (read_extend _)] at lz
  exact (h z inU lz y (spell.symm ▸ inT) ly).trans_lt
    (mul_lt_mul_of_pos_right (by norm_num) (period_pos _))

end CutOverlaps.Dictionary.Past.Quotient
