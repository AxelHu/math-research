import CutOverlaps.SiteBand

/-! Build a genuine Taylor compatibility test for the selected
site. There is no reference to a representative in a report cell. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase TestGeometry Amplitude

variable {A 𝕜 K : Type*} [RCLike 𝕜] [Nonempty A] [MeasurableSpace A]
    [Fintype A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} [CompactSpace I] {s : Presentation r.inner K}
    {d : Distortion.Data g I} {z : I} {x y : Path A}
    {R n m l L B k j M : ℕ} {t C h e : ℝ} {label : Cells (Word A l)}

theorem at_witness (H : Word A m) (cs : Constants d C)
    (cost : d.C^(n+m) ≤ (2:ℝ)^k) (fine : 2*(R*n)+k ≤ M)
    (depth : ∀ G : Word A l, Distortion.rank g z G ≤ B*L)
    (thin : t ≤ 1) (tiny : 4*C*period L ≤ 1)
    (slack : 8*C*tolerance (t*L) ≤ e) (budget : finalCost C ≤ B)
    (labels : Tight s label L) (scale : Band R B L n (price g z n x H) h j)
    (pos : 0 ≤ h)
    (lower : dist (multiply r.inner n y) (multiply r.inner n x) ≤
      C*‖offset g n x y H z‖)
    (est : Estimates I z (offset g n x y H) C)
    (far : h*e/4 ≤ dist (multiply r.inner n y) (multiply r.inner n x))
    (near : dist (multiply r.inner n y) (multiply r.inner n x) ≤ h) :
    Taylor s label 0 M (block 0 n x) H (block 0 n y)
      (Distortion.rank g z) j L B t := by
  let V := price g z n x H
  have bounds := anchor_bounds d (block 0 n x) H z.property cost
  have nn : 0 ≤ V := zero_le_one.trans bounds.1
  obtain ⟨W,word⟩ := join g (block 0 n x) H
  have early := scale.early
  rw [add_mul] at early
  have good : Window d z W (offset g n x y H) V C t j L k M := by
    refine ⟨cs,z.property,?_,est,nn,bounds.2,by omega,?_,thin,tiny,?_,?_⟩
    · intro w hw
      rw [word]
      exact outer_scale d H z.property hw (Guarded.identity d.large (norm_nonneg _))
    · have last := scale.late
      omega
    · exact rescaled (zero_lt_one.trans_le cs.big) nn pos (tolerance_pos _).le
        scale.lower slack far lower
    exact (mul_le_mul_of_nonneg_left ((offset_le r _ _ _ _ _).trans near) nn).trans
      scale.upper
  refine good.taylor (Subset.refl _) word rfl labels (fun G => ?_) budget
  have bound := depth G
  omega

end CutOverlaps.Guarded
