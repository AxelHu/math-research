import CutOverlaps.HistoryComplexOpen
import CutOverlaps.HistoryComplexBlocks

/-! If a positive iterate is affine in a given univalent chart, then
the generator is affine in that same chart. The centered, normalized
chart and its precomposition by the generator both solve the same
Schroeder equation for the iterate. -/
noncomputable section
open Set Metric Filter Topology Function RealMultipliers
open scoped Classical
namespace CutOverlaps.History

open MobiusOverlaps.Cuts (Word)
open TestGeometry (product)
open HolomorphicOverlaps

variable {A : Type*} {φ : A → ℂ → ℂ} {K V U W Ω Δ E : Set ℂ}
    {F H : ℂ → ℂ} {o : ℂ} {w : List A} {L n : ℕ}

theorem root_linear (family : OpenFamily Δ φ) (i : A) (pos : 0 < L)
    (hol : AnalyticOnNhd ℂ H Δ) (inj : InjOn H Δ)
    (linear : LinearIn H ((φ i)^[L]) Δ) : LinearIn H (φ i) Δ := by
  let f := φ i
  let G := f^[L]
  obtain ⟨o,⟨ho,fix⟩,_⟩ := (family.fixed_point [i] (by simp)).1
  change f o = o at fix
  have fixed : G o = o := iterate_fixed fix L
  have maps : MapsTo G Δ Δ := (family.letter i).maps.iterate L
  obtain ⟨a,b,eq⟩ := linear
  change ∀ z ∈ Δ, H (G z) = a * H z + b at eq
  have nz : a ≠ 0 := by
    intro h
    obtain ⟨j,ne⟩ := family.moves o ho
    have hm := (family.letter j).maps ho
    apply ne
    apply ((family.letter i).inj.iterate (family.letter i).maps L) hm ho
    apply inj (maps hm) (maps ho)
    rw [eq _ hm,eq _ ho,h,zero_mul,zero_mul]
  let c := (deriv H o)⁻¹
  let h (z : ℂ) := c * (H z - H o)
  have hc : c ≠ 0 := inv_ne_zero (no_critical family.op hol inj ho)
  have analytic : AnalyticOnNhd ℂ h Δ :=
    analyticOnNhd_const.mul (hol.sub analyticOnNhd_const)
  have one : InjOn h Δ := fun _ hx _ hy same =>
    inj hx hy (sub_left_inj.mp (mul_left_cancel₀ hc same))
  have norm : deriv h o = 1 :=
    ((((hol o ho).differentiableAt.hasDerivAt.sub_const (H o)).const_mul c).deriv).trans
      (inv_mul_cancel₀ (no_critical family.op hol inj ho))
  have zero : h o = 0 := by simp [h]
  have rule (z : ℂ) (hz : z ∈ Δ) : h (G z) = a * h z := by
    have atCenter := eq o ho
    rw [fixed] at atCenter
    have intercept : b = H o - a * H o := by
      rw [eq_sub_iff_add_eq]
      exact (add_comm _ _).trans atCenter.symm
    unfold h
    rw [eq z hz,intercept]
    ring
  have lin : Linearizer Δ G h o a :=
    ⟨⟨family.op,analytic,fun _ hz => no_critical family.op analytic one hz,one⟩,ho,zero,rule⟩
  let u := h ∘ f
  have first := family.letter i
  have hu : AnalyticOnNhd ℂ u Δ := analytic.comp first.hol first.maps
  have ue (z : ℂ) (hz : z ∈ Δ) : u (G z) = a * u z := by
    have comm : f (G z) = G (f z) := by
      exact (iterate_succ_apply' f L z).symm.trans (iterate_succ_apply f L z)
    rw [show u (G z) = h (f (G z)) from rfl,comm,rule _ (first.maps hz)]
    rfl
  obtain ⟨K,compact,sub,into⟩ := open_trapped family i
  have capture : MapsTo G Δ K := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    change MapsTo (f^[n+1]) Δ K
    rw [iterate_succ']
    exact into.comp (first.maps.iterate n)
  have regular := (open_regular family i).iterates L
  refine ⟨deriv u o,H o - deriv u o * H o,?_⟩
  intro z hz
  have limit := regular.approaches family.op family.conn.isPreconnected compact sub
    capture ho fixed hz
  have key := lin.proportional norm maps nz hu (by unfold u; rw [comp_apply,fix,zero])
    ue hz limit
  have centered : H (φ i z) - H o = deriv u o * (H z - H o) := by
    apply mul_left_cancel₀ hc
    rw [mul_left_comm]
    exact key
  exact sub_eq_iff_eq_add.mp centered |>.trans (by ring)

theorem blocked_affine [Nonempty A] (family : OpenFamily Δ φ) (pos : 0 < L)
    (affine : AffineIn Δ (product φ : Word A L → ℂ → ℂ)) : AffineIn Δ φ := by
  obtain ⟨H,hol,inj,eq⟩ := affine
  refine ⟨H,hol,inj,fun i => root_linear family i pos hol inj ?_⟩
  obtain ⟨u,read⟩ := repeat_block φ i L
  rw [← read]
  exact eq u

end CutOverlaps.History
