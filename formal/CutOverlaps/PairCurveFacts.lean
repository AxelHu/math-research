import CutOverlaps.PairCurveModel
import CutOverlaps.PairOpenHomotheties

/-! Choosing a linearizing coordinate never requires a line joining
the components of a real slice. -/

noncomputable section
open Set Function RealMultipliers
namespace CutOverlaps.Curve

variable {A : Type*} {Ω U : Set ℂ} {f : A → ℂ → ℂ} {h k : ℂ → ℂ}

theorem intervals_open {E : Set ℝ} (finite : FiniteIntervals E) : IsOpen E := by
  obtain ⟨S,_,_,intervals,rfl⟩ := finite
  apply isOpen_sUnion
  intro J hJ
  obtain ⟨l,r,_,rfl⟩ := intervals J hJ
  exact isOpen_Ioo

theorem open_family (G : Family Ω f) : OpenFamily Ω f :=
  ⟨G.domain.op,G.domain.conn,G.letter,fun i => (G.letter i).compact G.domain,G.moves⟩

theorem image_closed (C : Chart Ω U h k) {Γ : Set ℂ} (inside : Γ ⊆ Ω)
    (closed : IsOpen (Ω \ Γ)) : IsOpen (U \ h '' Γ) := by
  have eq : h '' Γ = U ∩ k ⁻¹' Γ := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨C.forward (inside hz),show k (h z) ∈ Γ by rwa [C.left (inside hz)]⟩
    exact fun y hy => ⟨_,hy.2,C.right hy.1⟩
  rw [eq]
  exact C.flip.pull_closed closed

variable (F : OpenFamily Ω f)
include F

theorem fixed_curve {Γ : Set ℂ} (live : Γ.Nonempty) (inside : Γ ⊆ Ω)
    (closed : IsOpen (Ω \ Γ)) (i : A) (inv : MapsTo (f i) Γ Γ)
    {p : ℂ} (hp : p ∈ Ω) (fixed : f i p = p) : p ∈ Γ := by
  obtain ⟨U,h,k,C,G,_⟩ := F.bounded_at hp
  have hit : conjugate h k f i (h p) = h p := (F.fixed_iff C [i] hp).mpr fixed
  have attract := (G.letter i).attracting G.domain (C.forward hp) hit
  have stay : MapsTo (conjugate h k f i) (h '' Γ) (h '' Γ) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,inv hz,(F.words C [i] (inside hz)).symm⟩
  obtain ⟨z,hz,eq⟩ := fixed_in_curve attract (live.image h)
    ((image_mono inside).trans C.forward.image_subset) (image_closed C inside closed) stay
  rwa [←C.left.injOn (inside hz) hp eq]

open Filter Topology in
theorem nonlinear (R : AllReal Ω f) (nh : ¬ConjugateHomothetic Ω (range f))
    (C : Chart Ω U h k) : ¬ Straight U (conjugate h k f) := by
  intro straight
  apply nh
  refine ⟨h,C.hol,C.left.injOn,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨a,b,eq⟩ := straight i
  obtain ⟨p,hp,fix⟩ := (F.fixed_point [i] (List.cons_ne_nil _ _)).1.exists
  have read := F.multiplier C [i] hp fix
  have localEq : conjugate h k f i =ᶠ[𝓝 (h p)] fun z => a*z+b :=
    (C.target.eventually_mem (C.forward hp)).mono eq
  have atPoint : deriv (conjugate h k f i) (h p) = a := by
    rw [localEq.deriv_eq,(((hasDerivAt_id' (h p)).const_mul a).add_const b).deriv,mul_one]
  have mulEq : deriv (word f [i]) p = a := read.symm.trans atPoint
  have real : a.im = 0 := by rw [←mulEq]; exact R [i] (List.cons_ne_nil _ _) p hp fix
  have nz : a ≠ 0 := by rw [←mulEq]; exact F.regular i _ hp
  refine ⟨a.re,fun e => nz ((ofReal_re_of_im real).symm.trans (by simp [e])),b,?_⟩
  intro z hz
  rw [ofReal_re_of_im real]
  exact (F.words C [i] hz).symm.trans (eq _ (C.forward hz))

end CutOverlaps.Curve
