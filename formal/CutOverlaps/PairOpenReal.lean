import CutOverlaps.PairOpenWords
import CutOverlaps.PairOpenTransfer

/-! Real multipliers on a possibly unbounded plane domain. The
finite-interval conclusion uses a coordinate normalized at the
fixed point of the prescribed word. -/

noncomputable section
open Set Function
namespace RealMultipliers.OpenFamily

variable {Ω U : Set ℂ} {h k : ℂ → ℂ} {ι : Type*} {φ : ι → ℂ → ℂ}
    (F : OpenFamily Ω φ)

include F

theorem real_iff :
    AllReal Ω φ ↔ InvariantCurve Ω (range φ) ∨ ConjugateHomothetic Ω (range φ) := by
  obtain ⟨p,hp⟩ := F.conn.nonempty
  obtain ⟨U,h,k,C,G,_⟩ := F.bounded_at hp
  have maps (i) := (F.letter i).maps
  have agree (i) (z) (hz : z ∈ Ω) : conjugate h k φ i (h z) = h (φ i z) := F.words C [i] hz
  have back (i) (y) (hy : y ∈ U) : φ i (k y) = k (conjugate h k φ i y) :=
    C.reverse_letters maps agree hy
  rw [F.all_real C,G.real_iff]
  exact ⟨Or.imp (C.pull_invariant maps agree) (C.pull_homothetic agree),
    Or.imp (C.flip.pull_invariant (fun i => (G.letter i).maps) back)
      (C.flip.pull_homothetic back)⟩

theorem linearized_curve [Finite ι] (R : AllReal Ω φ)
    (nh : ¬ConjugateHomothetic Ω (range φ)) (w : List ι) (hw : w ≠ [])
    {p : ℂ} (hp : p ∈ Ω) (hf : word φ w p = p) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H Ω ∧ InjOn H Ω ∧ Bornology.IsBounded (H '' Ω) ∧
      H p = 0 ∧ deriv H p = 1 ∧ (∀ z ∈ Ω, H (word φ w z) = deriv (word φ w) p * H z) ∧
      FiniteLineCurve Ω (range φ) H := by
  obtain ⟨U,h,k,C,G,norm⟩ := F.bounded_at hp
  have maps (i) := (F.letter i).maps
  have agree (i) (z) (hz : z ∈ Ω) : conjugate h k φ i (h z) = h (φ i z) := F.words C [i] hz
  have no : ¬ConjugateHomothetic U (range (conjugate h k φ)) :=
    fun eq => nh (C.pull_homothetic agree eq)
  have fix := (F.fixed_iff C w hp).mpr hf
  have E := G.embeds w hw
  have A := E.attracting G.domain (C.forward hp) fix
  let u := koenigs (word (conjugate h k φ) w) (h p)
  have curve : FiniteLineCurve U (range (conjugate h k φ)) u :=
    G.finite_curve ((F.all_real C).mp R) no ⟨w,hw,rfl⟩ (C.forward hp) fix
  refine ⟨u ∘ h,A.analytic.comp C.hol C.forward,A.injective.comp C.left.injOn C.forward,
    ?_,A.value,?_,?_,C.pull_finite maps agree curve⟩
  · refine (E.bounded_chart G.domain (C.forward hp) fix).subset ?_
    rintro _ ⟨z,hz,rfl⟩
    exact mem_image_of_mem u (C.forward hz)
  · rw [deriv_comp p (A.analytic _ (C.forward hp)).differentiableAt
      (C.hol _ hp).differentiableAt,norm,mul_one]
    exact A.local_chart.2
  intro z hz
  rw [comp_apply,←F.words C w hz,←F.multiplier C w hp hf]
  exact A.intertwines (C.forward hz)

end RealMultipliers.OpenFamily
