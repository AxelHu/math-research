import CutOverlaps.PlaceSelectMag
import CutOverlaps.PlaceSelectFrame
import CutOverlaps.PlaceSelectFactors

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

def Limited (v : Place) (D : Finset Mat) : Prop :=
  ∃ C : ℝ, ∀ X ∈ words D, mag v X ≤ C

def Kind (v : Place) : Prop :=
  IsNonarchimedean v ∨ ∃ ι : ℂ →+* ℂ, ∀ z, v z = ‖ι z‖

def Retains (D E : Finset Mat) : Prop :=
  ∀ v : Place, Kind v → Limited v E → Limited v D

variable {D E W : Finset Mat} {v : Place}

theorem Retains.trans (d : Retains D E) (e : Retains E W) : Retains D W :=
  fun v h c => d v h (e v h c)

theorem Retains.of_subset (g : D ⊆ E) : Retains D E := by
  rintro v _ ⟨C,h⟩
  exact ⟨C,fun X hx => h X (Submonoid.closure_mono g hx)⟩

theorem trace_bounded (d : Frame D) (h : ∀ X ∈ words D, v X.trace ≤ 2) (Y : Mat) :
    ∃ C : ℝ, ∀ X ∈ words D, v (Y * X).trace ≤ C := by
  have hY : Y ∈ Submodule.span ℂ (↑D : Set Mat) := by rw [d.span]; exact trivial
  induction hY using Submodule.span_induction with
  | mem Y hy => exact ⟨2,fun X hx => h _ (mul_mem (Submonoid.subset_closure hy) hx)⟩
  | zero => exact ⟨0,fun X _ => by simp⟩
  | add Y Z _ _ u w =>
    obtain ⟨C,f⟩ := u
    obtain ⟨R,g⟩ := w
    refine ⟨C+R, fun X hx => ?_⟩
    rw [add_mul,trace_add]
    exact (v.add_le _ _).trans (add_le_add (f X hx) (g X hx))
  | smul c Y _ u =>
    obtain ⟨C,f⟩ := u
    refine ⟨v c * C,fun X hx => ?_⟩
    rw [smul_mul_assoc,trace_smul,smul_eq_mul,map_mul]
    exact mul_le_mul_of_nonneg_left (f X hx) (v.nonneg _)

theorem Frame.large (d : Frame D) (bad : ¬ Limited v D) :
    ∃ X ∈ words D, 2 < v X.trace := by
  by_contra! f
  choose C h using fun i j : Fin 2 => trace_bounded d f (single j i 1)
  refine bad ⟨Finset.univ.sup' Finset.univ_nonempty
    (fun t : Fin 2 × Fin 2 => C t.1 t.2),fun X hx => mag_le.mpr fun i j => ?_⟩
  have t := h i j X hx
  rw [trace_single_mul,one_smul] at t
  exact t.trans (Finset.le_sup' (fun p : Fin 2 × Fin 2 => C p.1 p.2)
    (Finset.mem_univ (i,j)))

structure Prox (v : Place) (D : Finset Mat) where
  G : Mat
  g : G ∈ positive D
  P : Mat
  p : P.det ≠ 0
  a : ℂ
  b : ℂ
  an : a ≠ 0
  bn : b ≠ 0
  gt : v b < v a
  diag : P⁻¹ * G * P = diag2 a b

theorem Frame.prox (d : Frame D) (ok : ∀ X ∈ D, Signed X) (bad : ¬ Limited v D) :
    Nonempty (Prox v D) := by
  obtain ⟨G,g,t⟩ := d.large bad
  have u := Signed.word ok g
  obtain ⟨P,p,a,b,h,e⟩ := large_trace u t
  have ab := mul_ne_zero_iff.mp ((diag_det p e).symm ▸ u.ne)
  rcases word_cases g with rfl|s
  · rw [trace_fin_two,one_apply_eq,one_apply_eq] at t
    have h2 := v.add_le 1 1
    rw [map_one] at h2
    linarith
  exact ⟨G,s,P,p,a,b,ab.1,ab.2,h,e⟩

end CutOverlaps.PlaceSelect
