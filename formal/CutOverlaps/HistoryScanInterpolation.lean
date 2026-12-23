import CutOverlaps.HistoryScanExpand

/-! The interpolation order only needs t^d ≤ σ. All remaining
parameters, including the nodal separation, affect the constant
alone. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Newton
open Disks
variable {f B : ℂ → ℂ} {a u x y : ℂ} {R M C σ t L ε : ℝ} {d : ℕ}

theorem one (pt : 0 < t) (pe : 0 < ε) (apart : ε*t ≤ dist x y)
    (first : ‖f x‖ ≤ L*σ) (last : ‖f y‖ ≤ L*σ) :
    ‖dslope f y x‖ ≤ 2*L/ε*(σ/t) := by
  have h := (norm_sub_le _ _).trans (add_le_add first last)
  rw [same,norm_mul,←dist_eq_norm] at h
  apply (mul_le_mul_iff_right₀ (mul_pos pe pt)).mp
  refine (mul_le_mul_of_nonneg_right apart (norm_nonneg _)).trans (h.trans ?_)
  field_simp
  linarith

theorem amount (d : ℕ) (pr : 0 < R) (pm : 0 < M) (pc : 0 < C)
    (pl : 0 < L) (pe : 0 < ε) :
    ∃ U : ℝ, 0 < U ∧
    ∀ (f B : ℂ → ℂ) (I : Set ℂ) (z : Fin d → ℂ) (a : ℂ) (t σ : ℝ),
      Bound f a R M → Geometry B I C t → tight B I a R d → t ≤ 1 → t^d ≤ σ →
      (∀ j, z j ∈ I) → (∀ j k, j ≠ k → ε*t ≤ dist (B (z j)) (B (z k))) →
      (∀ j, ‖f (B (z j))‖ ≤ L*σ) → control f B I (U*σ) := by
  induction d generalizing R M L with
  | zero =>
    refine ⟨M+2*M/(R/2)*C,by positivity,?_⟩
    intro f B I z a t σ h geom ready pt big _ _ _
    exact base h geom ready pt (by simpa only [pow_zero] using big)
  | succ d ih =>
    obtain ⟨U,pu,bound⟩ := ih (L := 2*L/ε) (R := R/4) (M := 2*M/(R/2))
      (by positivity) (by positivity) (by positivity)
    refine ⟨L+2*C*U,by positivity,?_⟩
    intro f B I z a t σ h geom ready pt big live sep val
    have ht := geom.pos
    have ps := (pow_pos ht _).trans_le big
    refine lift geom ps pu pl (live 0) (val 0) (bound _ B I (fun j => z j.succ) a t (σ/t)
      (next h (ready.near (live 0) pr)) geom ready.further pt ?_
      (fun j => live j.succ) ?_ ?_)
    · rw [le_div_iff₀ ht,←pow_succ]
      exact big
    · intro j k jk
      exact sep j.succ k.succ (Fin.succ_injective _ |>.ne jk)
    intro j
    exact one ht pe (sep j.succ 0 (Fin.succ_ne_zero j)) (val j.succ) (val 0)

end Newton

end CutOverlaps.History.Sets.Scan
