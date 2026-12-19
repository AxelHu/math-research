import ObservedBands.Visible.Energy

/-! From a supplementary row to a uniform estimate for every
exceptional frequency ball. A row may depend on the outer variable
and on the first prefix. -/

noncomputable section
namespace Visible
open Finset Real

variable {I : Type*} [Fintype I] {r c : ℝ} {N : ℕ}

def cell (u t r : ℝ) : ℝ := if |u-t|≤r then 1 else 0
def IntervalCap (w u : I → ℝ) (r c : ℝ) : Prop :=
  ∀ t, ∑ j, w j*cell (u j) t r ≤ c

def mark (t r : ℝ) (N : ℕ) (k : Fin (2*N+1)) := t-(N:ℝ)*r+(k.val:ℝ)*r

theorem grid_cell (hr : 0<r) {u t : ℝ} (h : |u-t|≤(N:ℝ)*r) :
    ∃ k : Fin (2*N+1), |u-mark t r N k|≤r := by
  let y := (u-(t-(N:ℝ)*r))/r
  have hl : 0≤y := div_nonneg (by linarith only [(abs_le.mp h).1]) hr.le
  have hu : y≤2*(N:ℝ) := (div_le_iff₀ hr).mpr (by linarith only [(abs_le.mp h).2])
  have hk := Nat.floor_le hl
  have hj := Nat.lt_floor_add_one y
  have hc : ⌊y⌋₊≤2*N := by exact_mod_cast hk.trans hu
  refine ⟨⟨⌊y⌋₊,by omega⟩,?_⟩
  change |u-(t-(N:ℝ)*r+(↑⌊y⌋₊:ℝ)*r)|≤r
  have h₁ := (le_div_iff₀ hr).mp hk
  have h₂ := (div_lt_iff₀ hr).mp hj
  exact abs_le.mpr ⟨by linarith only [h₁,hr],by linarith only [h₂]⟩

theorem wide_cap {w u : I → ℝ} (hw : ∀ i, 0≤w i) (hr : 0<r)
    (hc : IntervalCap w u r c) (t : ℝ) (N : ℕ) :
    ∑ j, w j*cell (u j) t ((N:ℝ)*r) ≤ (2*(N:ℝ)+1)*c := by
  let E (k : Fin (2*N+1)) (j : I) := cell (u j) (mark t r N k) r
  have he (j : I) : cell (u j) t ((N:ℝ)*r) ≤ 0 + ∑ k, E k j := by
    have hp (k : Fin (2*N+1)) (_ : k∈univ) : 0≤E k j := by
      unfold E cell
      split <;> norm_num
    rw [zero_add,cell]
    split_ifs with h
    · obtain ⟨k,hk⟩ := grid_cell hr h
      exact (show E k j=1 from if_pos hk).symm.le.trans (single_le_sum hp (mem_univ k))
    exact sum_nonneg hp
  have h := ObservedBands.strips w (fun j => cell (u j) t ((N:ℝ)*r)) E hw
    (le_refl (0:ℝ)) he (le_refl (∑ i, w i)) (fun k => hc (mark t r N k))
  simpa using h

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Transverse (w : I → ℝ) (ξ : I → V) (r c : ℝ) (N : ℕ) : Prop :=
  ∀ i, ∃ (z : V →L[ℝ] ℝ) (u p : I → ℝ) (A B : ℝ), 0<B ∧
    (‖z‖+A)/B≤(N:ℝ)*r ∧ (∀ j, |p i-p j|≤A) ∧
    (∀ j, z (ξ i-ξ j)=B*(u i-u j)+(p i-p j)) ∧ IntervalCap w u r c

theorem transverse_cap {w : I → ℝ} {ξ : I → V} (hw : ∀ i, 0≤w i) (hr : 0<r)
    (h : Transverse w ξ r c N) :
    UnitCap w ξ ((2*(N:ℝ)+1)*c) := by
  intro i y
  obtain ⟨z,u,p,A,B,hb,hs,hp,hz,hc⟩ := h i
  let t := (B*u i-z y)/B
  have ht : B*t=B*u i-z y := mul_div_cancel₀ _ hb.ne'
  refine le_trans (sum_le_sum ?_) (wide_cap hw hr hc t N)
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hw j)
  rw [hit,cell]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exfalso
    apply h₂
    have hl : |B*(u i-u j)+(p i-p j)-z y|≤‖z‖ := by
      rw [←hz,←map_sub,←Real.norm_eq_abs]
      refine (z.le_opNorm _).trans ?_
      rw [dist_eq_norm] at h₁
      exact mul_le_of_le_one_right (norm_nonneg z) h₁
    rw [abs_sub_comm]
    exact (ObservedBands.strip_width (hp j) hl hb ht).trans hs
  · norm_num
  · exact le_rfl

end Visible
