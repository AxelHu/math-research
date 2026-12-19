import MultiplicativeConvolutions.CalendarGridList
import Mathlib.Data.Finset.Card

/-! Iterated near-displacements stay near a progression; any one
nonzero coordinate gives bounded multiplicity of unit-grid labels. -/
noncomputable section
namespace MultiplicativeConvolutions.DisplacementProgression

open Set
open scoped Classical BigOperators

theorem progression_error (x : ℕ→ℝ) (z ε : ℝ) (N : ℕ)
    (hStep : ∀ i<N,|x (i+1)-x i-z|≤ε) :
    ∀ i≤N,|x i-(x 0+(i:ℝ)*z)|≤(i:ℝ)*ε := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i<N := Nat.lt_of_succ_le hi
    have hh := ih hi'.le
    calc
      _ = |(x (i+1)-x i-z)+(x i-(x 0+(i:ℝ)*z))| := by
        congr 1
        push_cast
        ring
      _ ≤ |x (i+1)-x i-z|+|x i-(x 0+(i:ℝ)*z)| := abs_add_le _ _
      _ ≤ ε+(i:ℝ)*ε := add_le_add (hStep i hi') hh
      _ = _ := by push_cast; ring

theorem abs_lt_one_of_same_floor {a b : ℝ} (h : ⌊a⌋=⌊b⌋) : |a-b|<1 := by
  have h₁ := Int.floor_le a
  have h₂ := Int.lt_floor_add_one a
  have h₃ := Int.floor_le b
  have h₄ := Int.lt_floor_add_one b
  rw [h] at h₁ h₂
  exact abs_lt.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩

theorem same_floor_bounds_index_gap (x : ℕ→ℝ) (z R : ℝ) (N : ℕ)
    (hErr : ∀ i<N,|x i-(x 0+(i:ℝ)*z)|≤R) {i j : ℕ} (hi : i<N) (hj : j<N)
    (hSame : ⌊x i⌋=⌊x j⌋) :
    |(i:ℝ)-(j:ℝ)| * |z|≤1+2*R := by
  rw [←abs_mul]
  have h := abs_lt_one_of_same_floor hSame
  rw [show ((i:ℝ)-(j:ℝ))*z=(x i-x j)+(x j-(x 0+(j:ℝ)*z))+
    (-(x i-(x 0+(i:ℝ)*z))) by ring]
  have hT := (abs_add_le ((x i-x j)+(x j-(x 0+(j:ℝ)*z))) (-(x i-(x 0+(i:ℝ)*z)))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_neg] at hT
  linarith only [hT,h.le,hErr i hi,hErr j hj]

theorem progression_label_multiplicity (x : ℕ→ℝ) (z R : ℝ) (N M : ℕ)
    (hErr : ∀ i<N,|x i-(x 0+(i:ℝ)*z)|≤R) (hz : 0 < |z|) (hM : 1+2*R≤(M:ℝ) * |z|)
    (k : ℤ) :
    ((Finset.range N).filter (fun i=>⌊x i⌋=k)).card≤2*M+1 := by
  let S := (Finset.range N).filter (fun i=>⌊x i⌋=k)
  by_cases hN : S.Nonempty
  · obtain ⟨i,hi⟩ := hN
    let T := Finset.Icc ((i:ℤ)-(M:ℤ)) ((i:ℤ)+(M:ℤ))
    have hC : T.card=2*M+1 := by
      unfold T
      rw [Int.card_Icc]
      omega
    have hSet : S.image (fun j : ℕ=>(j:ℤ))⊆T := by
      intro j hj
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
      have hI := Finset.mem_filter.mp hi
      have hA := Finset.mem_filter.mp ha
      have hGap := same_floor_bounds_index_gap x z R N hErr (Finset.mem_range.mp hA.1) (Finset.mem_range.mp hI.1)
        (hA.2.trans hI.2.symm)
      have hAbs := abs_le.mp (le_of_mul_le_mul_right (hGap.trans hM) hz)
      apply Finset.mem_Icc.mpr
      constructor
      · exact_mod_cast (by linarith only [hAbs.1] : (i:ℝ)-(M:ℝ)≤a)
      · exact_mod_cast (by linarith only [hAbs.2] : (a:ℝ) ≤ i+(M:ℝ))
    have hInj : Function.Injective (fun j : ℕ=>(j:ℤ)) := fun _ _ h=>Int.ofNat.inj h
    change S.card≤_
    exact (Finset.card_image_of_injective S hInj).ge.trans ((Finset.card_le_card hSet).trans_eq hC)
  · have hS : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hN
    change S.card≤_
    simp [hS]

end MultiplicativeConvolutions.DisplacementProgression
