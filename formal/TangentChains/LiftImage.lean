import TangentChains.LiftAdd
import TangentChains.ProjectedForms

/-! The normalized projection of the lift is the punctured nested
ball body. The entire fiber at scale zero is the parameter ray. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {n : ℕ}

def scale (n : ℕ) : Space n →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ (Vec n)).comp (LinearMap.snd ℝ ℝ (ℝ × Vec n))

def coordinate (i : Fin n) : Space n →ₗ[ℝ] ℝ where
  toFun p := p.2.2 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lift_image (k : Fin n) : Projection (lifted k) (scale n) coordinate := by
  constructor
  · rintro p ⟨b,_,_,hs,_⟩
    exact hs
  · rintro p ⟨b,_,_,_,_,_,hy⟩ hs i
    change p.2.1 = 0 at hs
    change p.2.2 i = 0
    rw [hy,hs,zero_smul,Pi.zero_apply]
  · rintro p ⟨b,hb,_,_,_,hd,hy⟩ hs
    change 0 < p.2.1 at hs
    refine ⟨position b,position_mem hb,?_,?_⟩
    · intro he
      rw [marked_defect hb he,mul_zero] at hd
      exact hs.not_ge hd
    intro i
    exact congrFun hy i
  intro y hy hne
  obtain ⟨b,hb,he,hd⟩ := positive_rows k hy hne
  refine ⟨(1,defect b,defect b • y),?_,hd,fun _ => rfl⟩
  exact ⟨b,hb,zero_le_one,hd.le,hd.le,(one_mul _).symm.le,by rw [he]⟩

theorem round_in_body (k : Fin n) {v : Vec n} (h : sq v ≤ 1)
    (hk : ∀ i, k < i → v i = 0) : center + v ∈ body n := by
  let z (i : Fin n) := if i = k then v else 0
  refine ⟨z,?_,?_⟩
  · intro i
    by_cases hi : i = k
    · subst i
      simpa only [z,if_pos rfl] using (show InLayer k v from ⟨h,hk⟩)
    simp [z,hi,InLayer,sq]
  intro j
  rw [Finset.sum_eq_single k]
  · simp [z]
  · intro i _ hi
    simp [z,hi]
  · simp

end TangentChains.Marked
