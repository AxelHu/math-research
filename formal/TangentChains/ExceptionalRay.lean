import TangentChains.LiftProbe

/-! For the last coordinate lift the only nonsmooth ray is the
parameter axis. At all points away from it there is at most
one ray of nonzero supporting forms. -/

noncomputable section
namespace TangentChains.Marked

variable {n : ℕ} {k : Fin n} {p : Space n}

def Nonsmooth (k : Fin n) (p : Space n) : Prop :=
  ∃ F G : Space n →ₗ[ℝ] ℝ, Supports k p F ∧ Supports k p G ∧
    F ≠ 0 ∧ G ≠ 0 ∧ ∀ c : ℝ, 0 < c → F ≠ c • G

theorem nonsmooth_axis (hn : 2 ≤ n) (hk : k.val + 1 = n) (a : ℝ) :
    Nonsmooth k (a,0,0) := by
  letI : Nonempty (Fin n) := ⟨k⟩
  have hi : k.val ≠ 0 := by omega
  have hh : Supports k (a,0,0) (cut (scale n) coordinate k) := by
    constructor
    · intro q hq
      obtain ⟨R,hm⟩ := maximum_exists (lifted k) (cut (scale n) coordinate)
      rw [← surface_base hn k hk]
      exact ((lift_image k).surface_face hm 0 le_rfl (by norm_num) q hq).1
    rw [cut,if_neg hi,LinearMap.sub_apply]
    exact sub_self _
  have hu : Supports k (a,0,0) (scale n) := ⟨(lift_image k).nonneg,rfl⟩
  let y : Space n := (0,0,Pi.single k 1)
  have he : cut (scale n) coordinate k y = -1 := by
    rw [cut,if_neg hi,LinearMap.sub_apply]
    change (0 : ℝ) - (Pi.single k 1 : Vec n) k = -1
    simp
  refine ⟨_,_,hh,hu,?_,?_,?_⟩
  · intro hz
    rw [hz,LinearMap.zero_apply] at he
    norm_num at he
  · intro hz
    have hz' : scale n (0,1,0) = 1 := rfl
    rw [hz,LinearMap.zero_apply] at hz'
    exact zero_ne_one hz'
  intro c _ hz
  rw [hz,LinearMap.smul_apply,smul_eq_mul,show scale n y = 0 from rfl,mul_zero] at he
  norm_num at he

theorem nonsmooth_iff (hn : 2 ≤ n) (hk : k.val + 1 = n) (hp : p ∈ lifted k) :
    Nonsmooth k p ↔ ∃ a : ℝ, 0 ≤ a ∧ p = a • axis n := by
  constructor
  · rintro ⟨F,G,h,g,hf,hg,hnp⟩
    rcases ((lift_image k).nonneg p hp).eq_or_lt with h0|hs
    · change 0 = p.2.1 at h0
      obtain ⟨b,_,ha,_,_,_,hy⟩ := hp
      rw [← h0,zero_smul] at hy
      refine ⟨p.1,ha,?_⟩
      apply Prod.ext
      · simp [axis]
      apply Prod.ext <;> simp [axis,hy,← h0]
    obtain ⟨c,hc,he⟩ := unique_support hk hp hs h g hf hg
    exact (hnp c hc he).elim
  rintro ⟨a,_,rfl⟩
  simpa [axis] using nonsmooth_axis hn hk a

end TangentChains.Marked
