import AtomicProfiles.Gap
import AtomicProfiles.Twisted

/-! Exact grid cardinality and dynamics. -/

noncomputable section
namespace AtomicProfiles
open MeasureTheory SpectralThresholds Function

variable {b m : ℕ} {ω : ℂ}

lemma phase_unit (hb : 2 ≤ b) (hω : ω^(b-1) = 1) : ‖ω‖ = 1 :=
  unit_of_power (by omega) hω norm_one

lemma grid_size (hb : 2 ≤ b) (hm : 0 < m) (hω : ω^(b-1) = 1) :
    (Grid b m ω).Finite ∧ (Grid b m ω).ncard = b^m-1 := by
  have hd : 0 < b^m-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hb hm.ne')
  have hu := phase_unit hb hω
  obtain ⟨S⟩ := Frequencies.exists hd hu
  have hi : first '' Grid b m ω = ↑S.freq := by
    ext z
    rw [Finset.mem_coe, S.roots]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr (unit_of_power hd hz hu)⟩
      obtain ⟨x,hx⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).surjective c
      rw [AddCircle.homeomorphCircle_apply] at hx
      have he : first x = z := congrArg (fun q : Circle => (q:ℂ)) hx
      exact ⟨x, (show first x ^ (b^m-1) = ω by rw [he, hz]), he⟩
  constructor
  · apply Set.Finite.of_finite_image _ first_injective.injOn
    rw [hi]
    exact S.freq.finite_toSet
  · rw [← first_injective.injOn.ncard_image, hi, Set.ncard_coe_finset, S.size]

lemma grid_forward (hb : 2 ≤ b) (hω : ω^(b-1) = 1) :
    Set.MapsTo (times b) (Grid b m ω) (Grid b m ω) := by
  intro x hx
  change first x ^ (b^m-1) = ω at hx
  change first (times b x) ^ (b^m-1) = ω
  have hs : first (times b x) = first x^b := by
    simpa only [iterate_one, pow_one] using first_iterate b 1 x
  rw [hs, ← pow_mul, Nat.mul_comm, pow_mul, hx]
  calc
    _ = ω^(b-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
    _ = ω := by rw [pow_succ, hω, one_mul]

lemma grid_shift (hb : 2 ≤ b) {x : Torus} (hx : x ∈ Grid b m ω) :
    first ((times b)^[m] x) = ω * first x := by
  change first x ^ (b^m-1) = ω at hx
  rw [first_iterate, ← hx, ← pow_succ, Nat.sub_add_cancel (one_le_pow₀ (by omega : 1 ≤ b))]

lemma grid_injective (hb : 2 ≤ b) (hm : 0 < m) (hω : ω^(b-1) = 1) :
    Set.InjOn (times b) (Grid b m ω) := by
  intro x hx y hy hxy
  have he := congrArg (fun t => first ((times b)^[m-1] t)) hxy
  change first ((times b)^[m-1] (times b x)) =
    first ((times b)^[m-1] (times b y)) at he
  rw [← iterate_succ_apply, ← iterate_succ_apply,
    show (m-1).succ = m by omega, grid_shift hb hx, grid_shift hb hy] at he
  have hne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_unit hb hω]; exact one_ne_zero)
  exact first_injective (mul_left_cancel₀ hne he)

end AtomicProfiles
