import GaussianPins.Small

/-!
# Local nets imply intervals in every projection

A moving centre is coded separately along each rotation orbit. Finite
approximations suffice by compactness of the attractor.
-/
noncomputable section
open Complex Set Filter Topology
namespace GaussianPins.System
variable {m : ℕ} (S : System m)

def Net (R : ℝ) : Prop :=
  ∀ v : Circle, ∃ a, ∀ t : ℝ, |t| ≤ R →
    ∃ j, |t - (project v (S.digit j) - project v (S.digit a))| ≤ R / S.N

lemma step_re (v : Circle) (a : Fin m) (z : ℂ) :
    project v (S.step a z) =
      project v (S.digit a) + S.N⁻¹ * project (v*S.unit⁻¹) z := by
  simp only [step,project,S.linear_part,mul_add,Circle.coe_mul,Complex.add_re]
  rw [show (v:ℂ) * ((S.N⁻¹:ℝ) * ((↑(S.unit⁻¹)):ℂ) * z) =
    ((S.N⁻¹:ℝ):ℂ) * (v * (↑(S.unit⁻¹):ℂ) * z) by ring]
  simp

theorem intervals {R : ℝ} (h : S.Net R) (v : Circle) :
    ∃ c : ℝ, Icc (c-R) (c+R) ⊆ project v '' S.attractor := by
  choose a ha using h
  let C (u : Circle) := S.code (fun j => a (u * S.unit⁻¹ ^ j))
  have ec (u : Circle) : C u = S.step (a u) (C (u * S.unit⁻¹)) := by
    unfold C
    rw [S.shift (fun j => a (u * S.unit⁻¹ ^ j))]
    simp only [pow_zero,mul_one,pow_succ',mul_assoc]
  have approx (n : ℕ) (u : Circle) (t : ℝ) (ht : |t| ≤ R) :
      ∃ y ∈ S.attractor, |project u (C u) + t - project u y| ≤ S.N⁻¹ ^ n * R := by
    induction n generalizing u t with
    | zero =>
      refine ⟨C u,Set.mem_range_self _,?_⟩
      simpa using ht
    | succ n ih =>
      obtain ⟨j,hj⟩ := ha u t ht
      let r := S.N * (t - (project u (S.digit j) - project u (S.digit (a u))))
      have hr : |r| ≤ R := by
        unfold r
        rw [abs_mul,abs_of_pos S.pos,mul_comm]
        exact (le_div_iff₀ S.pos).mp hj
      obtain ⟨y,hy,he⟩ := ih (u*S.unit⁻¹) r hr
      refine ⟨S.step j y,?_,?_⟩
      · rw [S.self_similar]
        exact mem_iUnion.mpr ⟨j, y, hy,rfl⟩
      rw [ec u,S.step_re,S.step_re]
      have hn : S.N ≠ 0 := S.pos.ne'
      rw [show _ + _ * _ + t - (_ + _ * project _ y) =
          S.N⁻¹ * (project (u*S.unit⁻¹) (C (u*S.unit⁻¹)) + r - project (u*S.unit⁻¹) y) by
          unfold r
          field_simp
          ring,
        abs_mul, abs_of_pos (inv_pos.mpr S.pos),pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left he (inv_pos.mpr S.pos).le
  refine ⟨project v (C v),?_⟩
  rintro z ⟨hz,hz'⟩
  have he : Tendsto (fun n : ℕ => S.N⁻¹ ^ n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_pos.mpr S.pos).le S.small).mul_const R
  rw [← (S.compact.image (continuous_project v)).isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  obtain ⟨y,hy,hh⟩ := approx n v (z-project v (C v)) (by rw [abs_le]; constructor <;> linarith)
  refine ⟨project v y,⟨y,hy,rfl⟩,?_⟩
  rw [Real.dist_eq]
  rw [add_sub_cancel] at hh
  exact hh.trans_lt hn

end GaussianPins.System
