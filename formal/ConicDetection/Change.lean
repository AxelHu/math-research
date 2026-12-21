import ConicDetection.Projective

/-!
# Change of coordinates for a matched pair

Five distinguished sites suffice. Matching the squares at infinity
and zero and interpolating the three remaining quartic coefficients
gives exactly the determinant-squared transformation of the defect.
-/

namespace ConicDetection

open PhaseDetection PhaseDetection.Refinement Finset

variable {F I J : Type*} [Field F]

/-- A set in a projective frame with two additional finite points. -/
def Five (p : J → Option F) : Prop :=
  none ∈ Set.range p ∧ some 0 ∈ Set.range p ∧ some 1 ∈ Set.range p ∧
    ∃ a b : F, some a ∈ Set.range p ∧ some b ∈ Set.range p ∧
      a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b

private def mix (x : Quad F) : Quad F :=
  (2*x.1*x.2.1, x.2.1^2 + 2*x.1*x.2.2, 2*x.2.1*x.2.2)

private def response (g : Frame F) : Quad F →ₗ[F] F where
  toFun x := 2*g.u*g.v*(g.u*g.z+g.v*g.w)*x.1 +
    4*g.u*g.v*g.w*g.z*x.2.1 + 2*g.w*g.z*(g.u*g.z+g.v*g.w)*x.2.2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

variable [Fintype I] {p : J → Option F} {π τ : J → Equiv.Perm I} {X Y : I → Quad F}

private theorem square_sum (X : I → Quad F) (t : F) :
    (∑ i, eval (some t) (X i) ^ 2) =
      (∑ i, (X i).1 ^ 2) + t^4 * (∑ i, (X i).2.2 ^ 2) +
        t * eval (some t) (∑ i, mix (X i)) := by
  rw [map_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [eval_finite, mix]
  ring

private theorem phase_sum (g : Frame F) (X : I → Quad F) :
    (∑ i, phase F (g.pull (X i))) =
      g.det^2 * (∑ i, phase F (X i)) + 4*g.u^2*g.v^2 * (∑ i, (X i).1^2) +
        4*g.w^2*g.z^2 * (∑ i, (X i).2.2^2) + response g (∑ i, mix (X i)) := by
  simp only [map_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp [response, Frame.det, Frame.pull, mix]
  ring

theorem defect_pull (g : Frame F) (hp : Five p)
    (hm : Match (read p) π τ X Y) :
    defect (phase F) (g.pull ∘ X) (g.pull ∘ Y) = g.det^2 * defect (phase F) X Y := by
  obtain ⟨h₀, h₁, h₂, a, b, ha, hb, ha0, ha1, hb0, hb1, hab⟩ := hp
  have eq (t : Option F) (ht : t ∈ Set.range p) :
      (∑ i, eval t (X i)^2) = ∑ i, eval t (Y i)^2 := by
    obtain ⟨j, rfl⟩ := ht
    exact (Fintype.sum_equiv (π j) (fun i => eval (p j) (Y i)^2)
      (fun i => eval (p j) (X i)^2) (fun i => congrArg (· ^ 2) (hm j i).1)).symm
  have hc : (∑ i, (X i).2.2^2) = ∑ i, (Y i).2.2^2 := eq _ h₀
  have hx : (∑ i, (X i).1^2) = ∑ i, (Y i).1^2 := by simpa using eq _ h₁
  have hz (t : F) (ht : some t ∈ Set.range p) (hne : t ≠ 0) :
      eval (some t) ((∑ i, mix (X i)) - ∑ i, mix (Y i)) = 0 := by
    have ht' := eq _ ht
    rw [square_sum, square_sum, hc, hx, add_right_inj, mul_right_inj' hne] at ht'
    rw [map_sub, ht', sub_self]
  have hmix := sub_eq_zero.mp (three_roots
    (mt Option.some.inj ha1.symm) (mt Option.some.inj hb1.symm) (mt Option.some.inj hab)
    (hz 1 h₂ one_ne_zero) (hz a ha ha0) (hz b hb hb0))
  simp only [defect, Function.comp_apply, phase_sum, hc, hx, hmix]
  ring

variable [DecidableEq F] [Fintype F] {ψ : AddChar F ℂ}

/-- Transport a fixed test in both directions, keeping its actual permutation pair. -/
theorem effective_change (hF : ringChar F ≠ 2) (hψ : ψ.IsPrimitive)
    {g : Frame F} (hg : g.det ≠ 0) (hp : Five (g.act ∘ p)) :
    Effective p π τ ψ ↔ Effective (g.act ∘ p) π τ ψ := by
  rw [effective_iff hF hψ, effective_iff hF hψ]
  constructor
  · rintro ⟨X,Y,hm,hd⟩
    have he (A : I → Quad F) : g.pull ∘ (g.adj.pull ∘ A) = (g.det^2) • A := by
      funext i
      exact g.pull_adj (A i)
    have ht : Match (read (g.act ∘ p)) π τ (g.adj.pull ∘ X) (g.adj.pull ∘ Y) := by
      apply (g.match_pull hg).mp
      rw [he, he]
      exact hm.scale_rows _
    refine ⟨_, _, ht, ?_⟩
    intro hz
    have hy := defect_pull g hp ht
    rw [he, he, defect_scale, hz, mul_zero] at hy
    exact mul_ne_zero hd (pow_ne_zero _ (pow_ne_zero _ hg)) hy
  · rintro ⟨X,Y,hm,hd⟩
    refine ⟨_, _, (g.match_pull hg).mpr hm, ?_⟩
    rw [defect_pull g hp hm]
    exact mul_ne_zero (pow_ne_zero _ hg) hd

end ConicDetection
