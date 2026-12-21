import PinnedProfiles.Slab

/-! The actual finite covariance estimate at thresholds τ^8 and τ^4. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {X Θ Γ I H K : Type*} [Fintype X] [Fintype Θ] [Fintype I] [Fintype H]
  {J b : ℕ} (T : Tilt (X × Θ) I J) (R : Γ → ReverseTree Θ H K J b)
  (ρ : Law X) (κ : Law Θ) (hd : 0 < T.delta)

/-- Apply to the linear functional Y(θ') = ⟨θ',w⟩/u. The displacement
implication is needed only on the tilted support at fixed source/noise.
The inside bound has to hold on the entire selected angular child. -/
theorem covariance (hμ : T.μ = ρ.pair κ) {i : ℕ} {x : X} {θ : Θ} {τ ε : ℝ}
    (ht : 0 < τ) (hx : 0 < (T.law hd).w (x,θ))
    (htest : tested (fun g => (R g).fixFirst X) (T.law hd) T.μ
      (T.unstable ε) (τ^8) (τ^4) i (x,θ))
    (g : Γ) (d : Fin (b+1)) (outside : H → Prop)
    (hw : ∀ t, 0 < (T.law hd).w (x,t) → (R g).cut i d t = (R g).cut i d θ →
      T.stable ε i (x,t) → ¬outside ((R g).level i t))
    (Y : Θ → ℝ) {A B a : ℝ}
    (hin : ∀ t, (R g).cut i d t = (R g).cut i d θ →
      ¬outside ((R g).level i t) → |Y t - Y θ| ≤ A * τ^2 * a)
    (hout : ∀ t, (R g).cut i d t = (R g).cut i d θ → |Y t - Y θ| ≤ B * a) :
    variance (κ.fibre ((R g).cut i d) ((R g).cut i d θ)) Y ≤
      (A^2 + 2*B^2)*τ^4*a^2 := by
  have ha : τ^8 ≤ 2*(τ^4)^2 := by
    rw [← pow_mul]
    norm_num
    nlinarith [sq_nonneg (τ^4)]
  have hp := T.ac hd (x,θ) hx
  rw [hμ] at hp
  have hθ : 0 < κ.w θ :=
    lt_of_le_of_ne (κ.nonneg θ) (fun h => by simp [Law.pair,← h] at hp)
  let U := (R g).cut i d
  let F t := outside ((R g).level i t)
  have ho : (κ.fibre U (U θ)).mass F ≤ 2*τ^4 := by
    rw [← ρ.pair_fibre κ U hp F, ← hμ]
    apply slab_failure (fun g => (R g).fixFirst X) (T.law hd) T.μ (T.ac hd) hx htest
      (by positivity) ha g d (fun y => outside y.2)
    intro y hy he hy'
    obtain ⟨x',t⟩ := y
    have hx' : x' = x := congrArg Prod.fst he
    subst x'
    exact fun hs => hw t hy (congrArg Prod.snd he) hs hy'
  refine (variance_slab _ Y F ho (c:=Y θ) (A:=A*τ^2*a) (B:=B*a) ?_ ?_).trans_eq ?_
  · exact fun t hy => hin t (κ.in_fibre U hθ hy).1
  · exact fun t hy => hout t (κ.in_fibre U hθ hy).1
  · ring

theorem component_bound {q V C a τ : ℝ} (ht : 0 < τ)
    (hp : τ * q^2 ≤ V) (hv : V ≤ C * τ^4 * a^2) : q^2 ≤ C*τ^3*a^2 := by
  apply le_of_mul_le_mul_left _ ht
  exact (hp.trans hv).trans_eq (by ring)

end PinnedProfiles
