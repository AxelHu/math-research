import PlaneGap.Survival

/-! Finite probability core of the visible-scale estimate. The information
assumptions are stated per prefix and the child bound holds for every
choice of one target per coarse label. -/

noncomputable section

namespace PlaneGap.Reports

open Finset Real

variable {A B C U D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype U]
  [DecidableEq B] [DecidableEq C] [DecidableEq U] [Nonempty D]
  (R : Reports A B C) (P : Law A)

theorem visible (hp : ∀ x, 0 < P.p x) (n : ℕ) (M : ℕ → ℕ)
    (b : A → U) (T : D → A → Bool) (d H ε L : ℝ)
    (hH : 0 < H) (he : 0 < ε) (heH : ε ≤ 2*H) (hL : 0 < L)
    (hb : ∀ j, j < n → ∀ x, |d - R.info P j x| ≤ H)
    (hm : ∀ j, j < n → ∀ u,
      ∑ x with R.history j x = u, P.p x * (d - R.info P j x) ≤ 0)
    (hc : ∀ (f : U → D) j, j < n → ∀ u,
      (R.allowed (testUnion b T f) j u).card ≤ M j) :
    ∃ good : Finset A,
      (∑ x ∈ good, P.p x) ≥ 1 - exp (-(n : ℝ)*ε^2/(4*H^2)) -
        (∏ j ∈ range n, (M j : ℝ)) / L ∧
      ∀ u t, (∑ x ∈ good with b x = u ∧ T t x = true, P.p x) ≤
        L * parent P b u / exp (n * (d-ε)) := by
  let θ := ε/(2*H^2)
  have ht : 0 ≤ θ := by unfold θ; positivity
  have hl : θ*H ≤ 1 := by
    rw [show θ*H = ε/(2*H) by unfold θ; field_simp]
    exact (div_le_iff₀ (by positivity : 0 < 2*H)).mpr (by linarith)
  have htail := R.lower_tail P d H θ (n*ε) ht hl n hb hm
  have ht' : n*(θ*H)^2 - θ*(n*ε) = -(n : ℝ)*ε^2/(4*H^2) := by
    unfold θ
    field_simp
    ring
  rw [ht',← mul_sub] at htail
  obtain ⟨bad,hbad,hkeep⟩ := R.proxy_tests P hp n M b T (n*(d-ε)) L hL hc
  exact discard P b T _ _ _ _ _ hL htail bad hbad hkeep

end PlaneGap.Reports
