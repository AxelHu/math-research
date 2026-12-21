import PlanarPins.Trial

/-! Pass to limiting information from arbitrary finite observations, without extracting distance entropy limits. -/

noncomputable section
open Set Filter SharpProfiles SpreadProjections PinnedProfiles PairedEntropy IrregularPins Real
open scoped Classical

namespace PlanarPins


namespace Trial

variable {Ω A B I J : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    [Fintype I] [Fintype J] (T : Trial Ω A B I J)

/-- Only one-sided bounds are needed at each depth. The endpoint law
and the intermediate law can depend on u and on the tolerance. -/
structure AtDepth (g X : ℝ → ℝ) (u N e : ℝ) : Prop where
  scale : 0 < N
  fineMass : ∀ x, 0 < T.Q.w x → (g 1-e)*N ≤ info T.P T.pin T.fine x
  coarseMass : ∀ x, 0 < T.Q.w x → info T.P T.pin T.coarse x ≤ (g u+e)*N
  fineEntropy : givenH T.Q (bundle T.pin T.obs) T.fine ≤ (X 1+e)*N
  coarseEntropy : (X u-e)*N ≤ givenH T.Q (bundle T.pin T.obs) T.coarse
  cap : T.L ≤ (1-u+e)*N
  small : T.loss ≤ e*N

theorem approx {g X : ℝ → ℝ} {u N e : ℝ} (A : T.AtDepth g X u N e) :
    g 1-X 1 ≤ g u-X u+(1-u)+6*e := by
  have h₁ : (g 1-e)*N ≤ T.Q.ev (info T.P T.pin T.fine) :=
    (T.Q.ev_const _).ge.trans (T.Q.ev_mono A.fineMass)
  have h₂ : T.Q.ev (info T.P T.pin T.coarse) ≤ (g u+e)*N :=
    (T.Q.ev_mono A.coarseMass).trans_eq (T.Q.ev_const _)
  have ht := T.bridge
  unfold score at ht
  apply le_of_mul_le_mul_right _ A.scale
  linarith only [h₁,h₂,A.fineEntropy,A.coarseEntropy,A.cap,A.small,ht]

end Trial

/-- The alphabets can change at every approximation. -/
def Sampled (g X : ℝ → ℝ) :=
  ∀ u ∈ Icc (0:ℝ) 1, ∀ e : ℝ, 0 < e →
    ∃ a b c i j : ℕ, ∃ T : Trial (Fin a) (Fin b) (Fin c) (Fin i) (Fin j),
      ∃ N : ℝ, T.AtDepth g X u N e

theorem Sampled.distance {g X : ℝ → ℝ} (S : Sampled g X) : Distance g X := by
  intro y hy
  by_contra! hz
  let e := (g 1-X 1-(g y-X y+(1-y)))/8
  have he : 0 < e := by unfold e; linarith only [hz]
  obtain ⟨_,_,_,_,_,T,_,h⟩ := S y hy e he
  have ha := T.approx h
  unfold e at ha
  linarith only [ha,hz]

theorem sampled_equality {f g X : ℝ → ℝ} {t : ℝ}
    (S : Steps t f X) (hz : g 0 = 0) (h : source t ≤ g 1) (A : Sampled g X) :
    Shape t f g X := equality S hz h A.distance

end PlanarPins
