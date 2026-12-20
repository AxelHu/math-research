import RareLevels

/-!
Independent statements for preprint 230. The first displays the
assignment and objective for an arbitrary finite three-column input,
with the first-only rows compressed into a single contribution.
The binary output uses A,B for exclusive contributions and U,V for
the common one. The second checks a concrete finite separation.
The remaining examples state two analytic steps separately.
-/

noncomputable section
open RareLevels RareLevels.Two Filter Topology

example {I : Type*} [Fintype I] {p q l ε w v : ℝ} (hpq : p.HolderConjugate q)
    (hl : 0 < l) (hε : 0 < ε) (hw : 0 < w) (hv : 0 < v) (hwv : w+v = 1)
    (R : Rows I) (hH : 0 < R.H) (hG : 0 < R.G) (hmain : 0 ≤ R.main)
    (hh : ∀ i, 0 < R.h i) (hL : ∀ i, 0 ≤ R.l i) (hR : ∀ i, 0 ≤ R.r i)
    (hM : ∀ i, 0 ≤ R.m i)
    (hc : ∀ (x : Bool → Option I → Bool) (z : Option I → Option Bool),
      (R.main + ∑ i, R.first i * ((if x true i then 0 else R.l i) +
        (if x false i then 0 else R.r i) + (if z i = none then R.m i else 0)))^q +
      ∑ j : Bool, (∑ i, (if j then R.H else R.G) *
        ((if x j i then (if j then R.l i else R.r i) else 0) +
          (if z i = some j then R.m i else 0)))^q ≤ 1) :
    ∃ A B U V : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < U ∧ 0 < V ∧
      (A+U)^q+B^q=1 ∧ A^q+(B+V)^q=1 ∧
      (l^(1/p)*R.main + ∑ i, (R.l i * (l*R.first i ^ p + ε*w*R.H^p)^(1/p) +
        R.r i * (l*R.first i ^ p + ε*v*R.G^p)^(1/p) +
        R.m i * (l*R.first i ^ p + (ε*w*R.H^p + ε*v*R.G^p))^(1/p)))^p ≤
      (l^(1/p) + (1/p)*l^(1/p-1)*q^(p-1)*(Fintype.card I)*ε)^p +
        ε * (w^(1/p)*A + v^(1/p)*B +
          ((w^(1/p)*U)^p+(v^(1/p)*V)^p)^(1/p))^p := by
  have h : R.Valid := ⟨hH,hG,hmain,hh,hL,hR,hM⟩
  obtain ⟨A,B,U,V,f,h₁,h₂,h₃⟩ := Rows.finite_correction hpq h hc hl hε hw hv hwv
  refine ⟨A,B,U,V,f.left,f.right,f.first,f.second,h₁,h₂,?_⟩
  simpa only [Rows.objective,TwoIndicators.mixture,TwoIndicators.gauge,one_div] using h₃

open RareLevels.Sample in
example : IsGreatest (Set.range assignedCost) (1638429/1638400) ∧
    2*(sSup binaryRatios-1) < rootValue^2/(1638429/1638400)-1 := beats_two

example {u a b : ℝ} (hu : 0 < u) (hu' : u < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    u*(a*(1+a)^(u-1)+b*(1+b)^(u-1)) ≤ (1+(a+b))^u-1 :=
  common_row hu hu' ha hb

example {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Fintype I] [Nonempty I]
    {L : E →ₗ[ℝ] F} {T : I → E →ₗ[ℝ] ℝ} {v : ℕ → E} {z : F}
    (h : Tendsto (fun n => L (v n)) atTop (𝓝 z))
    (ht : ∀ i, Tendsto (fun n => T i (v n)) atTop atTop) :
    ∃ a b : E, L a = z ∧ L b = 0 ∧ ∑ i, T i a = 0 ∧ ∑ i, T i b = 1 ∧
      ∀ i, 0 < T i b := extract_scales h ht
