import CutOverlaps.GroupGainReading

/-! A scalar derivative experiment in an arbitrary real or complex
realization. Labels, disintegration and the finite-group law are
the same as for the segment. -/

noncomputable section
open MeasureTheory Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Curve
open Components Angles Phase Dictionary Cells Geometric GroupGain

universe u
variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {E : Set 𝕜}
    {U : Type u} [MeasurableSpace U] [MeasurableSingletonClass U] [Fintype U]
    [Nonempty U] {f : U → 𝕜 → 𝕜} {l : ℕ}

def Hypothesis (r : Realized f E Unit) (p : Process U) (W : Bool → Word U l) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∃ D : ℕ, ∀ᶠ L : ℕ in atTop,
      ∃ b : ℕ, b ≤ D*L ∧ ∃ Z : (Word U b × Word U b) → Bool → Word U b → ℝ,
          (∀ a, Increment (marginal p b) L δ c (fun x => Z a false x - Z a true x)) ∧
          (∀ y (u v : Groups U b n), u.1 = v.1 →
            dist (TestGeometry.product f (spell W n u) (r.observation.point y))
              (TestGeometry.product f (spell W n v) (r.observation.point y)) ≤ period L) ∧
          (∀ y, ∃ shift : (Fin n → Mark U b) → ℝ, ∀ w : Groups U b n,
            |(modulus 𝕜).vector r.observation y (spell W n w) () -
              (GroupGain.selected Z n w + shift w.1)| ≤ period L)

section
variable (r : Realized f E Unit) (p : Process U) {b n L : ℕ} (W : Bool → Word U l)

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem together (ne : W false ≠ W true)
    (near : ∀ y (u v : Groups U b n), u.1 = v.1 →
      dist (TestGeometry.product f (spell W n u) (r.observation.point y))
        (TestGeometry.product f (spell W n v) (r.observation.point y)) ≤ period L) :
    Together r.observation (marks W b n) (retained W b n) L := by
  rintro y _ ⟨v,rfl⟩ _ ⟨u,rfl⟩ h
  exact near y u v ((marks_iff W ne u v).mp h)

theorem observed (hp : p.Positive) (ne : W false ≠ W true)
    (Z : (Word U b × Word U b) → Bool → Word U b → ℝ) (y : Path U)
    (t : (Fin n → Mark U b) → ℝ)
    (bound : ∀ w : Groups U b n, |(modulus 𝕜).vector r.observation y (spell W n w) () -
      (GroupGain.selected Z n w + t w.1)| ≤ period L) :
    entropy (trials p W b n) univ (level Z n L) (label Prod.fst) ≤
      entropy (ProbabilityTheory.cond (onWords p _ (cuts b l n)) (retained W b n)) univ
        ((modulus 𝕜).cells r.observation L y) (marks W b n) + loss 7 := by
  haveI := selector_prob p W hp
  have mp := (screen p W hp ne b n).2
  refine transport (C := 1) (L := L) mp ((modulus 𝕜).cells r.observation L y) (marks W b n)
    (label Prod.fst) ?_ (GroupGain.selected Z n) (fun u => (modulus 𝕜).vector r.observation y u ())
    ?_ (fun w => t w.1) ?_ ?_
  · exact fun v u h => (marks_iff W ne u v).mpr h
  · intro u v h
    have eq : (fun i => digit L 0 ((modulus 𝕜).vector r.observation y v i)) =
        (fun i => digit L 0 ((modulus 𝕜).vector r.observation y u i)) := h
    exact Phase.close (congrFun eq ())
  · exact fun z w e => congrArg t (show w.1 = z.1 from e)
  · simpa only [Nat.cast_one,one_mul] using bound

end

private theorem width_bound {b D L : ℕ} (l n : ℕ) (bound : b ≤ D*L) (large : 1 ≤ L) :
    span (GroupGain.width b l) n ≤ n*(3*D+l)*L := by
  rw [span_eq,mul_assoc,add_mul,mul_assoc]
  unfold GroupGain.width
  exact Nat.mul_le_mul_left _ (by have := Nat.le_mul_of_pos_right l large; omega)

private theorem absorb {L : ℕ} {ε a d : ℝ}
    (h : (1-3*(ε/4))*L ≤ a) (t : a ≤ d + loss 7) (m : loss 7 ≤ (ε/4)*L) :
    ((Fintype.card Unit:ℝ)-ε)*L ≤ d := by
  rw [Fintype.card_unit,Nat.cast_one]
  linarith only [h,t,m]

theorem grouped_angles (r : Realized f E Unit) (p : Process U) (hp : p.Positive)
    (W : Bool → Word U l) (ne : W false ≠ W true) (h : Hypothesis r p W) :
    FiniteAngles p r.observation (modulus 𝕜) := by
  intro ε he
  have hd : 0 < ε/4 := by positivity
  obtain ⟨c,hc,groups⟩ := h (ε/4) hd
  haveI := selector_prob p W hp
  obtain ⟨n,hn,enough⟩ := independent_biased.{u,u} (selectorLaw p W)
    (selector_pos p W hp) hd hc
  obtain ⟨D,blocks⟩ := groups n hn
  have positive : 0 < ((kept p W)^n).toReal :=
    ENNReal.toReal_pos (pow_ne_zero _ (kept_pos p W hp).ne')
      (ENNReal.pow_ne_top (kept_ne_top p W))
  refine ⟨_,positive,n*(3*D+l),4*n,?_⟩
  have later : ∀ᶠ L : ℕ in atTop, loss 7 ≤ (ε/4)*L := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (loss 7/(ε/4)))] with L hl
    exact (div_le_iff₀' hd).mp hl
  filter_upwards [enough,blocks,later,eventually_ge_atTop 1] with L boost data margin large
  obtain ⟨b,bound,Z,inc,near,accurate⟩ := data
  have e := boost ((marginal p b).prod (marginal p b)) (marginal p b) Z inc
  refine ⟨⟨span (GroupGain.width b l) n,width_bound l n bound large,cuts b l n,retained W b n,
    ?_,marks W b n,together r W ne near,?_⟩⟩
  · rw [measureReal_def,(screen p W hp ne b n).1]
  · intro y
    obtain ⟨t,good⟩ := accurate y
    exact absorb e (observed r p W hp ne Z y t good) margin

end CutOverlaps.Curve
