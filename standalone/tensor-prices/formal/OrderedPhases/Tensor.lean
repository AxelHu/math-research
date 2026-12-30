module

public import OrderedPhases.Value

@[expose] public section

/-!
# Joint value and product tests

At the joint level the test for a player is an arbitrary function
of the entire input string available to that player. Product tests
only supply a lower bound.
-/

noncomputable section

namespace OrderedPhases.Power

variable {X J D I : Type*} [Fintype X] [Fintype J] (L : J → X → D)

theorem attained [Finite D] (μ : Law X) (q : X → Circle) :
    ∃ f : J → D → Ball, ‖payoff L μ q f‖ = value L μ q := by
  have : CompactSpace Ball := by
    apply (isCompact_iff_compactSpace (s := {z : ℂ | ‖z‖ ≤ 1})).mp
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : ℂ) 1
  have : Nonempty (J → D → Ball) := ⟨fun _ _ => neutral⟩
  have h : Continuous (fun f => ‖payoff L μ q f‖) := by
    apply Continuous.norm
    apply continuous_finsetSum
    intro x _
    apply Continuous.mul continuous_const
    apply continuous_finsetProd
    intro j _
    exact continuous_subtypeVal.comp ((continuous_apply (L j x)).comp (continuous_apply j))
  obtain ⟨f,_,hf⟩ := IsCompact.exists_isMaxOn isCompact_univ Set.univ_nonempty h.continuousOn
  exact ⟨f,le_antisymm (test_le L μ q f) (ciSup_le (fun g => hf (Set.mem_univ g)))⟩

variable [Fintype I] [DecidableEq I] (μ : I → Law X) (q : I → X → Circle)

def jointLaw : Law (I → X) where
  mass x := ∏ i, (μ i).mass (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (μ i).nonneg _)
  total := by
    rw [← Fintype.prod_sum (fun i => (μ i).mass)]
    simp [Law.total]

def jointPhase (q : I → X → Circle) (x : I → X) : Circle := ∏ i, q i (x i)

def jointReadouts (L : J → X → D) (j : J) (x : I → X) (i : I) := L j (x i)

def joint := value (jointReadouts L) (jointLaw μ) (jointPhase q)

def productTest (f : I → J → D → Ball) (j : J) (z : I → D) : Ball :=
  ⟨∏ i, (f i j (z i)).val,by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => (f i j _).property)⟩

theorem product_payoff (f : I → J → D → Ball) :
    payoff (jointReadouts L) (jointLaw μ) (jointPhase q) (productTest f) =
      ∏ i, payoff L (μ i) (q i) (f i) := by
  unfold payoff
  rw [Fintype.prod_sum (fun i x => ((μ i).mass x : ℂ) * q i x * ∏ j, (f i j (L j x)).val)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,
    Finset.prod_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := J))]
  have he : ((jointPhase q x : Circle) : ℂ) = ∏ i, (q i (x i) : ℂ) :=
    map_prod Circle.coeHom (fun i => q i (x i)) _
  rw [he]
  simp only [jointLaw,Complex.ofReal_prod,productTest,jointReadouts]

theorem lower [Finite D] : ∏ i, value L (μ i) (q i) ≤ joint L μ q := by
  choose f hf using fun i => attained L (μ i) (q i)
  have h := test_le (jointReadouts L) (jointLaw μ) (jointPhase q) (productTest f)
  rw [product_payoff,norm_prod] at h
  simpa only [hf,joint] using h

theorem joint_le : joint L μ q ≤ 1 := value_le _ _ _

end OrderedPhases.Power
