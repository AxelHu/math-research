module

public import OrderedTransfer.Mixture
public import OrderedGluing.Block

@[expose] public section

/-!
# From a single reference law to varying input laws

A bound at the reference law may be applied to all coordinates after
some input variables are frozen. The other players' tests still depend
only on their own strings.
-/

noncomputable section
namespace OrderedPhases.Power.Transfer

variable {I X J D : Type} [Fintype X] [Fintype J]
  (L : J → X → D) (ν : Law X) (θ : ℝ)

def OnLaw : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (q : I → X → Circle),
    joint L (fun _ : I => ν) q ≤ ∏ i, (value L ν (q i)) ^ θ

theorem rpow_product (s : Finset I) (v : I → ℝ) (h : ∀ i, 0 ≤ v i) :
    (∏ i ∈ s, v i) ^ θ = ∏ i ∈ s, v i ^ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Real.mul_rpow (h i)
      (Finset.prod_nonneg fun j _ => h j), ih]

theorem reference {η : ℝ} (hu : Uniform L η) (hν : ∀ x, η ≤ ν.mass x) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ OnLaw L ν t := by
  obtain ⟨t, ht, ht', h⟩ := hu
  refine ⟨t, ht, ht', ?_⟩
  intro I _ _ q
  have e := (h I (fun _ => ν) q (fun _ => hν)).2
  rwa [rpow_product t _ _ (fun _ => value_nonneg _ _ _)] at e

variable [Fintype I] [DecidableEq I] (q : I → X → Circle)

def fixPhase (c : I → Option X) (i : I) (x : X) := q i ((c i).getD x)

def fixTest (c : I → Option X) (f : J → (I → D) → Ball) (j : J) (z : I → D) :=
  f j fun i => ((c i).map (L j)).getD (z i)

omit [Fintype X] [Fintype J] [Fintype I] [DecidableEq I] in
theorem symbol (c : Option X) (x : X) (j : J) :
    L j (c.getD x) = (c.map (L j)).getD (L j x) := by cases c <;> rfl

theorem average_fixed (c : I → Option X) (f : J → (I → D) → Ball) :
    average (jointLaw (fun _ : I => ν)) (fun t =>
      average (jointLaw (fun _ : I => ν)) (fun u =>
        game L q f (fun i => select (c i) (t i) (u i)))) =
      payoff (jointReadouts L) (jointLaw (fun _ : I => ν))
        (jointPhase (fixPhase q c)) (fixTest L c f) := by
  simp only [select, average_const]
  have he (j : J) (t : I → X) :
      jointReadouts L j (fun i => (c i).getD (t i)) =
        fun i => ((c i).map (L j)).getD (L j (t i)) :=
    funext (fun i => symbol L _ _ _)
  simp only [average, game, he, jointPhase, payoff, fixPhase, fixTest, jointReadouts, mul_assoc]

theorem fixed_le (ht : 0 ≤ θ) (hu : OnLaw L ν θ) (c : I → Option X)
    (f : J → (I → D) → Ball) :
    ‖average (jointLaw (fun _ : I => ν)) (fun t =>
      average (jointLaw (fun _ : I => ν)) (fun u =>
        game L q f (fun i => select (c i) (t i) (u i))))‖ ≤
      ∏ i, branch ((value L ν (q i)) ^ θ) (c i) := by
  rw [average_fixed]
  refine (test_le _ _ _ _).trans ((hu I (fixPhase q c)).trans ?_)
  apply Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (value_nonneg _ _ _) θ)
  intro i _
  cases e : c i with
  | none =>
    have he : fixPhase q c i = q i := by funext x; simp [fixPhase, e]
    rw [he]
    exact le_rfl
  | some x =>
    exact Real.rpow_le_one (value_nonneg _ _ _) (value_le _ _ _) ht

theorem mixture_bound (ht : 0 ≤ θ) (hu : OnLaw L ν θ)
    (μ : I → Law X) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i x, a i * ν.mass x ≤ (μ i).mass x) :
    joint L μ q ≤ ∏ i, (1 - a i * (1 - (value L ν (q i)) ^ θ)) := by
  have : Nonempty (J → (I → D) → Ball) := ⟨fun _ _ => neutral⟩
  let κ := fun i => mixture (μ i) ν (a i) (ha i) (h i)
  let b := fun i => branch (X := X) ((value L ν (q i)) ^ θ)
  have hm (i : I) : Samples select ν (μ i) (κ i) := sample _ _ _ _ _
  have hv (i : I) : avg (κ i) (b i) = 1 - a i * (1 - (value L ν (q i)) ^ θ) :=
    mean_branch _ _ _ _ _ _
  apply ciSup_le
  intro f
  have hp : payoff (jointReadouts L) (jointLaw μ) (jointPhase q) f =
      average (jointLaw μ) (game L q f) := by
    simp only [payoff, average, game, mul_assoc]
  rw [hp, Samples.product hm (game L q f)]
  simp_rw [← hv]
  rw [← avg_prod κ b]
  exact (average_norm _ _).trans (avg_mono _ (fun c => fixed_le L ν θ q ht hu c f))

end OrderedPhases.Power.Transfer
