module

public import PriceAccess.Annihilator

/-! A contraction on doubled letters gives a bounded joint test. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Access

open OrderedPhases OrderedPhases.Power

variable {p : ℕ} [Fact p.Prime]
  {X D J : Type} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup D] [Module (ZMod p) D]
  [Fintype J] [Fintype D] [Fintype X]
  (L : X →ₗ[ZMod p] (J → D)) (μ : Law X) (f : X → Circle)
  (K : J → D → D → ℂ)

/-- Finite sum for the overlap with the unphased code. The input
distribution is uniform for the state application. -/
def overlap : ℂ :=
  ∑ x, (μ.mass x : ℂ) * f x * ∑ y, ∏ j, K j (L x j) (L y j)

def Columns (K : J → D → D → ℂ) : Prop :=
  ∀ j u, ∑ v, ‖K j u v‖ ≤ 1

variable [DecidableEq J]

def twist (z : Module.Dual (ZMod p) (J → D)) (j : J) (u : D) : ℂ :=
  ∑ v, ZMod.stdAddChar (z (Pi.single j v)) * K j u v

omit [Fintype J] in
theorem twist_le (hk : Columns K) (z : Module.Dual (ZMod p) (J → D)) (j : J) (u : D) :
    ‖twist K z j u‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,AddChar.norm_apply,one_mul] using hk j u

def boundedTest (hk : Columns K) (z : Module.Dual (ZMod p) (J → D)) (j : J) (u : D) :
    Ball := ⟨twist K z j u,twist_le K hk z j u⟩

theorem sum_overlap (hi : Function.Injective L) (hk : Columns K)
    [Fintype L.range.dualAnnihilator] :
    (Fintype.card L.range.dualAnnihilator : ℂ) * overlap L μ f K =
      ∑ z : L.range.dualAnnihilator,
        payoff (fun j x => L x j) μ f (boundedTest K hk z.val) := by
  unfold overlap payoff
  rw [Finset.mul_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,program L hi (fun y => ∏ j, K j (L x j) (y j)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => congrArg ((μ.mass x : ℂ) * f x * ·) ?_
  simp only [boundedTest,twist]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [factors,Finset.prod_mul_distrib]

theorem overlap_le (hi : Function.Injective L) (hk : Columns K) :
    ‖overlap L μ f K‖ ≤ value (fun j x => L x j) μ f := by
  classical
  have hd : Finite L.range.dualAnnihilator :=
    Finite.of_injective (fun z => ⇑(z : L.range.dualAnnihilator).val)
      (fun _ _ h => Subtype.ext (LinearMap.ext (congrFun h)))
  let _ := Fintype.ofFinite L.range.dualAnnihilator
  have hp : (0:ℝ) < Fintype.card L.range.dualAnnihilator := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← Complex.norm_natCast (Fintype.card _),← norm_mul,sum_overlap L μ f K hi hk]
  apply (norm_sum_le _ _).trans
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Complex.norm_natCast] using
    (Finset.sum_le_sum (s := Finset.univ) (fun z _ =>
      test_le (fun j x => L x j) μ f (boundedTest K hk (z : L.range.dualAnnihilator).val)))

end PhasePrices.Access
