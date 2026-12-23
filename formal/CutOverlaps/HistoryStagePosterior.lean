import CutOverlaps.HistoryStageTest

/-! The single-composition entropy estimate, for an arbitrary
finite sample space. The uniform index need only be independent
of the joint state and suffix. Extra report randomness is allowed. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Cylinder
open DistinctPressure Pressure Pressure.Interval PacketGain
open Phase (period period_pos)
local notation "seg" => Icc (0:ℝ) 1
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {l m b E H F s : ℕ}
    {B : Fin s → Piece G} {a : Piece G} {J T X V : Type}

open Dictionary Cells

theorem Window.posterior {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Finite X]
    (o : Window a B m b E H F)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (j : Ω → Fin s) (x : Ω → X) (A S : Ω → Piece G)
    (W : X → Piece G) (R : X → J) (P : Ω → V) {N : ℕ}
    (pos : 0 < s) (ge : m ≤ N) (fair : Route.Uniform μ j (fun u => (S u,x u)))
    (len : ∀ z, ((W z).join a).length ≤ b*m)
    (lab : stable a W R (E*m))
    (short : ∀ u, ((encoded (A u) a (B (j u)) (W (x u))).join (S u)).length ≤ H*N)
    (diam : ∀ v u, P v = P u →
      precise ((encoded (A v) a (B (j v)) (W (x v))).join (S v))
        ((encoded (A u) a (B (j u)) (W (x u))).join (S u)) (F*N)) :
    entropy μ univ (label (R ∘ x)) (label (fun u => (P u,S u,j u))) ≤
      Dictionary.price μ x / s + feeStamp m := by
  let tag := fun u => o.tag (j u) (W (x u))
  let cond := label (fun u => (P u,S u,j u))
  have cost : Dictionary.price μ tag ≤ feeStamp m := by
    refine (Route.choices μ tag).trans_eq ?_
    simp only [feeStamp,Stamp,Bin,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    ring
  refine (Route.tagged μ (label (R ∘ x)) cond (label tag)).trans (add_le_add ?_ cost)
  rw [le_div_iff₀' (Nat.cast_pos.mpr pos)]
  refine Route.posterior (e := fun _ k z z' => o.edge k (W z) (W z')) (R := fun _ => R)
    μ fair (fun _ _ _ _ => o.loop _ _) (fun _ => o.decoder W R len lab)
    ?_ (fun _ _ _ e => e.symm)
  intro u v h
  have eq : (P v,S v,j v) = (P u,S u,j u) := h.1
  obtain ⟨p',tail⟩ := Prod.mk.inj eq
  obtain ⟨s',j'⟩ := Prod.mk.inj tail
  have tags : o.tag (j v) (W (x v)) = o.tag (j u) (W (x u)) := h.2
  have obs := diam v u p'
  rw [j'] at tags
  rw [s',j'] at obs
  exact ⟨j',s',o.recover N ge _ _ _ _ _ _ (len _) (len _) (short _) obs tags⟩

end CutOverlaps.History.Cylinder
