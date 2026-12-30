module

public import PhaseNorms.Dual
public import NormWires

/-! Optimal prices for a submonoid whose rank-one projections are local averages. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

variable {M : Submonoid T} {L : M → T → ℝ}

/-- In the tensor application L u x is the best absolute overlap with u after
    an allowed operation. Averaging the maximizing output over a local symmetry
    group realizes the finite ticket. No conclusion about arbitrary tensors
    having such symmetry is included in this definition. -/
structure ProjectionData (S : Model T) (M : Submonoid T) (L : M → T → ℝ)
    : Prop extends AtomSupport S M L where
  symm (u v : M) : L u v = L v u
  pos (u v : M) : 0 < L u v
  project (u v : M) : Ticket S v u (1 / L u v)

theorem Ticket.bound_support {x y : T} {a : ℝ} (t : Ticket S x y a)
    (h : AtomSupport S M L) (u : M) : L u y ≤ a * L u x := by
  induction t with
  | id => rw [one_mul]
  | step e _ ih => exact (h.mono u e).trans ih
  | scale r _ ih =>
    rw [h.scale, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (exp_pos _).le
  | unscale r _ ih =>
    rw [h.scale] at ih
    rw [mul_assoc, exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _), mul_comm]
    exact ih
  | sum e _ _ ih ik =>
    rw [add_mul]
    exact (h.tri u e).trans (add_le_add ih ik)

namespace ProjectionData

variable (h : ProjectionData S M L) (hs : Realizable S)
include h hs

theorem single (u v : M) : singleCost S u v = - log (L u v) := by
  have hb := singleCost_isGLB hs.expand hs.exists_slice (u : T) (v : T)
  have eq : exp (singleCost S u v) = 1 / L v u := by
    apply le_antisymm (hb.1 (h.project v u))
    apply hb.2
    intro a ha
    have hh := Ticket.bound_support ha h.toAtomSupport v
    rw [h.self] at hh
    exact (div_le_iff₀ (h.pos v u)).mpr hh
  simpa only [log_exp, one_div, log_inv, h.symm v u]
    using congrArg log eq

theorem symm_rate (u v : M) : logRate S u v = logRate S v u := by
  apply tendsto_nhds_unique (hs.limit u v)
  refine (hs.limit v u).congr (fun n => ?_)
  change singleCost S ↑(v ^ n) ↑(u ^ n) / n = singleCost S ↑(u ^ n) ↑(v ^ n) / n
  rw [h.single hs (v^n), h.single hs (u^n), h.symm (v^n)]

theorem restrict {f : T → ℝ} (hf : Price S f) :
    NormWires.Admissible (fun x y : M => logRate S x y) (fun x : M => f x) where
  mul x y := hf.mul x y
  lip x y := by
    rw [abs_sub_le_iff]
    exact ⟨(hs.price_le hf y x).trans_eq (h.symm_rate hs y x), hs.price_le hf x y⟩

theorem extend {w : M → ℝ}
    (hw : NormWires.Admissible (fun x y : M => logRate S x y) w) :
    ∃ f, Price S f ∧ Agrees M w f := by
  have comp : AtomComparison w L := by
    apply AtomComparison.of_gap (α := fun u v : M => L u v)
      (d := fun u v : M => logRate S u v) (fun _ _ => le_rfl)
    · intro u v
      exact (hs.cost.le_initial u v).trans_eq (h.single hs u v)
    · intro u v
      exact (le_abs_self _).trans (hw.lip u v)
  have a : AdditivePrice w := hw.mul
  obtain ⟨g,hg,he⟩ := exists_gauge_of_expansion a hs.expand h.toAtomSupport comp
  obtain ⟨f, -, hf, hf'⟩ := hg.extends_price a he
  exact ⟨f,hf,hf'⟩

end ProjectionData

end PhasePrices
