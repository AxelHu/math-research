import CutOverlaps.HistorySimSource

/-! The real span of one nonzero vector and its non-real multiple
is the whole plane. This discharges every proper quotient test. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sim
open Components Dictionary Dictionary.Transfer
open Past.Quotient

theorem span {V : Submodule ℝ (Space (Fin 2))} {a z : ℂ}
    (na : a.im ≠ 0) (nz : z ≠ 0) (u : embed z ∈ V) (v : embed (a*z) ∈ V) :
    V = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := embed.surjective y
  let w := x / z
  let b := w.im / a.im
  let c := w.re - b*a.re
  have same : w = (c : ℂ) + (b : ℂ)*a := by
    have im : b*a.im = w.im := div_mul_cancel₀ _ na
    apply Complex.ext
    · simp [c]
    simp [im]
  have eq : x = c • z + b • (a*z) := by
    calc
      x = w*z := (div_mul_cancel₀ _ nz).symm
      _ = _ := by rw [same,add_mul,mul_assoc,Complex.real_smul,Complex.real_smul]
  rw [eq,map_add,map_smul,map_smul]
  exact V.add_mem (V.smul_mem _ u) (V.smul_mem _ v)

namespace Frame
variable {A : Type*} (q : Frame A)

theorem irreducible (nr : ¬q.real) {V : Plane (Fin 2)}
    (ne : V ≠ ⊥) (inv : invariant q.marker V) : V = ⊤ := by
  obtain ⟨i,ni⟩ := not_forall.mp nr
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨z,rfl⟩ := embed.surjective x
  have nz : z ≠ 0 := fun ez => nx (by rw [ez,map_zero])
  apply span ni nz hx
  rw [←q.act,(q.marker i).act_unitary]
  exact V.smul_mem _ (inv i _ hx)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem nonreal {U : Set ℂ} (family : RealMultipliers.OpenFamily U q.map)
    (nr : ¬q.real) (p : Process A) (hp : p.Positive) : SourceConclusion U q.map p 2 := by
  obtain ⟨D,hd,nn,cap,le,laws⟩ := q.dichotomy p hp
  refine q.from_exact family p hd nn (le_antisymm
    (le_min cap ((le_div_iff₀ (q.chi_pos p)).mpr le)) ?_)
  rcases cap.eq_or_lt with full | thin
  · exact (min_le_left _ _).trans_eq full.symm
  have eq := laws thin fun _ V ne proper inv => (proper (q.irreducible nr ne inv)).elim
  exact (min_le_right _ _).trans ((div_le_iff₀ (q.chi_pos p)).mpr eq.le)

end Frame
end CutOverlaps.History.Sim
