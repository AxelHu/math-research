import CutOverlaps.HistoryGuardLinear

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
open DistinctPressure.Pressure

namespace Balance
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {F : OpenFamily Ω q.map} {s : ℝ}
    {u v w : List A} {m n j : ℕ} {W : Finset (List A)}

/-- A family of distinct maps of a single anagram type. The type
word is a convenient parameter and need not itself be selected. -/
structure Pool (F : OpenFamily Ω q.map) (W : Finset (List A)) (w : List A) : Prop where
  live : W.Nonempty
  inj : InjOn (read F) ↑W
  same : ∀ u ∈ W, u.Perm w

def height (q : Sim.Frame A) (s : ℝ) (W : Finset (List A)) (w : List A) : ℝ :=
  Real.log (W.card:ℝ) + Real.log ‖lin q w‖ * s

theorem Pool.pos (h : Pool F W w) : 0 < (W.card:ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr h.live)

theorem lin_eq (q : Sim.Frame A) (e : u.Perm w) : lin q u = lin q w :=
  (e.map q.a).prod_eq

theorem Pool.shift_inj (h : Pool F W w) : InjOn (shift q) ↑W := by
  intro x hx y hy e
  exact h.inj hx hy ((read_eq F x y).mpr
    ⟨lin_eq q ((h.same _ hx).trans (h.same _ hy).symm),e⟩)

theorem Pool.log_mass (h : Pool F W w) (s : ℝ) :
    Real.log ((W.card:ℝ) * ‖lin q w‖^s) = height q s W w := by
  rw [Real.log_mul h.pos.ne' (Real.rpow_pos_of_pos (norm_pos q w) s).ne',
    Real.log_rpow (norm_pos q w),height,mul_comm]

theorem representatives (F : OpenFamily Ω q.map) {U : Finset (Function.End Ω)}
    (p : List A → Prop) (h : ∀ x ∈ U, ∃ w, p w ∧ read F w = x) :
    ∃ W : Finset (List A), (∀ w ∈ W, p w) ∧ InjOn (read F) ↑W ∧ W.image (read F) = U := by
  choose! r c g using h
  refine ⟨U.image r,?_,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact c _ hx
  · intro w hw u hu e
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact congrArg r ((g _ hx).symm.trans (e.trans (g _ hy)))
  ext x
  rw [Finset.image_image]
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa only [Function.comp_apply,g _ hy] using hy
  exact fun hx => Finset.mem_image.mpr ⟨x,hx,g _ hx⟩

end Balance

end CutOverlaps.History.Sets.Guard
