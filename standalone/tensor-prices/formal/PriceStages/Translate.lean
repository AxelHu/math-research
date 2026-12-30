module

public import PriceStages.Shift

/-! Changing the base point preserves every minimum in the profile. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Stages

open PhasePrices.Polar PhasePrices.Fiber PhasePrices.Spectrum PhasePrices.Attain Finset
open scoped Classical

variable {p a m n b r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → V →ₗ[K] K}
variable {f : (Fin m → V) → UnitAddCircle} {h : ℕ → ℕ}
local notation "U" => Fiber.readings L m

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {J : ι → G →+ H} {u : G → UnitAddCircle}


theorem dd_shift (t : G) (u : G → UnitAddCircle) (b : ℕ) :
    dd b (shift t u) = dd b u + fun v => dd (b+1) u (Fin.cons t v) := by
  funext v
  rw [Pi.add_apply,dd,dd,dd,shift_eval,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  conv => rhs; rhs; rw [step,sub_mul,one_mul,map_sub]
  abel

omit [Nonempty ι] in
theorem joint_shift (t : G) (hb : 0 < b)
    (hu : AtMost (fun i => axes b (J i)) (dd b u) n) :
    AtMost (fun i => axes b (J i)) (dd b (shift t u)) n := by
  rw [dd_shift]
  have hv := hu.add (plug t (joint_mono hb (Nat.le_succ b) hu))
  simpa only [max_self] using hv

theorem profile_shift (t : G) (hu : Profile J u h) : Profile J (shift t u) h := by
  intro j hj
  have ht := joint_shift t hj (hu j hj).1
  refine ⟨ht,fun e => zero_iff (e ▸ ht),?_⟩
  intro n g hg hd
  have hr := joint_shift (J:=J) (u:=shift t u) (n:=n) (-t) hj ⟨g,hg,hd⟩
  have he : shift (-t) (shift t u) = u := by
    funext x
    simp [shift]
  rw [he] at hr
  exact (hu _ hj).minimal hr

end PhasePrices.Stages
