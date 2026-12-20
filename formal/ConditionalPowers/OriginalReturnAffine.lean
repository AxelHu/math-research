import ConditionalPowers.OriginalReturnNarrow

/-! A product of class returns, transported to the ambient space, gives
a globally analytic change of coordinates with globally analytic inverse.
We only require agreement of the clocks inside each class. -/

noncomputable section
open Set Real Function
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem block_injective {S : Base F} (w : Block S) : Injective (linear S w.letters) := by
  intro x y e
  have h := scaled S w.sync (x-y)
  rw [map_sub,e,sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (exp_pos _).ne'))

def equiv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (L : V →L[ℝ] V) (inj : Injective L) : V ≃L[ℝ] V :=
  (LinearEquiv.ofBijective L.toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj⟩).toContinuousLinearEquiv

structure Change (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  move : F ≃ₜ F
  forward : ∀ x, AnalyticAt ℝ move x
  backward : ∀ x, AnalyticAt ℝ move.symm x

def shift (L : F ≃L[ℝ] F) (v : F) : Change F where
  move := L.toHomeomorph.trans (Homeomorph.addLeft v)
  forward x := analyticAt_const.add (L.analyticAt x)
  backward x := (L.symm.analyticAt (-v+x)).comp (analyticAt_const.add analyticAt_id)

theorem shift_apply (L : F ≃L[ℝ] F) (v x : F) : (shift L v).move x = v + L x := rfl

end ConditionalPowers.OriginalReturnClass
