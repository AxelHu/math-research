import ConditionalPowers.OriginalReturnAffine

/-! A tuple of resonance classes specified by raw finite similarities.
Within one class, different original arms may have different alphabets.
Only a fixed linear identification is used to reach the ambient space. -/

noncomputable section
open Set Real
namespace ConditionalPowers.OriginalReturnProducts
open OriginalSourceFamilies OriginalBareSource OriginalReturnClass OriginalReturnWords
open ResonantClocks.Resonance

structure Sources (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  I : Type
  [finiteI : Fintype I]
  [decI : DecidableEq I]
  E : I → Type
  [normE : ∀ i, NormedAddCommGroup (E i)]
  [spaceE : ∀ i, NormedSpace ℝ (E i)]
  original : ∀ i, Bare (E i)
  [arms : ∀ i, Nonempty (original i).base.J]
  classwise : ∀ i a b, Comm (original i).base.d a b
  e : (∀ i, Space (original i).base) ≃L[ℝ] F

attribute [instance] Sources.finiteI Sources.decI Sources.normE Sources.spaceE Sources.arms

namespace Sources
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Sources F)

abbrev arm (i : S.I) := (S.original i).base
abbrev Product := ∀ i, Space (S.arm i)
abbrev Tuple := ∀ i, Block (S.arm i)

def X : Set F := S.e '' {x : S.Product | ∀ i, x i ∈ carrier (S.arm i)}

structure Labels where
  Q : S.I → Type
  [group : ∀ i, Group (Q i)]
  [finite : ∀ i, Finite (Q i)]
  read : ∀ i, Label (S.arm i).d (Q i)

attribute [instance] Labels.group Labels.finite

def unrestricted : S.Labels where
  Q _ := Unit
  read i := trivialLabel (S.arm i).d Unit

def joint (w : S.Tuple) : S.Product →L[ℝ] S.Product :=
  ContinuousLinearMap.pi fun i =>
    (linear (S.arm i) (w i).letters).comp (ContinuousLinearMap.proj i)

theorem injective (w : S.Tuple) : Function.Injective (S.joint w) := by
  intro x y e
  funext i
  exact block_injective (w i) (congrFun e i)

def action (w : S.Tuple) : Change F :=
  shift ((S.e.symm.trans (equiv (S.joint w) (S.injective w))).trans S.e)
    (S.e (fun i => translation (S.arm i) (w i).letters))

theorem action_eval (w : S.Tuple) (x : S.Product) :
    (S.action w).move (S.e x) =
      S.e (fun i => applyWord (S.arm i) (w i).letters (x i)) := by
  change S.e _ + S.e (S.joint w (S.e.symm (S.e x))) = _
  rw [S.e.symm_apply_apply,←map_add]
  rfl

theorem action_stable (w : S.Tuple) : MapsTo (S.action w).move S.X S.X := by
  rintro _ ⟨x,hx,rfl⟩
  rw [action_eval]
  exact ⟨_,fun i => stable _ _ (hx i),rfl⟩

def Fits (χ : S.Labels) (O : Set F) (w : S.Tuple) : Prop :=
  (∀ i, (χ.read i).read (w i).letters = 1) ∧ MapsTo (S.action w).move S.X O

theorem place (χ : S.Labels) {O : Set F} (ou : IsOpen O) (hit : (S.X ∩ O).Nonempty) :
    ∃ w : S.Tuple, S.Fits χ O w := by
  obtain ⟨_,⟨x,hx,rfl⟩,ho⟩ := hit
  obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp (ou.preimage S.e.continuous) x ho
  choose w hw hn using fun i => arbitrarily_small (S.arm i)
    (S.classwise i) (χ.read i) (hx i) (half_pos hε)
  refine ⟨w,hw,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [action_eval]
  apply ball
  rw [Metric.mem_ball,dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr
  intro i
  exact (dist_eq_norm _ _).symm.trans_le (hn i _ (hy i)).le

end Sources
end ConditionalPowers.OriginalReturnProducts
