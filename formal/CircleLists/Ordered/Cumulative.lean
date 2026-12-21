import CircleLists.Ordered.SquareSum

/-! Group the list by an arbitrary scale map, including ties, empty groups and empty lists. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z I : Type*} [Fintype Z] [Fintype I]

namespace Scales

variable (d : I → ℕ) (G : I → Matrix Z Z ℂ)

def block (k : ℕ) := ∑ i ∈ univ.filter (fun i => d i = k), G i * G i
def before (k : ℕ) := ∑ i ∈ univ.filter (fun i => d i < k), G i * G i

theorem no_scales : before d G 0 = 0 := by simp [before]

theorem all_scales {n : ℕ} (h : ∀ i, d i < n) : before d G n = squares G := by
  rw [before,filter_eq_self.mpr (fun i _ => h i)]
  rfl

theorem add_scale (k : ℕ) :
    before d G (k+1) = before d G k + block d G k := by
  unfold before block
  rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | simp

variable {G}

theorem before_psd (h : ∀ i, (G i).IsHermitian) (k : ℕ) : (before d G k).PosSemidef :=
  posSemidef_sum _ (fun i _ => squared_psd (h i))

variable [DecidableEq Z]

def stage (G : I → Matrix Z Z ℂ) (k : ℕ) := resolvent (before d G k)

theorem initial (G : I → Matrix Z Z ℂ) : stage d G 0 = 1 := by
  rw [stage,no_scales]
  simpa using (Resolvent.left (PosSemidef.zero : (0 : Matrix Z Z ℂ).PosSemidef))

theorem stage_pos (h : ∀ i, (G i).IsHermitian) (k : ℕ) : (stage d G k).PosDef :=
  Resolvent.inverse_pos (before_psd d h k)

theorem stage_contract (h : ∀ i, (G i).IsHermitian) (k : ℕ) : stage d G k ≤ 1 :=
  Resolvent.contraction (before_psd d h k)

theorem stage_step (h : ∀ i, (G i).IsHermitian) (k : ℕ) :
    stage d G k - stage d G (k+1) =
      ∑ i ∈ univ.filter (fun i => d i = k),
        stage d G (k+1) * (G i * G i) * stage d G k := by
  have he := Resolvent.difference (before_psd d h (k+1)) (before_psd d h k)
  rw [show before d G (k+1) - before d G k = block d G k by
      rw [add_scale,add_sub_cancel_left],block,Matrix.mul_sum,Matrix.sum_mul] at he
  exact he

end Scales

end CircleLists.Ordered
