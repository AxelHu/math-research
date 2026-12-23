import CutOverlaps.HistoryGuardWords

/-! Recover the full weighted selection at an actual common
length of original letters. No coding loss is hidden in tags. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

open DistinctPressure.Pressure

namespace Bundle
variable (X : Bundle q) (F : OpenFamily Ω q.map) {H : Finset (List A)}

theorem common [Fintype A] (len : ∀ w ∈ H, List.length w = n) :
    X.maps F H ⊆ level F (X.guard.length + n + X.guard.length + X.tag.length) := by
  intro a ha
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
  refine (mem_level F).mpr ⟨X.pack w,?_,rfl⟩
  simp only [pack,List.length_append,len _ hw]

theorem weight [Fintype A] {F : OpenFamily Ω q.map} (c : Core F K)
    (sub : H ⊆ X.W) (s : ℝ) :
    part (X.maps F H) (scale K) s = (H.card : ℝ) * ‖X.R‖^s := by
  unfold part
  calc
    _ = ∑ _a ∈ X.maps F H, ‖X.R‖^s := by
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
      rw [size c,X.packed (sub hw)]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,X.cardinal F sub]

theorem many (sub : H ⊆ X.W) (ne : H.Nonempty) (hs : 0 < s)
    (big : 2 ≤ (H.card : ℝ) * ‖X.R‖^s) : 1 < H.card := by
  obtain ⟨w,hw⟩ := ne
  have cap : ‖X.R‖^s ≤ 1 := by
    rw [←X.packed (sub hw)]
    exact Real.rpow_le_one (norm_nonneg _) (norm_le _ _) hs.le
  have high : (2:ℝ) ≤ H.card := big.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) cap)
  exact_mod_cast (show (1:ℝ) < H.card from lt_of_lt_of_le (by norm_num) high)

end Bundle

variable [Fintype A] [Nonempty A] {F : OpenFamily Ω q.map} {D : ℝ}

theorem Series.available (r : Series q s) (c : Core F K) (cut : Arithmetic) (hs : 0 < s)
    (z : List A) (tag : D = 2 → (lin q z).im ≠ 0) : Available F K D s := by
  intro N B
  obtain ⟨t,i,large,H,sub,ne,done,big⟩ := r.winner cut hs z N (max B 2)
  let X := r.bundle t z i
  have many := X.many sub ne hs ((le_max_right _ _).trans big)
  refine ⟨X.guard.length + r.n i + X.guard.length + X.tag.length,by omega,X.maps F H,
    X.common F (fun w hw => r.len i _ (sub hw)),
    X.chosen F sub many done (fun h => r.restored t i (tag h)),?_⟩
  rw [X.weight c sub]
  exact (le_max_left _ _).trans big

end CutOverlaps.History.Sets.Guard
