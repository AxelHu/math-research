import CutOverlaps.PlaceSelectBasic

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

/-- One polynomial loss parameter absorbs both fixed fractions and
linear losses, and addition composes two successive selections. -/
def loss (n d : ℕ) : ℝ := (2*((n:ℝ)+1))^d

theorem loss_nonneg (n d : ℕ) : 0 ≤ loss n d := by unfold loss; positivity

theorem loss_mono (n : ℕ) {d e : ℕ} (h : d ≤ e) : loss n d ≤ loss n e :=
  pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) h

theorem loss_const (n d : ℕ) : (d:ℝ) ≤ loss n d := by
  have h : (d:ℝ) < (2:ℝ)^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d))
  exact h.le.trans (pow_le_pow_left₀ (by norm_num)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]) _)

theorem loss_linear (n d : ℕ) : ((d*(n+1):ℕ):ℝ) ≤ loss n (d+1) := by
  push_cast
  simp only [loss,pow_succ]
  exact mul_le_mul (loss_const n d) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    (by positivity) (loss_nonneg _ _)

theorem loss_add (n d e : ℕ) : loss n (d+e) = loss n d * loss n e := pow_add _ _ _

variable {ι κ : Type}

/-- Choose one large weight fibre, allowing the initial conditions
to overlap. All points are charged to just one suitable fibre. -/
theorem weight_class (U : Finset ι) (K : Finset κ) (w : ι → ℝ)
    (g : ι → κ → Prop) (kn : K.Nonempty) (cover : ∀ i ∈ U, ∃ b ∈ K, g i b) :
    ∃ b ∈ K, ∃ E ⊆ U, (∀ i ∈ E, g i b) ∧
      (∑ i ∈ U, w i) ≤ (K.card:ℝ) * (∑ i ∈ E, w i) := by
  obtain ⟨b,hb⟩ := kn
  have h (i : ι) : ∃ j : κ, i ∈ U → j ∈ K ∧ g i j := by
    by_cases z : i ∈ U
    · obtain ⟨j,hj,p⟩ := cover i z
      exact ⟨j,fun _ => ⟨hj,p⟩⟩
    exact ⟨b,fun hi => (z hi).elim⟩
  choose f hf using h
  let F (j) := U.filter (fun i => f i = j)
  obtain ⟨j,hj,big⟩ := K.exists_max_image (fun j => ∑ i ∈ F j,w i) ⟨b,hb⟩
  refine ⟨j,hj,F j,Finset.filter_subset _ _,?_,?_⟩
  · intro i hi
    obtain ⟨hu,rfl⟩ := Finset.mem_filter.mp hi
    exact (hf _ hu).2
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => (hf i hi).1) w]
  exact (Finset.sum_le_sum big).trans_eq (by simp)

end CutOverlaps.PlaceSelect
