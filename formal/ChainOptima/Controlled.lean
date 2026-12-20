import ChainOptima.Vanishing
import Mathlib.Data.Real.Archimedean

/-! Uniformly small tails over a family of configurations. Bounded
cardinality and finite total variation give independent sufficient
conditions. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α : Type*} {P : Set (Finset α)} {f g : α → ℝ}

structure Controlled (P : Set (Finset α)) (f : α → ℝ) : Prop where
  small : Vanishes f
  tail : ∀ b : ℝ, 0 < b → ∃ F : Finset α,
    ∀ T ∈ P, Disjoint T F → (∑ x ∈ T, |f x|) ≤ b

namespace Controlled

theorem zero : Controlled P (fun _ => 0) := by
  refine ⟨by simpa only [Vanishes,abs_zero] using (finite_upper_zero (α := α)),?_⟩
  exact fun _ hb => ⟨∅,fun _ _ _ => by simpa using hb.le⟩

theorem abs (hf : Controlled P f) : Controlled P (fun x => |f x|) := by
  constructor
  · simpa only [Vanishes,abs_abs] using hf.small
  simpa only [abs_abs] using hf.tail

theorem scale (hf : Controlled P f) (c : ℝ) : Controlled P (fun x => c * f x) := by
  by_cases h : c = 0
  · simpa only [h,zero_mul] using (zero (P := P))
  refine ⟨hf.small.scale c,?_⟩
  intro b hb
  have hc := abs_pos.mpr h
  obtain ⟨F,hF⟩ := hf.tail _ (div_pos hb hc)
  refine ⟨F,?_⟩
  intro T hT ht
  simp only [abs_mul,← Finset.mul_sum]
  exact (le_div_iff₀' hc).mp (hF T hT ht)

theorem add (hf : Controlled P f) (hg : Controlled P g) :
    Controlled P (fun x => f x + g x) := by
  refine ⟨(FiniteUpper.add hf.small hg.small).mono (fun _ => abs_add_le _ _),?_⟩
  intro b hb
  obtain ⟨F,hF⟩ := hf.tail _ (half_pos hb)
  obtain ⟨G,hG⟩ := hg.tail _ (half_pos hb)
  refine ⟨F ∪ G,?_⟩
  intro T hT ht
  calc
    ∑ x ∈ T, |f x + g x| ≤ ∑ x ∈ T, (|f x|+|g x|) :=
      Finset.sum_le_sum (fun _ _ => abs_add_le _ _)
    _ ≤ b := by
      rw [Finset.sum_add_distrib]
      exact (add_le_add (hF _ hT (ht.mono_right Finset.subset_union_left))
        (hG _ hT (ht.mono_right Finset.subset_union_right))).trans_eq (add_halves b)

theorem sub (hf : Controlled P f) (hg : Controlled P g) :
    Controlled P (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using hf.add (hg.scale (-1))

theorem of_height {n : ℕ} (hn : ∀ T ∈ P, T.card ≤ n) (hf : Vanishes f) : Controlled P f := by
  refine ⟨hf,?_⟩
  intro b hb
  have hp : 0 < (n:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  let H := hf _ (div_pos hb hp)
  refine ⟨H.toFinset,?_⟩
  intro T hT ht
  have hl (x) (hx : x ∈ T) : |f x| ≤ b/(n+1) := by
    apply le_of_not_gt
    exact fun h => Finset.disjoint_left.mp ht hx (H.mem_toFinset.mpr h.le)
  calc
    ∑ x ∈ T, |f x| ≤ ∑ _ ∈ T, b/(n+1) := Finset.sum_le_sum hl
    _ = (T.card:ℝ)*(b/(n+1)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((n:ℝ)+1)*(b/(n+1)) := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (hn _ hT)).trans (le_add_of_nonneg_right zero_le_one)) (div_pos hb hp).le
    _ = b := mul_div_cancel₀ _ hp.ne'

theorem of_total {C : ℝ} (hC : ∀ T : Finset α, (∑ x ∈ T, |f x|) ≤ C) :
    Controlled P f := by
  let R := Set.range fun T : Finset α => ∑ x ∈ T, |f x|
  have hR : BddAbove R := ⟨C,by rintro _ ⟨T,rfl⟩; exact hC T⟩
  have htail (b : ℝ) (hb : 0 < b) : ∃ F : Finset α,
      ∀ T, Disjoint T F → (∑ x ∈ T, |f x|) < b := by
    obtain ⟨_,⟨F,rfl⟩,hF⟩ := exists_lt_of_lt_csSup (s := R)
      (Set.range_nonempty _) (sub_lt_self _ hb)
    refine ⟨F,?_⟩
    intro T hT
    have hu : (∑ x ∈ T ∪ F, |f x|) ≤ sSup R := le_csSup hR ⟨_,rfl⟩
    rw [Finset.sum_union hT] at hu
    linarith only [hu,hF]
  constructor
  · intro b hb
    obtain ⟨F,hF⟩ := htail b hb
    refine F.finite_toSet.subset ?_
    intro x hx
    by_contra h
    have hh := hF {x} (Finset.disjoint_singleton_left.mpr h)
    rw [Finset.sum_singleton] at hh
    exact hh.not_ge hx
  intro b hb
  obtain ⟨F,hF⟩ := htail b hb
  exact ⟨F,fun T _ h => (hF T h).le⟩

end Controlled
end ChainOptima
