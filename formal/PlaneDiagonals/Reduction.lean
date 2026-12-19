import PlaneDiagonals.Freeze
import PlaneDiagonals.Leaves
import LineArrangementCutoff.Support

/-! A frozen clique of size h reduces the problem from D to D − 2h. -/
open Finset LineArrangementCutoff

namespace PlaneDiagonals

variable {ι : Type*} [DecidableEq ι] {H : Finset ι}
variable {D s : ℕ} {a : ι → ℕ} {P : Graph ι → Prop} {z : Graph ι}

theorem Best.reduce (Z : Best P H z) (R : Rules D a P) (hd : D = 2 * H.card + s)
    (hs : s ≤ 3) : Rules s (shifted a H z) (fiber P H z) := by
  refine ⟨⟨induced H z, z, ⟨Z.mem, fun _ _ => rfl⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨g, F, rfl⟩ i h
    exact R.loopless F.mem i.val (mem_induced.mp h)
  · rintro x ⟨g, F, rfl⟩ i j h
    exact mem_induced.mpr (R.symm F.mem _ _ (mem_induced.mp h))
  · rintro x ⟨g, F, rfl⟩ i
    exact F.lower Z R hd i
  · rintro x ⟨g, F, rfl⟩ i hi
    have h : (s : ℤ) ≤ degree (shifted a H z) (induced H g) i := by
      by_contra! h
      exact (ne_of_gt hi) (F.low Z R hd i h).1
    unfold degree at h
    omega
  · rintro x i j ⟨g, F, rfl⟩ _ hij hn A hA
    obtain ⟨y, v, hy, ex⟩ := F.move Z R hd hij hn (by omega)
    refine ⟨_, v, ⟨y, hy, rfl⟩, ?_, ex⟩
    intro hv
    have hpos := card_pos.mpr ⟨v, mem_inter.mpr ⟨ex.remove, hv⟩⟩
    have := F.lower Z R hd i
    omega

variable [Fintype ι] {S : ℤ}

theorem card_outside (H : Finset ι) :
    Fintype.card (Outside H) + H.card = Fintype.card ι := by
  have he : (univ.filter fun j => j ∉ H) = univ \ H := by ext; simp
  unfold Outside
  rw [Fintype.card_subtype, he, card_sdiff_of_subset (subset_univ H), card_univ]
  have := card_le_card (subset_univ H)
  rw [card_univ] at this
  omega

theorem Best.total (Z : Best P H z) (R : Rules D a P) (T : Total a P S)
    (C : Clique a P H) (hd : D = 2 * H.card + s)
    (hs : balance D (Fintype.card ι) S H.card = s) :
    Total (shifted a H z) (fiber P H z) (s * (Fintype.card (Outside H) : ℤ) - s) := by
  rintro x ⟨g, F, rfl⟩
  have he := (balance_eq R T C F.mem (F.best Z).full).trans hs
  have hf : ∀ i, i ∈ univ \ H ↔ i ∉ H := by simp
  have ht : ∑ i : Outside H, ((s : ℤ) - degree (shifted a H z) (induced H g) i) = s := by
    calc
      _ = ∑ i : Outside H, ((D : ℤ) - degree a g i.val - (g i.val ∩ H).card) := by
        apply sum_congr rfl
        intro i _
        rw [F.degree_shift Z R, hd]
        push_cast
        ring
      _ = s := by rwa [sum_subtype _ hf] at he
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ] at ht
  rw [mul_comm (s : ℤ)]
  linarith only [ht]

theorem Rules.three (R : Rules 3 a P)
    (T : Total a P (3 * (Fintype.card ι : ℤ) - 3)) :
    Family a P := by
  refine ⟨R.nonempty, ?_, ?_⟩
  · intro g hg
    refine ⟨R.loopless hg, R.symm hg, ?_, R.positive hg, T hg⟩
    intro i
    have := R.lower hg i
    omega
  · intro g i j hg hi hij hn
    rw [mem_lows] at hi
    have ha : a i = 0 := by have := R.positive hg i; omega
    obtain ⟨y, v, hy, _, ex⟩ := R.move hg ha hij hn ∅ (by simp [hi])
    exact ⟨y, v, hy, ex⟩

end PlaneDiagonals
