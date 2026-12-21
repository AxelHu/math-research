import CutOverlaps.PacketCoarse

/-! Enough total variance lets us keep a subcollection with trace in
[1,2]. Thinning preserves every raw atom and changes only its value. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer
variable {K : Type*} [Fintype K] {m M : ℕ}
variable (p : Fin m → Law (Space K))

def thin (S : Finset (Fin m)) (i : Fin m) :=
  Kernel.push (p i) (fun x => if i ∈ S then x else 0)

def amount (i : Fin m) := ∑ a, (p i).weight a * ‖(p i).value a‖^2

theorem thin_value (S : Finset (Fin m)) (x : Samples p) :
    aggregate (thin p S) x = ∑ i ∈ S, (p i).value (x i) := by
  change (∑ i, if i ∈ S then (p i).value (x i) else 0) = _
  rw [←sum_filter]
  simp

theorem thin_energy (S : Finset (Fin m)) : energy (thin p S) = ∑ i ∈ S, amount p i := by
  have h (i : Fin m) : amount (thin p S) i = if i ∈ S then amount p i else 0 := by
    by_cases e : i ∈ S
    · rw [if_pos e]
      exact sum_congr rfl fun a _ => by
        change (p i).weight a * ‖if i ∈ S then (p i).value a else (0:Space K)‖^2 = _
        rw [if_pos e]
    simp [amount,thin,Kernel.push,Law.weight,e]
  change ∑ i, amount (thin p S) i = _
  simp_rw [h]
  rw [←sum_filter]
  simp

variable {p}

theorem thin_zeroMean (S : Finset (Fin m)) (h : zeroMean p) : zeroMean (thin p S) := by
  intro i
  by_cases e : i ∈ S
  · simpa [thin,Kernel.push,Law.weight,e] using h i
  simp [thin,Kernel.push,e]

theorem thin_short (S : Finset (Fin m)) (h : short p M) : short (thin p S) M := by
  intro i a
  by_cases e : i ∈ S
  · simpa [thin,Kernel.push,e] using h i a
  simp [thin,Kernel.push,e]

theorem bounded_amount [Nonempty K] (hm : 0 < M) (h : short p M) (i : Fin m) :
    amount p i ≤ 1 := by
  have hd : 1 ≤ extent K := by
    have hc : (1:ℝ) ≤ Fintype.card K := by
      exact_mod_cast (Fintype.card_pos (α := K))
    exact Real.one_le_sqrt.mpr hc
  have hn : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hl : 1 ≤ 2 * (extent K * M) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le hd hn)
  refine le_trans ?_ (p i).one.le
  refine sum_le_sum fun a _ => ?_
  have b : ‖(p i).value a‖ ≤ 1 :=
    (le_mul_of_one_le_left (norm_nonneg _) hl).trans (h i a)
  exact mul_le_of_le_one_right ((p i).positive _).le (pow_le_one₀ (norm_nonneg _) b)

theorem selection [Nonempty K] (hm : 0 < M) (hs : short p M) (he : 1 ≤ energy p) :
    ∃ S, 1 ≤ energy (thin p S) ∧ energy (thin p S) ≤ 2 := by
  let A := (univ : Finset (Finset (Fin m))).filter fun S => 1 ≤ ∑ i ∈ S, amount p i
  have ha : univ ∈ A := mem_filter.mpr ⟨mem_univ _,he⟩
  obtain ⟨S,hS,low⟩ := exists_min_image A card ⟨_,ha⟩
  have h := (mem_filter.mp hS).2
  refine ⟨S,?_⟩
  rw [thin_energy]
  refine ⟨h,?_⟩
  have live : S.Nonempty := nonempty_iff_ne_empty.mpr fun e => by norm_num [e] at h
  obtain ⟨i,hi⟩ := live
  have b : ∑ j ∈ S.erase i, amount p j < 1 := by
    by_contra! le
    exact (not_le.mpr (card_erase_lt_of_mem hi))
      (low (S.erase i) (mem_filter.mpr ⟨mem_univ _,le⟩))
  rw [←add_sum_erase _ _ hi]
  linarith [bounded_amount hm hs i]

end CutOverlaps.Dictionary.Packet
