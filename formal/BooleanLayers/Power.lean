import BooleanLayers.Clip

/-! Build a normalized table from a sorted source and an arbitrary real
escort order. No hypothesis on the ordering of likelihood ratios or on
the candidate list is needed by the caller. -/

noncomputable section
namespace BooleanLayers

open Finset

structure Source (ι : Type*) [Fintype ι] [LinearOrder ι] where
  p : ι → ℝ
  pos : ∀ i, 0 < p i
  mass : ∑ i, p i = 1
  sorted : Antitone p
  varying : ∃ i j, p i ≠ p j

namespace Source

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (s : Source ι) {q P : ℝ}

def Z (q : ℝ) := ∑ i, s.p i ^ q

theorem Z_pos (q : ℝ) : 0 < s.Z q := by
  obtain ⟨a,_,_⟩ := s.varying
  exact sum_pos (fun i _ => Real.rpow_pos_of_pos (s.pos i) q) ⟨a,mem_univ _⟩

theorem atom (q : ℝ) (i : ι) : s.p i * (s.p i ^ (q-1) / s.Z q) = s.p i ^ q / s.Z q := by
  rw [Real.rpow_sub_one (s.pos i).ne']
  have hp := s.pos i
  field_simp

def escort (hq : 1 < q) : Table ι where
  p := s.p
  w i := s.p i ^ (q-1) / s.Z q
  pos := s.pos
  positive i := div_pos (Real.rpow_pos_of_pos (s.pos i) _) (s.Z_pos q)
  mass := s.mass
  total := by
    simp only [s.atom]
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ (s.Z_pos q).ne'
  sorted := s.sorted
  rank i j := by
    rw [div_le_div_iff_of_pos_right (s.Z_pos q),
      Real.rpow_le_rpow_iff (s.pos i).le (s.pos j).le (sub_pos.mpr hq)]
  varying := s.varying

theorem tilted_mass (hq : 1 < q) (i : ι) :
    (s.escort hq).p i * (s.escort hq).w i = s.p i ^ q / s.Z q :=
  s.atom q i

theorem weight_ratio (hq : 1 < q) (i a : ι) :
    (s.escort hq).w i / (s.escort hq).w a = (s.p i/s.p a) ^ (q-1) := by
  rw [Real.div_rpow (s.pos i).le (s.pos a).le]
  exact div_div_div_cancel_right₀ (s.Z_pos q).ne' _ _

theorem atom_ratio (hq : 1 < q) (i a : ι) :
    s.p i ^ q / s.Z q = (s.p a ^ q / s.Z q) *
      ((s.escort hq).w i / (s.escort hq).w a) ^ (q/(q-1)) := by
  rw [s.weight_ratio hq,← Real.rpow_mul (div_pos (s.pos i) (s.pos a)).le,
    mul_div_cancel₀ q (sub_pos.mpr hq).ne',Real.div_rpow (s.pos i).le (s.pos a).le]
  have h := Real.rpow_pos_of_pos (s.pos a) q
  field_simp

theorem candidates (hq : 1 < q) :
    P ∈ (s.escort hq).candidates ↔
    (∃ i, (∑ j, if j ≤ i then s.p j else 0) = P) ∨
    ((∃ i, s.Z q / s.p i ^ (q-1) = P) ∧ P ≤ 1) := by
  rw [Table.candidate_iff]
  simp only [Table.ending_sum,escort,div_div_eq_mul_div,one_mul]

theorem formula (hq : 1 < q) (A : Finset ι) :
    (s.escort hq).delta A =
    (∑ i, |(if i ∈ A then s.p i else 0) / (∑ j, if j ∈ A then s.p j else 0) -
      s.p i ^ q / s.Z q|)/2 := by
  simp only [Table.delta,Table.size,Table.selected,s.tilted_mass]
  rfl

end Source
end BooleanLayers
