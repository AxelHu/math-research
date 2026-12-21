import PhaseScales.SevenTables
import PhaseDetection.MDS
import PhaseDetection.MDSDimension

/-!
# The seven evaluations are an MDS family

A product of three homogeneous linear forms interpolates each coordinate
of each four-site projection. The only numerical check is a table of
pairwise two-by-two determinants bounded by five.
-/

namespace PhaseScales.Seven

open Matrix Finset PhaseDetection PhaseDetection.MDS PhaseDetection.Glue

variable {p : ℕ} [Fact p.Prime]

def bracket (j k : Fin 7) : ℤ :=
  (sites j).1 * (sites k).2 - (sites j).2 * (sites k).1

theorem bracket_bounds :
    ∀ j k, j ≠ k → bracket j k ≠ 0 ∧ (bracket j k).natAbs ≤ 5 := by
  decide

theorem bracket_ne (hp : 5 < p) {j k : Fin 7} (h : j ≠ k) :
    (bracket j k : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  apply (bracket_bounds j k h).1
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by simpa using (bracket_bounds j k h).2.trans_lt hp)

private def triple (p : ℕ) (a b c : Fin 7) : Cubic p :=
  let u := fun j => ((sites j).2 : ZMod p)
  let v := fun j => -((sites j).1 : ZMod p)
  ![u a * u b * u c, v a * u b * u c + u a * v b * u c + u a * u b * v c,
    u a * v b * v c + v a * u b * v c + v a * v b * u c, v a * v b * v c]

private theorem triple_eval (j a b c : Fin 7) :
    readout p j (triple p a b c) = (bracket j a : ZMod p) * bracket j b * bracket j c := by
  rw [readout_apply, Fin.sum_univ_four]
  simp [coeff, triple, bracket]
  ring

private theorem interpolate (hp : 5 < p) (S : Finset (Fin 7)) (hs : S.card = 4) (j : S) :
    ∃ x : Cubic p, ∀ i : S, readout p i.val x = if i = j then 1 else 0 := by
  have he : (S.erase j.val).card = 3 := by rw [card_erase_of_mem j.property, hs]
  obtain ⟨a,b,c,_,_,_,he⟩ := card_eq_three.mp he
  have hj := notMem_erase j.val S
  rw [he] at hj
  simp only [mem_insert, mem_singleton, not_or] at hj
  let v := triple p a b c
  have hn : readout p j.val v ≠ 0 := by
    rw [show v = triple p a b c from rfl, triple_eval]
    exact mul_ne_zero (mul_ne_zero (bracket_ne hp hj.1) (bracket_ne hp hj.2.1))
      (bracket_ne hp hj.2.2)
  refine ⟨(readout p j.val v)⁻¹ • v, fun i => ?_⟩
  rw [map_smul, smul_eq_mul]
  by_cases hij : i = j
  · rw [if_pos hij, hij, inv_mul_cancel₀ hn]
  have hi : i.val ∈ S.erase j.val := mem_erase.mpr ⟨fun h => hij (Subtype.ext h), i.property⟩
  rw [he, mem_insert, mem_insert, mem_singleton] at hi
  rw [if_neg hij, show v = triple p a b c from rfl, triple_eval i.val]
  have hz (k : Fin 7) : bracket k k = 0 := sub_eq_zero.mpr (mul_comm _ _)
  rcases hi with h | h | h <;> simp [h, hz]

/-- All four-site projections are bijective at every prime greater than five. -/
theorem full (hp : 5 < p) : Full (readout p) 4 := by
  refine ⟨by decide, fun S hs => ?_⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_, by simp [Cubic, hs]⟩
  intro y
  choose u hu using interpolate hp S hs
  refine ⟨∑ i, y i • u i, ?_⟩
  funext j
  change readout p j.val _ = _
  simp [map_sum, hu]

theorem odd_char (hp : 5 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

/-- Three hidden quadratic directions remain after quotienting
by the seven independent readout squares. -/
theorem detection (hp : 5 < p) :
    LinearIndependent (ZMod p) (fun j => QuadraticMap.linMulLin (readout p j) (readout p j)) ∧
    Module.finrank (ZMod p) (QuadraticForm (ZMod p) (Cubic p) ⧸ squareSpace (readout p)) = 3 ∧
    detectionOrder (readout p) = 3 ∧
    ∀ Q : QuadraticForm (ZMod p) (Cubic p), Hidden (readout p) Q :=
  ⟨(full hp).independent_squares (odd_char hp), (full hp).finrank_hidden_quotient (odd_char hp),
    (full hp).detectionOrder_eq (by decide) (odd_char hp), (full hp).hidden⟩

end PhaseScales.Seven
