import MultiplicativeConvolutions.Frequency
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Backward integer coding with frequency-dependent exceptional
locations. The full phase list may include arbitrary representatives
of inactive groups: only links adjacent to a bad vertex lose
uniqueness, and at most two links per bad vertex are charged. -/
noncomputable section
namespace MultiplicativeConvolutions.VariableBadPhaseCount
open Set Finset
open MultiplicativeConvolutions

def badLinks {n : ℕ} (B : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter fun j=>j.castSucc∈B ∨ j.succ∈B

theorem card_badLinks {n : ℕ} (B : Finset (Fin (n+1))) :
    (badLinks B).card≤2*B.card := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter fun j=>j.castSucc∈B
  let R : Finset (Fin n) := Finset.univ.filter fun j=>j.succ∈B
  have HL : (L.image Fin.castSucc).card=L.card := Finset.card_image_of_injective L (Fin.castSucc_injective n)
  have HR : (R.image Fin.succ).card=R.card := Finset.card_image_of_injective R (Fin.succ_injective n)
  have Lsub : L.image Fin.castSucc⊆B := by
    intro _ h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2
  have Rsub : R.image Fin.succ⊆B := by
    intro _ h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2
  have hUnion : badLinks B=L∪R := by
    ext j
    simp [badLinks,L,R]
  rw [hUnion]
  calc
    _ ≤ L.card+R.card := Finset.card_union_le _ _
    _ = (L.image Fin.castSucc).card+(R.image Fin.succ).card := by rw [HL,HR]
    _ ≤ 2*B.card := by
      have H := add_le_add (Finset.card_le_card Lsub) (Finset.card_le_card Rsub)
      omega

theorem variable_bad_link_count {n : ℕ} {ι : Type*} [Fintype ι] (v : ι→Fin (n+1)→ℝ)
    (c : Fin n→ℝ) (A : Fin n→Finset ℤ) (terminal : Finset ℤ)
    (patterns : Finset (Finset (Fin n))) (bad : ι→Finset (Fin n))
    (hB : ∀ i,bad i∈patterns)
    (hi : Function.Injective fun i=>round (v i 0))
    (ht : ∀ i,round (v i (Fin.last n))∈terminal)
    (hr : ∀ i j, j∈bad i → correction (c j) (v i j.castSucc) (v i j.succ)∈A j)
    (hz : ∀ i j, j∉bad i → correction (c j) (v i j.castSucc) (v i j.succ)=0) :
    Fintype.card ι≤terminal.card*∑ B∈patterns,∏ j∈B,(A j).card := by
  classical
  let tag (i : ι) : patterns := ⟨bad i,hB i⟩
  let Fiber (B : patterns) := {i : ι // tag i=B}
  letI (B : patterns) : Fintype (Fiber B) := Subtype.fintype _
  have hCard (B : patterns) :
      Fintype.card (Fiber B)≤terminal.card*∏ j∈B.1,(A j).card := by
    let R (j : Fin n) : Finset ℤ := if j∈B.1 then A j else {0}
    have freq := phase_count (fun i : Fiber B=>v i.1) c R terminal
      (fun i k h=>Subtype.ext (hi h)) (fun i=>ht i.1) (fun i j=>?_)
    have H : (∏ j,(R j).card)=∏ j∈B.1,(A j).card := by
      have Hcard (j : Fin n) : (R j).card=if j∈B.1 then (A j).card else 1 := by
        by_cases H : j∈B.1 <;> simp [R,H]
      simp only [Hcard]
      rw [←Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    · rwa [H] at freq
    · have hb : bad i.1=B.1 := congrArg Subtype.val i.2
      by_cases h : j∈B.1
      · change correction (c j) (v i.1 j.castSucc) (v i.1 j.succ)∈(if j∈B.1 then A j else {0})
        rw [if_pos h]
        exact hr i.1 j (by rwa [hb])
      · change correction (c j) (v i.1 j.castSucc) (v i.1 j.succ)∈(if j∈B.1 then A j else {0})
        rw [if_neg h,Finset.mem_singleton]
        exact hz i.1 j (by rwa [hb])
  have hSigma : Fintype.card ι=∑ B : patterns,Fintype.card (Fiber B) := by
    rw [←Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv tag).symm
  rw [hSigma,Finset.mul_sum]
  exact (Finset.sum_le_sum fun B _=>hCard B).trans_eq (Finset.sum_coe_sort patterns (fun B=>terminal.card*∏ j∈B,(A j).card))

theorem good_vertices_force_good_links {n : ℕ} (v : Fin (n+1)→ℝ) (c : Fin n→ℝ)
    (B : Finset (Fin (n+1))) {u K : ℝ} (hC : ∀ j,|c j|≤K)
    (hV : ∀ j,v j.castSucc=c j*v j.succ) (hGood : ∀ j,j∉B → |v j-round (v j)|≤u)
    (hu0 : 0≤u) (hu1 : (1+K)*u<1/2) :
    ∀ j,j∉badLinks B → correction (c j) (v j.castSucc) (v j.succ)=0 := by
  intro j hj
  have H : j.castSucc∉B ∧ j.succ∉B := by
    simpa [badLinks,not_or] using hj
  have Hc : 1+|c j|≤1+K := by linarith only [hC j]
  exact good_link (hV j) (hGood _ H.1) (hGood _ H.2) ((mul_le_mul_of_nonneg_right Hc hu0).trans_lt hu1)

end MultiplicativeConvolutions.VariableBadPhaseCount
