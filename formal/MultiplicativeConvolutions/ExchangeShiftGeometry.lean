import MultiplicativeConvolutions.Exchange
import MultiplicativeConvolutions.FiniteGridObservationEntropy

/-! The discrete diagonal shifts used for swap detection have
genuine nested fine/coarse grids and only dimension-many bad shifts. -/
noncomputable section
namespace MultiplicativeConvolutions.ExchangeShiftGeometry

open Set Finset
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open scoped Classical BigOperators

variable {J : Type*} [Fintype J]

def shiftLabel (q : ℕ) (i : Fin q) (x : J→ℝ) (j : J) : ℤ :=
  ⌊x j+(i.val:ℝ)/q⌋

omit [Fintype J] in
theorem shifted_vector_nest (q : ℕ) (hq : 0<q) (i : Fin q) (x y : J→ℝ)
    (hFine : shiftLabel q i (fun j=>((q:ℝ)^2+1)*x j)=
      shiftLabel q i (fun j=>((q:ℝ)^2+1)*y j)) :
    shiftLabel q i x=shiftLabel q i y := by
  funext j
  exact grids_nest hq i.val (congrFun hFine j)

theorem one_bad_normalized_shift (q : ℕ) (hq : 0<q) (i k : Fin q) (x y : ℝ)
    (hClose : |x-y|<1/(q:ℝ)) (hi : ⌊x+(i.val:ℝ)/q⌋≠⌊y+(i.val:ℝ)/q⌋)
    (hk : ⌊x+(k.val:ℝ)/q⌋≠⌊y+(k.val:ℝ)/q⌋) : i=k := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have h (x : ℝ) (j : Fin q) : ((q:ℝ)*x+j.val)/q=x+(j.val:ℝ)/q := by
    field_simp
  rw [←h x i,←h y i] at hi
  rw [←h x k,←h y k] at hk
  rcases le_total x y with hxy|hyx
  · have H : y-x<1/(q:ℝ) := by rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)] at hClose
    have H' : (q:ℝ)*y-(q:ℝ)*x<1 := by
      rw [←mul_sub]
      have HH := (lt_div_iff₀ hq').mp H
      nlinarith only [HH]
    exact one_bad_shift hq _ _ (mul_le_mul_of_nonneg_left hxy hq'.le) H' hi hk
  · have H : x-y<1/(q:ℝ) := by rwa [abs_of_nonneg (sub_nonneg.mpr hyx)] at hClose
    have H' : (q:ℝ)*x-(q:ℝ)*y<1 := by
      rw [←mul_sub]
      have HH := (lt_div_iff₀ hq').mp H
      nlinarith only [HH]
    exact one_bad_shift hq _ _ (mul_le_mul_of_nonneg_left hyx hq'.le) H' hi.symm hk.symm

theorem bad_diagonal_shift_card (q : ℕ) (hq : 0<q) (x y : J→ℝ)
    (hClose : ∀ j,|x j-y j|<1/(q:ℝ)) :
    (Finset.univ.filter (fun i : Fin q=>shiftLabel q i x≠shiftLabel q i y)).card≤Fintype.card J := by
  let S (j : J) := Finset.univ.filter (fun i : Fin q=>shiftLabel q i x j≠shiftLabel q i y j)
  have hS (j : J) : (S j).card≤1 := by
    rw [Finset.card_le_one]
    intro i hi k hk
    exact one_bad_normalized_shift q hq i k (x j) (y j) (hClose j)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
  have hInc : Finset.univ.filter (fun i : Fin q=>shiftLabel q i x≠shiftLabel q i y)⊆
      Finset.univ.biUnion S := by
    intro i hi
    obtain ⟨j,h⟩ := not_forall.mp (fun h=>(Finset.mem_filter.mp hi).2 (funext h))
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hInc
    _ ≤ ∑ j,(S j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : J,1 := Finset.sum_le_sum fun j _=>hS j
    _ = _ := by simp

end MultiplicativeConvolutions.ExchangeShiftGeometry
