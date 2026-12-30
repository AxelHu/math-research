module

public import PriceSpectrum.Index
public import PriceDescent.TwoColor

/-! Construct the two-color obstruction from the numerical degree
conditions. The same construction covers fields of order two. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open Finset
open PhasePrices.Spectrum
open scoped Fin.NatCast

variable {p a d n : ℕ} [NeZero a]

/-- Split q into precisely n powers of p, all strictly less than q. -/
theorem power_digits (hp : 1 < p) (hn : 1 < n)
    (hm : n ≡ 1 [MOD p-1]) (hu : n ≤ p^a) :
    ∃ w : Fin n → ℕ, (∀ i, w i < a) ∧ (∑ i, p ^ w i) = p^a := by
  let M := Spectrum.mark ((0 : Fin a) - 1) p
  have hs : size M = p := size_mark _ _
  have hv : value p M 0 = p^a := by
    unfold M
    rw [split_mark hp,value_mark,sub_self,Fin.val_zero,pow_zero,mul_one,mark_self]
    have := power_pos hp a
    omega
  have hl : size M ≤ n := by
    rw [hs]
    have := step_gap hm.symm hn
    omega
  obtain ⟨N,he,_,hw⟩ := at_length hp M 0 hl
    (by rw [hs]; exact (Nat.modEq_sub hp.le).trans hm.symm) (hu.trans hv.ge)
  obtain ⟨r,hr⟩ := enumerate_marks he
  exact ⟨fun i => (r i).val,fun i => (r i).isLt,by rw [← value_digits,← hr,hw,hv]⟩

/-- The first set of positions splits q. There remain d−1 positions
of weight one, any of which can be the other end of the exchange. -/
theorem color_weights (hp : 1 < p) (hd : 2 ≤ d) (hl : d < n)
    (hm : n ≡ d [MOD p-1]) (hu : n ≤ d + p^a - 1) :
    ∃ (w : Fin n → ℕ) (s : Finset (Fin n)), (∀ i, w i < a) ∧
      s.card = n - d + 1 ∧ (∑ i ∈ s, p ^ w i) = p^a ∧
      (∀ i ∉ s, w i = 0) ∧ (∑ i, p ^ w i) = p^a + d - 1 := by
  let m := n - d + 1
  have hc : m ≡ 1 [MOD p-1] := by
    have h := (hm.sub hl.le le_rfl (Nat.ModEq.refl d)).add_right 1
    simpa [m] using h
  obtain ⟨r,hr,he⟩ := power_digits hp (show 1 < m from by unfold m; omega) hc
    (show m ≤ p^a from by unfold m; omega)
  let hmn : m ≤ n := by unfold m; omega
  let w : Fin n → ℕ := fun i => if h : i.val < m then r ⟨i.val,h⟩ else 0
  let s := univ.map (Fin.castLEEmb hmn)
  have hs : s.card = m := by unfold s; rw [card_map,card_univ,Fintype.card_fin]
  have hq : (∑ i ∈ s, p ^ w i) = p^a := by
    unfold s
    rw [sum_map,← he]
    refine sum_congr rfl fun i _ => ?_
    change p ^ (if h : i.val < m then r ⟨i.val,h⟩ else 0) = p ^ r i
    rw [dite_eq_left i.isLt]
  have hz (i : Fin n) (hi : i ∉ s) : w i = 0 := by
    unfold w
    refine dite_eq_right fun h => hi ?_
    exact mem_map.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩
  refine ⟨w,s,fun i => ?_,hs,hq,hz,?_⟩
  · unfold w
    split
    · exact hr _
    · exact NeZero.pos _
  · have ht : ∑ i ∈ univ \ s, p ^ w i = n - m := by
      rw [sum_congr rfl (g := fun _ => 1) (fun i hi => by
        rw [hz i (mem_sdiff.mp hi).2,pow_zero]),sum_const,nsmul_eq_mul,mul_one,
        card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin,hs,Nat.cast_id]
    rw [← sum_sdiff (subset_univ s),ht,hq]
    unfold m
    omega

/-- One set of digits works simultaneously for all lists of joint
two-color readouts and for every nontrivial additive character. The
sum and range conditions on the digits are retained for locality tests. -/
theorem color_degree_range {K : Type*} [Field K] [Fintype K]
    [hp : Fact p.Prime] [CharP K p] (ha : Fintype.card K = p^a)
    (hd : 2 ≤ d) (hl : d < n) (hm : n ≡ d [MOD p-1]) (hu : n ≤ d + p^a - 1) :
    ∃ w : Fin n → ℕ, (∀ i, w i < a) ∧ (∑ i, p ^ w i) = p^a + d - 1 ∧
      ∀ {J : Type*} [Fintype J] (c : J → Fin n → K) (ψ : K →+ UnitAddCircle), ψ ≠ 0 →
        DegreeLT (n+1) (ψ ∘ colorValue p w) ∧
          ¬ ∃ g, Local (fun j => twoReadout (c j)) g ∧
            DegreeLT n ((ψ ∘ colorValue p w)-g) := by
  obtain ⟨w,s,hw,hs,hq,hz,ht⟩ := color_weights hp.out.one_lt hd hl hm hu
  have hs' : (univ \ s).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin,hs]
    omega
  obtain ⟨j,hj⟩ := hs'
  have hjs := (mem_sdiff.mp hj).2
  have he : (∑ i ∈ s, p ^ w i) ≡ 1 [MOD Fintype.card K - 1] := by
    rw [hq,ha]
    exact Nat.modEq_sub (power_pos hp.out.one_lt a).le
  have hr (i : Fin n) : p ^ w i < Fintype.card K := by
    rw [ha]
    exact Nat.pow_lt_pow_right hp.out.one_lt (hw i)
  refine ⟨w,hw,ht,?_⟩
  intro J _ c ψ hψ
  simpa only [Fintype.card_fin] using
    color_degree_all w s j (by omega) hjs (hz j hjs) hr he c ψ hψ

end PhasePrices.Polar
