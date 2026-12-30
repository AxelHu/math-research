module

public import PriceRecordArity.Agreement
public import PriceRecordArity.Conclusion

/-! Connect the ordinary phase comparison to the actual original
state, with just two sites per readout and no word registers. Deleting
any one normalized readout preserves joint injectivity. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordUnitary Finset

universe u

variable {K : Type u} [Field K] {I J R : Type*} [Fintype I] [Fintype J] [Fintype R]
  {X Y : Type u} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {L : J → I → K} {f : Phase I X} {g : Phase I Y}

def codeword (L : J → I → K) (x : I → X) (j : J) := Parity.read L j x

omit [Fintype I] [Fintype J] in
theorem alternative (n : Normalized L) {j : J} {i : I} (hz : ∀ r, r ≠ i → L j r = 0) :
    ∃ t, t ≠ j ∧ L t i = 1 := by
  by_contra! hn
  have hall (r : I) : r = i := by
    induction n.connected i r with
    | refl => rfl
    | @tail b c _ he ih =>
      obtain ⟨t,ht,hc⟩ := he
      subst b
      by_contra hci
      by_cases htj : t = j
      · subst t
        exact one_ne_zero (hc.symm.trans (hz c hci))
      exact hn t htj ht
  obtain ⟨k,l,hkl⟩ := n.distinct
  exact hkl ((hall k).trans (hall l).symm)

omit [Fintype J] in
theorem normalized_erasure (n : Normalized L) : Erasure (codeword (X := X) L) := by
  intro j x y h
  choose d hd hz using n.coordinates
  have he (k : I) (hk : d k ≠ j) : x k = y k := by
    simpa only [codeword,read_coordinate (hd k) (hz k)] using h (d k) hk
  funext i
  by_cases hij : d i = j
  · subst j
    obtain ⟨t,ht,h1⟩ := alternative n (hz i)
    have eq : x-y = Pi.single i (x i - y i) := by
      funext k
      by_cases hki : k = i
      · subst k
        simp
      have hdki : d k ≠ d i := by
        intro ha
        exact one_ne_zero ((hd k).symm.trans (by rw [ha]; exact hz i k hki))
      rw [Pi.single_eq_of_ne hki,Pi.sub_apply,he k hdki,sub_self]
    have h0 : Parity.read L t (x-y) = 0 := by rw [map_sub,sub_eq_zero]; exact h t ht
    rwa [eq,read_axis,h1,one_smul,sub_eq_zero] at h0
  exact he i hij

variable [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq J]

/-- Exact unitary equivalence of X_f and X_g. Rows and columns of the
state matrix index the first and second copies of all readouts. -/
def OriginalLU (L : J → I → K) (f : Phase I X) (g : Phase I Y) : Prop :=
  ∃ M N : J → Gate X Y,
    (tensor M).M * (scale (I → X) • diagonal (codeword L) f) * (tensor N).Mᵀ =
      scale (I → Y) • diagonal (codeword L) g

variable [Nonempty J]

theorem original_iff_plain :
    OriginalLU L f g ↔ ∃ M N : J → Gate X Y, Plain (codeword L) (codeword L) f g M N := by
  unfold OriginalLU
  apply exists_congr
  intro M
  apply exists_congr
  intro N
  obtain ⟨j⟩ := ‹Nonempty J›
  have he : scale (I → X) = scale (I → Y) := by
    unfold scale
    rw [Fintype.card_fun,Fintype.card_fun,(M j).card_eq]
  rw [Matrix.mul_smul,Matrix.smul_mul,← he,smul_right_inj (scale_ne_zero _)]
  rfl

theorem original_iff_raw (n : Normalized L) :
    OriginalLU L f g ↔ RawPhase L f g := by
  rw [original_iff_plain]
  constructor
  · rintro ⟨M,N,h⟩
    obtain ⟨j⟩ := ‹Nonempty J›
    have hc : Fintype.card (I → X) = Fintype.card (I → Y) := by
      rw [Fintype.card_fun,Fintype.card_fun,(M j).card_eq]
    obtain ⟨u,e,t,hu,ht⟩ := h.agrees
      (fun _ _ eq => n.separates (congrFun eq)) (fun _ _ eq => n.separates (congrFun eq))
      (normalized_erasure n) (normalized_onto n) hc
    exact ⟨u,e,t,fun i x => (congrFun (hu x) i).symm,ht⟩
  · rintro ⟨u,e,t,hu,ht⟩
    have h : Agreement (codeword L) (codeword L) f g :=
      ⟨u,e,t,fun x => funext fun i => (hu i x).symm,ht⟩
    exact h.realize

theorem original_iff_affine (n : Normalized L) :
    OriginalLU L f g ↔ AffineEq L f g :=
  (original_iff_raw n).trans (raw_phase_iff n)

theorem original_to_record [Nonempty R] [DecidableEq R] (n : Normalized L)
    (h : OriginalLU L f g) : LU R L f g :=
  (lu_iff_raw n).mpr (raw_of_affine R ((original_iff_affine n).mp h))

theorem many_original [Finite K] (n : Normalized L) {d : ℕ} (hd : 3 ≤ d) :
    LU (Fin d) L f g ↔ OriginalLU L f g :=
  (many n hd).trans (original_iff_affine n).symm

end PhasePrices.RecordArity
