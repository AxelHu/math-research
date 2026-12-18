import MultiplicativeConvolutions.DeterministicSparseCover
import MultiplicativeConvolutions.SparseCosineBudget

/-! Deterministic Erdős–Kahane covering for the large sparse Fourier
spectrum. Active phases exceeding the integer-distance threshold are
counted by their actual cosine loss. Inactive slots may be assigned
arbitrary genuine phases; their neighboring links are charged as
exceptions rather than creating long gaps. -/
noncomputable section
namespace MultiplicativeConvolutions.SparseLargeSpectrumCover
open Set Finset
open MultiplicativeConvolutions
open MultiplicativeConvolutions.SparseCosineBudget
open MultiplicativeConvolutions.VariableBadPhaseCount
open MultiplicativeConvolutions.DeterministicSparseCover

theorem cover_sparse_large_spectrum {n k : ℕ} (hk : k≤n)
    (U : Set ℝ) (value : ℝ→ℝ) (phase : ℝ→Fin (n+1)→ℝ) (ratio : Fin n→ℝ)
    (active : Finset (Fin (n+1))) (initial terminal : Finset ℤ)
    (hInit : ∀ ξ∈U,round (phase ξ 0)∈initial)
    (hEnd : ∀ ξ∈U,round (phase ξ (Fin.last n))∈terminal)
    (hFourier : ∀ ξ∈U,value ξ≤∏ j∈active,|Real.cos (Real.pi*phase ξ j)|)
    (hPh : ∀ ξ∈U,∀ j,phase ξ j.castSucc=ratio j*phase ξ j.succ)
    {Δ u R δ A : ℝ} (hΔ : Δ≠0) (hFirst : ∀ ξ∈U,phase ξ 0=ξ*Δ)
    (hu0 : 0<u) (hu1 : u<1/2) (hR : 0<R)
    (hA : ∀ j,|ratio j|≤A) (hSmall : (1+A)*u<1/2)
    (e f B : ℕ) (hE : activeᶜ.card≤e)
    (hF : δ*Real.log R/(-Real.log (Real.cos (Real.pi*u)))≤f)
    (hK : 2*(e+f)≤k) (hRound : (1+A)*(1/2)+1/2≤(B:ℝ))
    {θ : ℝ} (hθ0 : 0<θ) (hθ1 : θ≤1) :
    ∃ bins : Finset ℤ,
      (bins.card:ℝ)≤(terminal.card:ℝ)*(2*(B:ℝ)+1)^k*((1+θ)^n/θ^k) ∧
      ∀ ξ∈U,R^(-δ)<value ξ → ∃ z∈bins,|ξ-(z:ℝ)/Δ|≤1/(2*|Δ|) := by
  classical
  let Large := {ξ∈U | R^(-δ)<value ξ}
  let Near (ξ : ℝ) (j : Fin (n+1)) := |phase ξ j-round (phase ξ j)|≤u
  let badV (ξ : ℝ) : Finset (Fin (n+1)) := activeᶜ ∪ active.filter (fun j=>¬Near ξ j)
  have hBadV (ξ : ℝ) (hξ : ξ∈Large) : (badV ξ).card≤e+f := by
    let Far := active.filter (fun j=>¬Near ξ j)
    have hBadDist (j : Fin (n+1)) (hj : j∈Far) :
        u≤|phase ξ j-(round (phase ξ j):ℝ)| ∧ |phase ξ j-(round (phase ξ j):ℝ)|≤1/2 :=
      ⟨(lt_of_not_ge (Finset.mem_filter.mp hj).2).le,abs_sub_round _⟩
    have HF := logarithmic_bad_phase_bound active Far (Finset.filter_subset _ _) (phase ξ)
      (fun j=>round (phase ξ j)) hu0 hu1 hR hBadDist (hξ.2.trans_le (hFourier ξ hξ.1))
    have HF' : Far.card≤f := by exact_mod_cast (HF.le.trans hF)
    exact (Finset.card_union_le _ _).trans (add_le_add hE HF')
  have hBadL (ξ : ℝ) (hξ : ξ∈Large) : (badLinks (badV ξ)).card≤k :=
    (card_badLinks _).trans ((Nat.mul_le_mul_left 2 (hBadV ξ hξ)).trans hK)
  have hGood (ξ : ℝ) (hξ : ξ∈Large) (j : Fin n) (hj : j∉badLinks (badV ξ)) :
      correction (ratio j) (phase ξ j.castSucc) (phase ξ j.succ)=0 := by
    refine good_vertices_force_good_links (phase ξ) ratio (badV ξ) hA (hPh ξ hξ.1)
      (fun i hi=>?_) hu0.le hSmall j hj
    have H : i∈active ∧ (i∈active → Near ξ i) := by
      simpa [badV,not_or,not_and_or] using hi
    exact H.2 H.1
  have hCorrection (ξ : ℝ) (hξ : ξ∈Large) (j : Fin n) :
      correction (ratio j) (phase ξ j.castSucc) (phase ξ j.succ)∈Finset.Icc (-(B:ℤ)) B := by
    refine any_link (hPh ξ hξ.1 j) B ?_
    have H := hA j
    linarith only [hRound,H]
  have hCard : (Finset.Icc (-(B:ℤ)) B).card≤2*B+1 := by
    rw [Int.card_Icc]
    omega
  obtain ⟨bins,hCount,hCover⟩ := rounded_frequency_cover hk Large phase ratio
    (fun _=>Finset.Icc (-(B:ℤ)) B) terminal initial (fun ξ=>badLinks (badV ξ)) hBadL
    (fun ξ hξ=>hInit ξ hξ.1) (fun ξ hξ=>hEnd ξ hξ.1)
    (fun ξ hξ j _=>hCorrection ξ hξ j) hGood hΔ (fun ξ hξ=>hFirst ξ hξ.1)
    (2*B+1) (by omega) (fun _=>hCard) hθ0 hθ1
  refine ⟨bins,?_,fun ξ hξ hBig=>hCover ξ ⟨hξ,hBig⟩⟩
  exact_mod_cast hCount

end MultiplicativeConvolutions.SparseLargeSpectrumCover
