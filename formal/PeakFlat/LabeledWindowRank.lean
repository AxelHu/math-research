import PeakFlat.UniformMultipeakTrim
import PeakFlat.PaddedWindowTransfer

/-! Each separated window of the actual many-peak labeled operator
inherits the one-peak rank-one bound, uniformly in its length and
in the number of selected peaks. -/
noncomputable section
namespace PeakFlat.LabeledWindowRank
open Finset Filter Topology PeakFlat.LabeledPhaseTransfer PeakFlat.MultipeakTransferBound
  PeakFlat.UniformMultipeakTrim PeakFlat.CentralTransferSandwich PeakFlat.PaddedWindowTransfer
variable {S E : Type*} [Fintype S] [Fintype E]

def plain (p : S→E→ℝ) (next : S→E→S) (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1) :=
  PeakFlat.LabeledPhaseTransfer.step p next (fun _ _=>1) hp hm zero_le_one (fun _ _=>by simp)

def onePeak (p : S→E→ℝ) (next : S→E→S) (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1)
    (a : ℤ→S→E→ℂ) (ha : ∀ j s e,‖a j s e‖≤1) (j : ℤ) :=
  PeakFlat.LabeledPhaseTransfer.step p next (a j) hp hm zero_le_one (ha j)

def multi (p : S→E→ℝ) (next : S→E→S) (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1)
    (a : ℤ→S→E→ℂ) (ha : ∀ j s e,‖a j s e‖≤1) (J : Finset ℤ) (n : ℕ) :=
  PeakFlat.LabeledPhaseTransfer.step p next (fun s e=>∏ j∈J,a (j-n) s e) hp hm zero_le_one
    (fun s e=>product_phase_norm_le_one J _ (fun j=>ha (j-n) s e))

theorem norms_of_labeled_one_peak (p : S→E→ℝ) (next : S→E→S)
    (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1)
    (a : ℤ→S→E→ℂ) (ha : ∀ j s e,‖a j s e‖≤1)
    (q C : ℝ) (hq : 0≤q) (hC : 0≤C)
    (hE : ∀ j s e,‖a j s e-1‖≤C*q^j.natAbs) :
    (∀ j,‖onePeak p next hp hm a ha j‖≤1) ∧ ‖plain p next hp hm‖≤1 ∧
    ∀ j,‖onePeak p next hp hm a ha j-plain p next hp hm‖≤C*q^j.natAbs :=
  ⟨fun j=>step_norm _ _ _ _ _ _ _,step_norm _ _ _ _ _ _ _,
    fun j=>step_sub_bound _ _ _ _ hp hm zero_le_one (ha j) zero_le_one (fun _ _=>by simp)
      (mul_nonneg hC (pow_nonneg hq _)) (hE j)⟩

theorem one_window_rank_error
    (p : S→E→ℝ) (next : S→E→S) (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1)
    (a : ℤ→S→E→ℂ) (ha : ∀ j s e,‖a j s e‖≤1)
    (q C : ℝ) (hq : 0≤q) (hq₁ : q<1) (hC : 0≤C)
    (hE : ∀ j s e,‖a j s e-1‖≤C*q^j.natAbs)
    (proj : (S→ℂ)→L[ℂ](S→ℂ)) (θ : ℂ)
    (hL : (plain p next hp hm).comp proj=proj)
    (hR : proj.comp (plain p next hp hm)=proj)
    (r off t N : ℕ) (hStart : t≤off) (hStop : off+(4*r+3)≤N)
    (J : Finset ℤ) (hc : ((off+(2*r+1):ℕ):ℤ)∈J)
    (hGap : ∀ j∈J.erase ((off+(2*r+1):ℕ):ℤ),j≤(t:ℤ)-(r+1:ℕ) ∨ (N:ℤ)+(r+1:ℕ)≤j) :
    ‖products (multi p next hp hm a ha J) t (N-t)-θ • proj‖ ≤
    trimCap C q (r+1) +
      ‖products (clipped (onePeak p next hp hm a ha) (plain p next hp hm) r) 0 (4*r+3)
       -θ • proj‖ := by
  let P := plain p next hp hm
  let A := onePeak p next hp hm a ha
  have hP : ‖P‖≤1 := step_norm _ _ _ _ _ _ _
  have hGap' : ∀ j∈J.erase ((off+(2*r+1):ℕ):ℤ),j≤(t:ℤ)-(r+1:ℕ) ∨
      (t:ℤ)+(N-t:ℕ)+(r+1:ℕ)≤j := by
    intro j hj
    have e : (t:ℤ)+(N-t:ℕ)=(N:ℤ) := by omega
    simpa only [e] using hGap j hj
  obtain ⟨hB,hTrim⟩ := block_trim_geometric p next hp hm (fun n j=>a (j-n))
    (fun n j=>ha (j-n)) J ((off+(2*r+1):ℕ):ℤ) hc q C hq hq₁ hC
    (fun n j s e=>by rw [←Int.natAbs_neg,neg_sub]; exact hE (j-n) s e)
    t (N-t) (r+1) hGap'
  have hClip (n : ℕ) :
      PeakFlat.LabeledPhaseTransfer.step p next
        (cutoff (fun (m : ℕ) j=>a (j-m)) ((off+(2*r+1):ℕ):ℤ) (r+1) n)
        hp hm zero_le_one (hB n) = shiftedClip A P r off n := by
    unfold shiftedClip
    have hx : (((off+(2*r+1):ℕ):ℤ)-(n:ℤ)).natAbs= ((n:ℤ)-((off+(2*r+1):ℕ):ℤ)).natAbs := by
      rw [←Int.natAbs_neg,neg_sub]
    by_cases h : r+1≤(((off+(2*r+1):ℕ):ℤ)-(n:ℤ)).natAbs
    · ext v s
      simp only [h,if_true,P,plain,PeakFlat.LabeledPhaseTransfer.step,stepLinear,
        LinearMap.mkContinuous_apply,LinearMap.coe_mk,AddHom.coe_mk,cutoff,←hx]
    · ext v s
      simp only [h,if_false,A,onePeak,PeakFlat.LabeledPhaseTransfer.step,stepLinear,
        LinearMap.mkContinuous_apply,LinearMap.coe_mk,AddHom.coe_mk,cutoff,←hx]
  simp only [hClip] at hTrim
  have Hv := padded_rank_one_error P proj (products (clipped A P r) 0 (4*r+3))
    θ hP hL hR (off-t) (N-(off+(4*r+3))) _ le_rfl
  have e : N-t=(off-t)+(4*r+3)+(N-(off+(4*r+3))) := by omega
  have H0 : ‖products (shiftedClip A P r off) t (N-t)-θ • proj‖≤
      ‖products (clipped A P r) 0 (4*r+3)-θ • proj‖ := by
    rw [e,shifted_clip_padded_exact A P r off t _ hStart]
    exact Hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ (products (shiftedClip A P r off) t (N-t)) _).trans
    (add_le_add hTrim H0)

#print axioms one_window_rank_error
end PeakFlat.LabeledWindowRank
