import PeakFlat.FiniteTransferResidual

/-! Changing a finite-state phase recurrence by unit gauges is exact.
An eventually trivial terminal gauge retains the residual limit. -/
noncomputable section
namespace PeakFlat.GaugedFiniteTransfer
open Finset Filter Topology PeakFlat.LabeledPhaseTransfer PeakFlat.FiniteTransferResidual
variable {S E : Type*} [Fintype S] [Fintype E]

def gauge (next : S→E→S) (a : ℕ→S→E→ℂ) (v : ℕ→S→ℂ)
    (n : ℕ) (s : S) (e : E) : ℂ := a n s e*v (n+1) (next s e)/v n s

omit [Fintype S] [Fintype E] in
theorem gauge_unit_coefficient (next : S→E→S) (a : ℕ→S→E→ℂ) (v : ℕ→S→ℂ)
    (hA : ∀ n s e,‖a n s e‖≤1) (hV : ∀ n s,‖v n s‖=1) :
    ∀ n s e,‖gauge next a v n s e‖≤1 := by
  intro n s e
  simpa only [gauge,norm_div,norm_mul,hV,mul_one,div_one] using hA n s e

theorem gauged_transfer_recurrence (p : S→E→ℝ) (next : S→E→S)
    (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1)
    (a : ℕ→S→E→ℂ) (u v : ℕ→S→ℂ)
    (hA : ∀ n s e,‖a n s e‖≤1) (hV : ∀ n s,‖v n s‖=1)
    (hRec : ∀ n s,u n s=∑ e,(p s e:ℂ)*a n s e*u (n+1) (next s e)) :
    ∀ n,(fun s=>u n s/v n s)=step p next (gauge next a v n) hp hm zero_le_one
      (gauge_unit_coefficient next a v hA hV n) (fun s=>u (n+1) s/v (n+1) s) := by
  intro n
  ext s
  change u n s/v n s=∑ e,(p s e:ℂ)*gauge next a v n s e*(u (n+1) (next s e)/v (n+1) (next s e))
  rw [hRec n s,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl (fun e _=>?_ )
  have hne (m : ℕ) (s' : S) : v m s'≠0 := by
    intro h; simpa only [h,norm_zero,zero_ne_one] using hV m s'
  unfold gauge
  field_simp [hne]

theorem gauged_transfer_phase_limit (p : S→E→ℝ) (next : S→E→S)
    (hp : ∀ s e,0≤p s e) (hm : ∀ s,∑ e,p s e=1)
    (a : ℕ→S→E→ℂ) (u v : ℕ→S→ℂ)
    (hA : ∀ n s e,‖a n s e‖≤1) (hV : ∀ n s,‖v n s‖=1)
    (hRec : ∀ n s,u n s=∑ e,(p s e:ℂ)*a n s e*u (n+1) (next s e))
    (hU : Tendsto u atTop (𝓝 (fun _=>1))) (hTail : ∀ᶠ n in atTop,∀ s,v n s=1) (t : ℕ) :
    Tendsto (fun N=>products (fun n=>step p next (gauge next a v n) hp hm zero_le_one
      (gauge_unit_coefficient next a v hA hV n)) t N (fun _=>1))
      atTop (𝓝 (fun s=>u t s/v t s)) := by
  let A n := step p next (gauge next a v n) hp hm zero_le_one
    (gauge_unit_coefficient next a v hA hV n)
  let w (n : ℕ) (s : S) := u n s/v n s
  have hW : Tendsto w atTop (𝓝 (fun _=>1)) := by
    apply hU.congr'
    filter_upwards [hTail] with n hn
    funext s
    simp only [w,hn,div_one]
  exact transfer_drop_terminal_limit A w (fun _=>1)
    (fun _=>step_norm _ _ _ _ _ _ _) (gauged_transfer_recurrence p next hp hm a u v hA hV hRec)
    hW t

#print axioms gauged_transfer_phase_limit
end PeakFlat.GaugedFiniteTransfer
