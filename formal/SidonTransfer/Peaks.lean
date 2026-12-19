import SidonTransfer.Exponents

/-! Peak spacing and the exact smoothed exponent in Corollary 1.3. -/
noncomputable section
open Filter Set Real Topology
namespace SidonTransfer.Exponents
open Transfer Density

def rate (b t : ℝ) : ℝ := b / (b+(1-b)*t)

private lemma later (A : Set ℤ) {x y : ℝ} (hx : 0<x) (hxy : x≤y) :
    (counting A y:ℝ)/y ≤ upperProfile A x := by
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have hz' : 0<z := hx.trans_le hz
    exact (div_le_iff₀ hz').2 (by simpa using card_le A hz'.le)
  · exact ⟨y,hxy,rfl⟩

private lemma monotone_count (A : Set ℤ) : Monotone (counting A) :=
    fun _ _ h => Finset.card_le_card (initial_mono _ (Nat.floor_le_floor h))

private lemma between_peaks (A : Set ℤ) {b t L R x : ℝ}
    (hb : 0<b) (hb1 : b<1) (ht : 0<t) (hL : 1<L) (hLx : L≤x) (hxR : x≤R)
    (hR : log R≤t*log L) (hLC : L^b≤(counting A L:ℝ)) (hRC : R^b≤(counting A R:ℝ)) :
    x^rate b t ≤ x*upperProfile A x := by
  let D := b+(1-b)*t
  let q := rate b t
  have hb0 : 0<1-b := by linarith
  have hD : 0<D := add_pos hb (mul_pos hb0 ht)
  have hqD : q*D=b := div_mul_cancel₀ _ hD.ne'
  have hq : 0<q := div_pos hb hD
  have hmD : (1-q)*D=(1-b)*t := by dsimp only [D] at *; linarith [hqD]
  have hm : 0≤1-q := by
    have H : 0≤(1-q)*D := by rw [hmD]; positivity
    exact nonneg_of_mul_nonneg_left H hD
  have hx0 : 0<x := by linarith
  have hL0 : 0<L := by linarith
  have hR0 : 0<R := hx0.trans_le hxR
  by_cases h : log x≤D*log L
  · have logs : q*log x ≤ b*log L := by
      calc
        q*log x ≤ q*(D*log L) := mul_le_mul_of_nonneg_left h hq.le
        _ = b*log L := by rw [←mul_assoc,hqD]
    have pows : x^q ≤ L^b := by
      rw [rpow_def_of_pos hx0,rpow_def_of_pos hL0, exp_le_exp]
      simpa only [mul_comm] using logs
    have lc : (counting A L:ℝ) ≤ (counting A x:ℝ) := by exact_mod_cast monotone_count A hLx
    have get := (div_le_iff₀ hx0).1 (profile_ge A hx0)
    exact pows.trans (hLC.trans (lc.trans (by simpa only [mul_comm] using get)))
  · have logs : (1-b)*log R ≤ (1-q)*log x := calc
      _ ≤ (1-b)*(t*log L) := mul_le_mul_of_nonneg_left hR (by linarith)
      _ = (1-q)*(D*log L) := by rw [←mul_assoc,←mul_assoc,hmD]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge h) hm
    have hc : x^(q-1) ≤ R^(b-1) := by
      rw [rpow_def_of_pos hx0,rpow_def_of_pos hR0,exp_le_exp]
      linarith [logs]
    have hr : R^(b-1) ≤ upperProfile A x := by
      -- Only division by the right peak matters.
      rw [rpow_sub hR0,rpow_one]
      exact (div_le_div_of_nonneg_right hRC hR0.le).trans (later A hx0 hxR)
    calc
      x^q = x*x^(q-1) := by rw [rpow_sub hx0,rpow_one]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc.trans hr) hx0.le

theorem peak_growth (A : Set ℤ) {X : ℕ → ℝ} (hX : Tendsto X atTop atTop)
    (hmono : Monotone X) {b t : ℝ} (hb : 0<b) (hb1 : b<1) (ht : 0<t)
    (hstep : ∀ᶠ n in atTop, log (X (n+1)) ≤ t*log (X n))
    (hcount : ∀ᶠ n in atTop, (X n)^b ≤ (counting A (X n):ℝ)) :
    ∀ᶠ x : ℝ in atTop, x^rate b t ≤ x*upperProfile A x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hstep.and hcount).and (hX.eventually_gt_atTop 1))
  filter_upwards [eventually_ge_atTop (X N)] with x hx
  have ex : ∃ j : ℕ, x<X j := (hX.eventually_gt_atTop x).exists
  let j := Nat.find ex
  have hj : x<X j := Nat.find_spec ex
  have hNj : N<j := lt_of_not_ge fun h => (not_lt_of_ge ((hmono h).trans hx)) hj
  let n := j-1
  have hn : N≤n := by dsimp [n]; omega
  have hn' : n+1=j := by dsimp [n]; omega
  have hx' : X n≤x := le_of_not_gt (fun HH =>
    (not_le_of_gt (show n<j by omega)) (Nat.find_min' ex HH))
  exact between_peaks A hb hb1 ht (hN n hn).2 hx' (by rw [hn']; exact hj.le)
    (hN n hn).1.1 (hN n hn).1.2 (hN (n+1) (by omega)).1.2

/-- Holds for every real exponent below the exact optimum found by
balancing the two consecutive peaks. -/
theorem peak_profile (A : Set ℤ) {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (hmono : Monotone X)
    {b t : ℝ} (hb : 0<b) (hb1 : b≤1/2) (ht : 1≤t)
    (hstep : ∀ e>0, ∀ᶠ n in atTop, log (X (n+1)) ≤ (t+e)*log (X n))
    (hcount : ∀ e>0, ∀ᶠ n in atTop, (X n)^(b-e) ≤ (counting A (X n):ℝ)) :
    ∀ c<rate b t, ∀ᶠ x : ℝ in atTop, x^c ≤ x*upperProfile A x := by
  intro c hc
  have H : ContinuousAt (fun e : ℝ => rate (b-e) (t+e)) 0 := by
    have hden : b+(1-b)*t ≠ 0 := (add_pos hb (mul_pos (by linarith) (by linarith))).ne'
    unfold rate
    fun_prop (disch := simpa using hden)
  have he : ∀ᶠ e : ℝ in 𝓝 0, c < rate (b-e) (t+e) := H.tendsto.eventually
    (eventually_gt_nhds (by simpa using hc))
  obtain ⟨r,hr,rep⟩ := Metric.eventually_nhds_iff.mp he
  let e := min r b / 2
  have he0 : 0<e := by dsimp [e]; positivity
  have her : e<r := by have := min_le_left r b; dsimp [e]; linarith
  have heb : e<b := by have := min_le_right r b; dsimp [e]; linarith
  have hce := rep (show dist e 0<r by rw [Real.dist_eq,sub_zero,abs_of_pos he0]; exact her)
  have H' := peak_growth A hX hmono (show 0<b-e by linarith) (show b-e<1 by linarith)
    (show 0<t+e by linarith) (hstep e he0) (hcount e he0)
  filter_upwards [H',eventually_ge_atTop (1:ℝ)] with x hx hx1
  exact (rpow_le_rpow_of_exponent_le hx1 hce.le).trans hx

/-- Corollary 1.3's exact smoothing exponent for one Sidon source with
peaks at all the specified scales. -/
theorem peak_transfer {A S : Set ℤ} (hs : Good A) (hS : positiveSet S) (hd : nearFull S)
    {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (hmono : Monotone X)
    {b t : ℝ} (hb : 0<b) (hb1 : b≤1/2) (ht : 1≤t)
    (hstep : ∀ e>0, ∀ᶠ n in atTop, log (X (n+1)) ≤ (t+e)*log (X n))
    (hcount : ∀ e>0, ∀ᶠ n in atTop, (X n)^(b-e) ≤ (counting A (X n):ℝ)) :
    ∃ B ⊆ S, unbounded B ∧ Good B ∧ b/(b+(1-b)*t) ≤ lower B :=
  transfer_growth (peak_profile A hX hmono hb hb1 ht hstep hcount) hs hS (unbounded_of_nearFull hd) hd

end SidonTransfer.Exponents
