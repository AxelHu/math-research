import ConditionalPowers.ClockComposition
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

/-! The exact frame and translation at a true ordinary clock stop.
The remaining delay is the original stop overshoot, and the
normalized frame scale is its exponential, not an average rate. -/
noncomputable section
namespace ConditionalPowers.ClockFrames
open Real Set Finset OrdinaryStop ClockComposition

variable {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def wordLinear (L : A→V→L[ℝ] V) : ℕ→(ℕ→A)→(V→L[ℝ] V)
  | 0,_ => ContinuousLinearMap.id ℝ V
  | n+1,z => (L (z 0)).comp (wordLinear L n (drop z 1))

def wordTranslation (L : A→V→L[ℝ] V) (b : A→V) : ℕ→(ℕ→A)→V
  | 0,_ => 0
  | n+1,z => b (z 0)+L (z 0) (wordTranslation L b n (drop z 1))

theorem affine_prefix_decomposition (L : A→V→L[ℝ] V) (b : A→V) (Z : (ℕ→A)→V)
    (hZ : ∀ z,Z z=b (z 0)+L (z 0) (Z (drop z 1)))
    (n : ℕ) (z : ℕ→A) :
    Z z=wordTranslation L b n z+wordLinear L n z (Z (drop z n)) := by
  induction n generalizing z with
  | zero =>
    have E : drop z 0=z := by
      funext i
      change z (0+i)=z i
      rw [zero_add]
    simp [wordTranslation,wordLinear,E]
  | succ n ih =>
    rw [hZ z,ih (drop z 1),wordLinear,wordTranslation,map_add,ContinuousLinearMap.comp_apply]
    have e : drop (drop z 1) n=drop z (n+1) := by
      funext i
      simp only [drop]
      congr 1
      omega
    rw [e]
    abel

theorem wordLinear_exact_scale (L : A→V→L[ℝ] V) (d : A→ℝ)
    (h : ∀ a v,‖L a v‖=exp (-d a)*‖v‖)
    (n : ℕ) (z : ℕ→A) (v : V) :
    ‖wordLinear L n z v‖=exp (-elapsed d z n)*‖v‖ := by
  induction n generalizing z with
  | zero => simp [wordLinear,elapsed]
  | succ n ih =>
    rw [wordLinear,ContinuousLinearMap.comp_apply,h,ih]
    have e : elapsed d z (n+1)=d (z 0)+elapsed d (drop z 1) n := by
      rw [Nat.add_comm n 1,elapsed_add]
      simp [elapsed]
    rw [e,neg_add,exp_add,mul_assoc]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem residual_bounds (d : A→ℝ) (z : ℕ→A) (delay time : ℝ) (N : ℕ)
    (hN : ∀ x,time-delay≤elapsed d x N) :
    let n := cutIndex d (time-delay) N hN z
    let r := delay+elapsed d z n-time
    0≤r ∧ (0<n → r<d (z (n-1))) ∧ (n=0 → r=delay-time) := by
  dsimp only
  let n := cutIndex d (time-delay) N hN z
  let r := delay+elapsed d z n-time
  have h := cutIndex_hits d (time-delay) N hN z
  change time-delay≤elapsed d z n at h
  change 0≤r ∧ (0<n → r<d (z (n-1))) ∧ (n=0 → r=delay-time)
  refine ⟨by unfold r; linarith only [h],?_ ,?_⟩
  · intro hn
    have hlt : n-1<n := by omega
    have hn' : ¬time-delay≤elapsed d z (n-1) := cut_before_not_hit d (time-delay) N hN z hlt
    have hPrev : elapsed d z (n-1)<time-delay := lt_of_not_ge hn'
    have e : elapsed d z n=elapsed d z (n-1)+d (z (n-1)) := by
      conv_lhs => rw [show n=n-1+1 by omega,elapsed,Finset.sum_range_succ]
      rfl
    change delay+elapsed d z n-time<d (z (n-1))
    rw [e]
    linarith only [hPrev]
  · intro hn
    change delay+elapsed d z n-time=delay-time
    rw [hn]
    simp [elapsed]

def normalizedFrame (L : A→V→L[ℝ] V) (Q : V→L[ℝ] V)
    (time delay : ℝ) (n : ℕ) (z : ℕ→A) : V→L[ℝ] V :=
  exp (time-delay) • Q.comp (wordLinear L n z)

theorem normalized_frame_exact (L : A→V→L[ℝ] V) (Q : V→L[ℝ] V)
    (d : A→ℝ) (hL : ∀ a v,‖L a v‖=exp (-d a)*‖v‖)
    (hQ : ∀ v,‖Q v‖=‖v‖) (time delay : ℝ) (n : ℕ) (z : ℕ→A) (v : V) :
    ‖normalizedFrame L Q time delay n z v‖=exp (-(delay+elapsed d z n-time))*‖v‖ := by
  rw [normalizedFrame,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    norm_smul_of_nonneg (exp_nonneg _),hQ,wordLinear_exact_scale L d hL,
    ←mul_assoc,←exp_add]
  congr 2
  ring

theorem normalized_stop_decomposition
    (L : A→V→L[ℝ] V) (b : A→V) (Z : (ℕ→A)→V)
    (hZ : ∀ z,Z z=b (z 0)+L (z 0) (Z (drop z 1))) (Q : V→L[ℝ] V)
    (d : A→ℝ) (delay time : ℝ) (N : ℕ)
    (hN : ∀ x,time-delay≤elapsed d x N) (z : ℕ→A) :
    let n := cutIndex d (time-delay) N hN z
    exp (-delay) • Q (Z z)=
      exp (-delay) • Q (wordTranslation L b n z)+
      exp (-time) • normalizedFrame L Q time delay n z (Z (drop z n)) := by
  dsimp only
  let n := cutIndex d (time-delay) N hN z
  change exp (-delay) • Q (Z z)=
    exp (-delay) • Q (wordTranslation L b n z)+
    exp (-time) • normalizedFrame L Q time delay n z (Z (drop z n))
  rw [affine_prefix_decomposition L b Z hZ n z,map_add,smul_add,
    normalizedFrame,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,smul_smul,←exp_add]
  congr 3
  ring

theorem affine_data_eq_of_prefix (L : A→V→L[ℝ] V) (b : A→V)
    (n : ℕ) (x y : ℕ→A) (h : ∀ i<n,x i=y i) :
    wordLinear L n x=wordLinear L n y ∧ wordTranslation L b n x=wordTranslation L b n y := by
  induction n generalizing x y with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h₀ : x 0=y 0 := h 0 (Nat.zero_lt_succ _)
    have h' (i : ℕ) (hi : i<n) : drop x 1 i=drop y 1 i := h (1+i) (by omega)
    obtain ⟨hL,hB⟩ := ih (drop x 1) (drop y 1) h'
    exact ⟨by rw [wordLinear,wordLinear,h₀,hL],
      by rw [wordTranslation,wordTranslation,h₀,hB]⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
def extendWord {N : ℕ} (pad : A) (w : Word A N) (i : ℕ) : A :=
    if h : i<N then w.2 ⟨i,h⟩ else pad

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem realized_word_agrees (d : A→ℝ) (t : ℝ) (N : ℕ)
    (hN : ∀ x,t≤elapsed d x N) (pad : A) (x : ℕ→A) :
    let w := stoppedWord d t N hN pad x
    ∀ i<w.1.val, extendWord pad w i=x i := by
  dsimp only
  intro i hi
  change i<cutIndex d t N hN x at hi
  have hN' := hi.trans_le (cutIndex_le d t N hN x)
  simp only [extendWord,dif_pos hN',stoppedWord,if_pos hi]

/-- The actual normalized frame and translation depend only on
the realized stopped word; no future letter is used to choose them. -/
theorem frame_via_realized_word
    (L : A→V→L[ℝ] V) (b : A→V) (Z : (ℕ→A)→V)
    (hZ : ∀ z,Z z=b (z 0)+L (z 0) (Z (drop z 1))) (Q : V→L[ℝ] V)
    (d : A→ℝ) (delay time : ℝ) (N : ℕ)
    (hN : ∀ x,time-delay≤elapsed d x N) (pad : A) (x : ℕ→A) :
    let w := stoppedWord d (time-delay) N hN pad x
    let n := w.1.val
    exp (-delay) • Q (Z x)=exp (-delay) • Q (wordTranslation L b n (extendWord pad w))+
      exp (-time) • normalizedFrame L Q time delay n (extendWord pad w) (Z (drop x n)) := by
  dsimp only
  let n := cutIndex d (time-delay) N hN x
  let w := stoppedWord d (time-delay) N hN pad x
  have E := normalized_stop_decomposition L b Z hZ Q d delay time N hN x
  have h (i : ℕ) (hi : i<n) : extendWord pad w i=x i :=
    realized_word_agrees d (time-delay) N hN pad x i hi
  obtain ⟨hx,hb⟩ := affine_data_eq_of_prefix L b n (extendWord pad w) x h
  change exp (-delay) • Q (Z x)=exp (-delay) • Q (wordTranslation L b n (extendWord pad w))+
    exp (-time) • normalizedFrame L Q time delay n (extendWord pad w) (Z (drop x n))
  rw [hb,normalizedFrame,hx]
  exact E

#print axioms affine_prefix_decomposition
#print axioms residual_bounds
#print axioms normalized_frame_exact
#print axioms normalized_stop_decomposition
#print axioms frame_via_realized_word
end ConditionalPowers.ClockFrames
