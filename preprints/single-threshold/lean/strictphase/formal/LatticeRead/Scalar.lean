import LatticeRead.Twice

/-! # Convergence at the positive end from an extremal subsequence -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Convex

variable {a : ℤ → ℝ}

def Bounded (a : ℤ → ℝ) := ∃ C : ℝ, ∀ᶠ n in atTop, |a n| ≤ C

lemma diminishing (h : ∀ n, 0 ≤ diff (diff a) n) (ha : Bounded a) : Antitone a := by
  have hm : Monotone (diff a) := monotone_int_of_le_succ fun n ↦ sub_nonneg.mp (h n)
  obtain ⟨C,hC⟩ := ha
  apply antitone_int_of_succ_le
  intro n
  by_contra! hu
  have hd : 0 < diff a n := sub_pos.mpr hu
  have hb : ∀ᶠ v : ℤ in atTop, (C - a n) / diff a n + n < (v:ℝ) :=
    tendsto_intCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨v,hv,hv',hn⟩ := (hb.and (hC.and (eventually_ge_atTop n))).exists
  have hs : (∑ _j ∈ Finset.Ico n v, diff a n) ≤
      ∑ j ∈ Finset.Ico n v, diff a (0+j) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [zero_add]
    exact hm (Finset.mem_Ico.mp hj).1
  rw [count hn,telescope _ hn,zero_add,zero_add] at hs
  have hg := (div_lt_iff₀ hd).mp (lt_sub_iff_add_lt.mpr hv)
  linarith only [hs,hg,(abs_le.mp hv').2]

lemma floor_bound (h : Antitone a) (ha : Bounded a) : BddBelow (range a) := by
  obtain ⟨C,hC⟩ := ha
  refine ⟨-C,?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨m,hm,he⟩ := (hC.and (eventually_ge_atTop n)).exists
  exact (abs_le.mp hm).1.trans (h he)

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ}

lemma smooth_bounded (w : Walk p m) (ha : Bounded a) : Bounded (smooth p m a) := by
  obtain ⟨C,hC⟩ := ha
  refine ⟨width p m * C,?_⟩
  have hh : ∀ᶠ n : ℤ in atTop, ∀ j ∈ taps m, |a (n+j.2.2)| ≤ C :=
    (Finset.eventually_all _).mpr fun j _ ↦
      (tendsto_atTop_add_const_right atTop j.2.2 tendsto_id).eventually hC
  filter_upwards [hh] with n hn
  rw [width,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [abs_mul,abs_of_pos (w.pos _)]
  exact mul_le_mul_of_nonneg_left (hn j hj) (w.pos _).le

lemma falling (w : Walk p m) (h : Submean p m a) (ha : Bounded a) :
    Antitone (smooth p m a) ∧ BddBelow (range (smooth p m a)) := by
  have hs := smooth_bounded w ha
  have hm := diminishing (convex w h) hs
  exact ⟨hm,floor_bound hm hs⟩

end Convex

section Peaks

variable {a : ℤ → ℝ}

lemma Bounded.above (ha : Bounded a) :
    IsBoundedUnder (· ≤ ·) atTop a := by
  obtain ⟨C,h⟩ := ha
  exact ⟨C,eventually_map.mpr (h.mono fun _ hx ↦ (abs_le.mp hx).2)⟩

lemma Bounded.below (ha : Bounded a) :
    IsBoundedUnder (· ≥ ·) atTop a := by
  obtain ⟨C,h⟩ := ha
  exact ⟨-C,eventually_map.mpr (h.mono fun _ hx ↦ (abs_le.mp hx).1)⟩

lemma peaks (ha : Bounded a) :
    ∃ v : ℕ → ℤ, Tendsto v atTop atTop ∧
      Tendsto (fun k ↦ a (v k)) atTop (𝓝 (limsup a atTop)) := by
  let M := limsup a atTop
  have hh (k : ℕ) : ∃ n : ℤ, (k:ℤ) ≤ n ∧ M - 1 / ((k:ℝ)+1) < a n := by
    have h : M - 1 / ((k:ℝ)+1) < M := sub_lt_self _ (by positivity)
    exact ((frequently_lt_of_lt_limsup ha.below.isCoboundedUnder_le h).and_eventually
      (eventually_ge_atTop (k:ℤ))).exists.imp fun n hn ↦ hn.symm
  choose v hv he using hh
  have hu : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_natCast_atTop_atTop
  refine ⟨v,hu,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro c hc
    have hl := tendsto_const_nhds (x := M) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at hl
    filter_upwards [hl.eventually_const_lt hc] with n hn
    exact hn.trans (he n)
  intro c hc
  exact hu.eventually (eventually_lt_of_limsup_lt hc ha.above)

end Peaks

section Force

variable {J Ω : Type*} {S : Finset J} {p : J → ℝ} {f : J → Ω → ℝ} {g : Ω → ℝ}
    {l : Filter Ω} {M : ℝ} {j : J}

lemma force (hj : j ∈ S) (hp : ∀ i ∈ S, 0 < p i)
    (hu : ∀ i ∈ S, ∀ r > M, ∀ᶠ n in l, f i n < r)
    (hs : ∀ n, g n ≤ ∑ i ∈ S, p i * f i n)
    (h : Tendsto g l (𝓝 ((∑ i ∈ S, p i) * M))) :
    Tendsto (f j) l (𝓝 M) := by
  refine tendsto_order.mpr ⟨?_,hu j hj⟩
  intro c hc
  let W := ∑ i ∈ S, p i
  have hw : 0 < W := Finset.sum_pos hp ⟨_,hj⟩
  have hpj := hp j hj
  let ε := p j * (M-c) / 2
  have he : 0 < ε := half_pos (mul_pos hpj (sub_pos.mpr hc))
  let d := ε / W
  have hd : 0 < d := div_pos he hw
  have hg : W * M - ε < W * M := sub_lt_self _ he
  have hl : ∀ᶠ n in l, ∀ i ∈ S, f i n < M+d :=
    (Finset.eventually_all _).mpr fun i hi ↦ hu i hi _ (lt_add_of_pos_right _ hd)
  filter_upwards [hl,h.eventually_const_lt hg] with n hn hgn
  have ha : p j * (M + d - f j n) ≤ W * (M + d) - g n := by
    calc
      _ ≤ ∑ i ∈ S, p i * (M + d - f i n) :=
        Finset.single_le_sum (f := fun i ↦ p i * (M+d-f i n))
          (fun i hi ↦ mul_nonneg (hp i hi).le (sub_nonneg.mpr (hn i hi).le)) hj
      _ ≤ _ := by
        simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
        exact sub_le_sub_left (hs n) _
  have hev : W*d = ε := mul_div_cancel₀ _ hw.ne'
  have hei : 2*ε = p j * (M-c) := mul_div_cancel₀ _ (by norm_num)
  by_contra! hn'
  nlinarith only [ha,hgn,hev,hei,mul_pos hpj hd,mul_le_mul_of_nonneg_left hn' hpj.le]

end Force

section Reach

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {a : ℤ → ℝ}

lemma propagate (w : Walk p m) {P : ℤ → Prop} (hP : P 0)
    (step : ∀ n, P n → ∀ i, P (n + m i)) (n : ℤ) : P n := by
  have many (x : ℤ) (hx : P x) (i : L) (u : ℤ) (hu : 0 ≤ u) : P (x+u*m i) := by
    induction u,hu using Int.le_induction with
    | base => simpa only [zero_mul,add_zero] using hx
    | succ u hu ih =>
      rw [add_mul,one_mul,← add_assoc]
      exact step _ ih i
  have back (x : ℤ) (hx : P x) (i : L) : P (x - m i) := by
    rcases le_total 0 (m i) with h|h
    · obtain ⟨j,hj⟩ := w.down
      have h₁ := many x hx i (-(m j)-1) (by omega)
      have h₂ := many _ h₁ j (m i) h
      rw [show x+( -(m j)-1)*m i+m i*m j=x-m i by ring] at h₂
      exact h₂
    obtain ⟨j,hj⟩ := w.up
    have h₁ := many x hx i (m j-1) (by omega)
    have h₂ := many _ h₁ j (-(m i)) (by omega)
    rw [show x+(m j-1)*m i+ -m i*m j=x-m i by ring] at h₂
    exact h₂
  have hn : n ∈ AddSubgroup.closure (range m) := w.span.symm ▸ AddSubgroup.mem_top n
  refine AddSubgroup.closure_induction_left (p := fun j _ ↦ P j) hP ?_ ?_ hn
  · rintro _ ⟨i,rfl⟩ x _ hx
    rw [add_comm]
    exact step x hx i
  · rintro _ ⟨i,rfl⟩ x _ hx
    rw [add_comm,← sub_eq_add_neg]
    exact back x hx i

end Reach

section Extremal

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {a : ℤ → ℝ}

lemma shifted_upper (ha : Bounded a) (k : ℤ) {c : ℝ} (hc : limsup a atTop < c) :
    ∀ᶠ n : ℤ in atTop, a (n+k) < c :=
  (tendsto_atTop_add_const_right atTop k tendsto_id).eventually
    (eventually_lt_of_limsup_lt hc ha.above)

theorem extremal (w : Walk p m) (h : Submean p m a) (ha : Bounded a)
    {v : ℕ → ℤ} (hv : Tendsto v atTop atTop)
    (he : Tendsto (fun i ↦ a (v i)) atTop (𝓝 (limsup a atTop))) (j : ℤ) :
    Tendsto (fun i ↦ a (v i + j)) atTop (𝓝 (limsup a atTop)) := by
  apply propagate w (P := fun j ↦
    Tendsto (fun i ↦ a (v i + j)) atTop (𝓝 (limsup a atTop))) _ _ j
  · simpa only [add_zero] using he
  intro k hk i
  have hf : Tendsto (fun n ↦ a (v n + k)) atTop (𝓝 ((∑ i, p i) * limsup a atTop)) := by
    rw [w.total,one_mul]
    exact hk
  let f := fun i n ↦ a (v n + k + m i)
  have hu : ∀ i ∈ Finset.univ, ∀ r > limsup a atTop, ∀ᶠ n in atTop, f i n < r := by
    intro u _ r hr
    simp only [f,add_assoc]
    exact hv.eventually (shifted_upper ha _ hr)
  have ht := force (Finset.mem_univ i) (fun u _ ↦ w.pos u) hu
    (fun n ↦ (h (v n + k))) hf
  simpa only [f,add_assoc] using ht

theorem smooth_limit (w : Walk p m) (h : Submean p m a) (ha : Bounded a) :
    Tendsto (smooth p m a) atTop (𝓝 (width p m * limsup a atTop)) := by
  obtain ⟨v,hv,he⟩ := peaks ha
  obtain ⟨hm,hb⟩ := falling w h ha
  have hl := tendsto_atTop_ciInf hm hb
  have ht : Tendsto ((smooth p m a) ∘ v) atTop (𝓝 (width p m * limsup a atTop)) := by
    rw [width,Finset.sum_mul]
    exact tendsto_finset_sum _ fun i _ ↦
      tendsto_const_nhds.mul (extremal w h ha hv he i.2.2)
  rw [← tendsto_nhds_unique (hl.comp hv) ht]
  exact hl

end Extremal

section Scalar

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {a : ℤ → ℝ}

theorem convergence (w : Walk p m) (h : Submean p m a) (ha : Bounded a) :
    Tendsto a atTop (𝓝 (limsup a atTop)) := by
  obtain ⟨i,hi⟩ := w.down
  let j : Σ _ : L, Σ _ : ℤ, ℤ := ⟨i,⟨-1,-1⟩⟩
  have hj : j ∈ taps m := Finset.mem_sigma.mpr ⟨Finset.mem_univ _,member hi⟩
  have he : Tendsto (fun n : ℤ ↦ a (n + -1)) atTop (𝓝 (limsup a atTop)) := by
    apply force (j := j) (S := taps m) (p := fun u ↦ p u.1)
      (f := fun u n ↦ a (n + u.2.2)) (g := smooth p m a)
    · exact hj
    · exact fun u _ ↦ w.pos u.1
    · exact fun u _ _ hr ↦ shifted_upper ha _ hr
    · exact fun _ ↦ le_rfl
    · exact smooth_limit w h ha
  have hv := he.comp (tendsto_atTop_add_const_right atTop (1:ℤ) tendsto_id)
  change Tendsto (fun n : ℤ ↦ a (n + 1 + -1)) atTop (𝓝 (limsup a atTop)) at hv
  simpa only [add_neg_cancel_right] using hv

theorem formula (w : Walk p m) (h : Submean p m a) (ha : Bounded a) :
    width p m * limsup a atTop = ⨅ n, smooth p m a n := by
  have hm := falling w h ha
  exact tendsto_nhds_unique (smooth_limit w h ha) (tendsto_atTop_ciInf hm.1 hm.2)

theorem recover (w : Walk p m) (h : Submean p m a) (ha : Bounded a) :
    Tendsto a atTop (𝓝 ((⨅ n, smooth p m a n) / width p m)) := by
  rw [← formula w h ha,mul_div_cancel_left₀ _ (width_pos w).ne']
  exact convergence w h ha

end Scalar

end LatticeRead
end
