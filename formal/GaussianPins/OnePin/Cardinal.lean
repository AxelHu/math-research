import GaussianPins.OnePin.Switch

/-! Both one-digit transitions hold on the whole cardinality range
with the same dense Gδ of exceptional directions. -/
noncomputable section
namespace OnePin
open GaussianPins GaussianPins.Thin ExactPins MeasureTheory Measure Set
open scoped NNReal ENNReal

variable {m r M t : ℕ} {b : ℂ}

lemma family_exists (h : Fits m r M) (hcap : M≤capacity r)
    (hb : ‖b‖=25*(m:ℝ)) (hl : lattice b) (hr : residue b) :
    ∃ f : Family, f.p.b=b ∧ f.p.N=25*(m:ℝ) ∧ f.p.size=M := by
  obtain ⟨hw,hs,hlo,hhi⟩ := h
  let p : Plan := ⟨m,r,M-count m H,b,hw,hs,by omega,by omega,hb,hl,hr⟩
  have hc : p.size=M := Nat.add_sub_of_le (show count m H≤M by omega)
  exact ⟨⟨p,hc.le.trans hcap⟩,rfl,rfl,hc⟩

def ThreePairs (G : Set Circle) (b : ℂ) (M : ℕ) (s : ℝ≥0) :=
  Matched G b M s ∧ ByLength G b M s ∧ ByInterior G b M s

lemma three (f : Family) {s : ℝ≥0} (hs : 0<s) (he : f.p.N^(s:ℝ)=f.p.size) :
    ThreePairs directions f.p.b f.p.size s := by
  refine ⟨?_,f.switches hs he⟩
  obtain ⟨r,u,d,e,A,B,μ,ν,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := f.p.matched hs he
  exact ⟨r,u,d,e,A,B,μ,ν,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,
    fun v hv => h₁₀ v hv.1,h₁₁⟩

lemma canonical_family (h : Admissible t M) :
    ∃ f : Family, f.p.b=baseOf t ∧ f.p.N=(5:ℝ)^t ∧ f.p.size=M := by
  have ht := h.1
  have hc : M≤capacity (5^(t-19)) := by
    apply h.2.2.trans
    rw [mul_comm 2,pow_mul]
    unfold capacity
    nlinarith
  have hn := power_norm (t:=t) (by omega)
  obtain ⟨f,hb,he,hs⟩ := family_exists (interval_fits h) hc hn
    (base_lattice t) (base_residue (by omega))
  exact ⟨f,hb,he.trans (hn.symm.trans (ExactPins.base_norm t)),hs⟩

theorem cardinal (h : Admissible t M) :
    ∃ s : ℝ≥0, 1<s ∧ s<2 ∧ (s:ℝ)=Real.log M/Real.log ((5:ℝ)^t) ∧
      ThreePairs directions (baseOf t) M s := by
  obtain ⟨s,hl,hu,he,_⟩ := interval_matched h
  obtain ⟨f,hb,hn,hm⟩ := canonical_family h
  have ht : 0<t := by have := h.1; omega
  have hN : 1<(5:ℝ)^t := one_lt_pow₀ (by norm_num) ht.ne'
  have hM : 0<(M:ℝ) := by
    exact_mod_cast (show 0<M from lt_of_lt_of_le (by positivity) h.2.1)
  have hp : f.p.N^(s:ℝ)=f.p.size := by
    rw [hn,hm,Real.rpow_def_of_pos (zero_lt_one.trans hN),he]
    rw [mul_div_cancel₀ _ (Real.log_pos hN).ne',Real.exp_log hM]
  exact ⟨s,hl,hu,he,by rw [←hb,←hm]; exact three f (zero_lt_one.trans hl) hp⟩

theorem exact_size_switches :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧ ∀ t M : ℕ,
      19≤t → 5^(t+15)≤M → M≤5^(2*(t-19)) →
      ∃ s : ℝ≥0, 1<s ∧ s<2 ∧ (s:ℝ)=Real.log M/Real.log ((5:ℝ)^t) ∧
        ThreePairs G ((⟨3,4⟩:ℂ)^t) M s :=
  ⟨directions,residual.1,residual.2,fun _ _ ht hl hu => cardinal ⟨ht,hl,hu⟩⟩

theorem rational_switches :
    ∃ G : Set Circle, IsGδ G ∧ Dense G ∧ ∀ p q k : ℕ, q<p → p<2*q → 38≤k →
      ∃ s : ℝ≥0, 1<s ∧ s<2 ∧ (s:ℝ)=(p:ℝ)/q ∧
        ThreePairs G ((⟨3,4⟩:ℂ)^(q*k)) (5^(p*k)) s := by
  refine ⟨directions,residual.1,residual.2,?_⟩
  intro p q k h₁ h₂ hk
  obtain ⟨s,hl,hu,he,h⟩ := cardinal (rational_window h₁ h₂ hk)
  refine ⟨s,hl,hu,?_,h⟩
  have hq : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hk' : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hl' : 0<Real.log 5 := Real.log_pos (by norm_num)
  rw [he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow]
  push_cast
  field_simp

end OnePin
