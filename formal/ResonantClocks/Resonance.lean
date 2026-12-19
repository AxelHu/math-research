import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! The resonance partition and the existence of synchronized returns.
The clock step uses a positive common denominator for all the rational
duration ratios in a finite class. -/

noncomputable section

namespace ResonantClocks.Resonance

/-- A positive rational proportionality of two durations. -/
def Ratio (x y : ℝ) : Prop := ∃ q : ℚ, 0<q ∧ x=(q:ℝ)*y

theorem Ratio.refl (x : ℝ) : Ratio x x := ⟨1,by decide,by simp⟩

theorem Ratio.symm {x y : ℝ} (h : Ratio x y) : Ratio y x := by
  obtain ⟨q,hq,e⟩ := h
  refine ⟨q⁻¹,inv_pos.mpr hq,?_⟩
  have hqr : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  rw [e,Rat.cast_inv,←mul_assoc,inv_mul_cancel₀ hqr,one_mul]

theorem Ratio.trans {x y z : ℝ} (h : Ratio x y) (h' : Ratio y z) : Ratio x z := by
  obtain ⟨q,hq,e⟩ := h
  obtain ⟨r,hr,e'⟩ := h'
  exact ⟨q*r,mul_pos hq hr,by rw [e,e',Rat.cast_mul,mul_assoc]⟩

private theorem exists_clock {A : Type*} [Fintype A] [Nonempty A] (ℓ : A → ℝ)
    (pos : ∀ a, 0<ℓ a) (Ratios : ∀ a b, Ratio (ℓ a) (ℓ b)) :
    ∃ h : ℝ, 0<h ∧ ∀ a, ∃ n : ℕ, 0<n ∧ ℓ a=(n:ℝ)*h := by
  classical
  let u : A := Classical.choice inferInstance
  choose q hq eq using fun a => Ratios a u
  let D : ℕ := ∏ a, (q a).den
  have hD : 0<D := Finset.prod_pos fun a _ => (q a).pos
  refine ⟨ℓ u/(D:ℝ),div_pos (pos u) (by exact_mod_cast hD),?_⟩
  intro a
  have dvd : (q a).den ∣ D :=
    Finset.dvd_prod_of_mem (fun b => (q b).den) (Finset.mem_univ a)
  obtain ⟨m,hm⟩ := dvd
  have hm₀ : 0<m := by by_contra! ee; rw [show m=0 by omega,mul_zero] at hm; omega
  have hnum : 0<(q a).num := by exact Rat.num_pos.mpr (hq a)
  have hnumN : 0<(q a).num.toNat := by omega
  refine ⟨(q a).num.toNat*m,mul_pos hnumN hm₀,?_⟩
  have hden : ((q a).den:ℝ)≠0 := by exact_mod_cast (q a).den_ne_zero
  have hmr : (m:ℝ)≠0 := by exact_mod_cast hm₀.ne'
  have hq' : (q a:ℝ) = ((q a).num:ℝ)/((q a).den:ℝ) := by
    exact_mod_cast (Rat.num_div_den (q a)).symm
  have hnumR : ((q a).num.toNat:ℝ)=(q a).num := by
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  rw [eq,hq',hm,Nat.cast_mul,Nat.cast_mul,hnumR]
  field_simp [hden,hmr]

/-- Two finite nonempty duration lists share a clock exactly when all
cross-list duration ratios are rational. -/
theorem cross_iff_clock {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (ℓ : A → ℝ) (k : B → ℝ) (hℓ : ∀ a, 0<ℓ a) (hk : ∀ b, 0<k b) :
    (∀ a b, Ratio (ℓ a) (k b)) ↔
    ∃ h : ℝ, 0<h ∧ (∀ a, ∃ n : ℕ, 0<n ∧ ℓ a=(n:ℝ)*h) ∧
      (∀ b, ∃ n : ℕ, 0<n ∧ k b=(n:ℝ)*h) := by
  constructor
  · intro cross
    let T : A⊕B → ℝ := Sum.elim ℓ k
    let a₀ : A := Classical.choice inferInstance
    let b₀ : B := Classical.choice inferInstance
    have Ratios (x y : A⊕B) : Ratio (T x) (T y) := by
      rcases x with a|b <;> rcases y with c|d
      · exact (cross a b₀).trans (cross c b₀).symm
      · exact cross a d
      · exact (cross c b).symm
      · exact (cross a₀ b).symm.trans (cross a₀ d)
    obtain ⟨h,hp,H⟩ := exists_clock T (by intro a; cases a <;> first | exact hℓ _ | exact hk _) Ratios
    exact ⟨h,hp,fun a => H (.inl a),fun b => H (.inr b)⟩
  · rintro ⟨h,_,H,K⟩ a b
    obtain ⟨n,hn,e⟩ := H a
    obtain ⟨m,hm,e'⟩ := K b
    refine ⟨(n:ℚ)/m,div_pos (by exact_mod_cast hn) (by exact_mod_cast hm),?_⟩
    rw [e,e',Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
    have hmr : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    field_simp

variable {I : Type*} {A : I → Type*} [∀ i,Nonempty (A i)]

/-- Same index, or a pair of factors having rational duration ratios. -/
def Comm (ℓ : ∀ i, A i → ℝ) (i j : I) : Prop :=
  i=j ∨ ∀ a b, Ratio (ℓ i a) (ℓ j b)

theorem comm_equivalence (ℓ : ∀ i, A i → ℝ) : Equivalence (Comm ℓ) where
  refl i := Or.inl rfl
  symm := by
    intro i j h
    rcases h with e|h
    · exact Or.inl e.symm
    · exact Or.inr fun a b => (h b a).symm
  trans := by
    intro i j k h h'
    rcases h with e|h
    · subst j; exact h'
    rcases h' with e|h'
    · subst k; exact Or.inr h
    let b : A j := Classical.choice inferInstance
    exact Or.inr fun a c => (h a b).trans (h' b c)

/-- Positive integers recording individual chosen durations can always
be synchronized by powers of the individual symbols. -/
theorem synchronized [Fintype I] (n : I → ℕ) (hn : ∀ i, 0<n i) :
    ∃ D : ℕ, 0<D ∧ ∃ k : I → ℕ, (∀ i, 0<k i) ∧ ∀ i, k i*n i=D := by
  classical
  let D : ℕ := ∏ i, n i
  have hD : 0<D := Finset.prod_pos (fun i _ => hn i)
  refine ⟨D,hD,fun i => ∏ j ∈ Finset.univ.erase i, n j, ?_,?_⟩
  · exact fun i => Finset.prod_pos (fun j _ => hn j)
  · intro i
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)

end ResonantClocks.Resonance
