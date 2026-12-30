module

public import PriceDescent.Finiteness

/-! Finite degree modulo local functions is equivalent to p-primary
torsion of the class. The phase itself may take values of infinite order. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Fintype ι] {p s n k r : ℕ}
variable {L : ι → G →+ H} {f : G → A}

/-- Representative of finite degree, without bounding the degree in advance. -/
def FiniteDegree (L : ι → G →+ H) (f : G → A) : Prop :=
  ∃ n : ℕ, ∃ g, Local L g ∧ DegreeLT (n+1) (f-g)

theorem Local.nsmul (hf : Local L f) (n : ℕ) : Local L (n • f) := by
  obtain ⟨h,hh⟩ := hf
  exact ⟨n • h,fun x => by simp only [Pi.smul_apply,hh,Finset.smul_sum]⟩

theorem Local.root [IsDivisibleBy A ℕ] (hf : Local L f) (hn : n ≠ 0) :
    ∃ g, Local L g ∧ n • g = f := by
  obtain ⟨h,hh⟩ := hf
  choose b hb using fun i y => IsDivisibleBy.exists_div (h i y) hn
  refine ⟨fun x => ∑ i, b i (L i x), ⟨b,fun _ => rfl⟩, ?_⟩
  funext x
  simp only [Pi.smul_apply, Finset.smul_sum,hb,hh]

theorem eval_nsmul_phase (f : G → A) (n : ℕ) : eval (n • f) = n • eval f := by
  apply eval_ext
  intro x
  simp

variable [Fintype G]

/-- Multiplication by the group order for each degree kills the difference
from the constant term. This direction uses no p-group hypothesis. -/
theorem DegreeLT.card_pow_constant (hf : DegreeLT (n+1) f) :
    Fintype.card G ^ n • f = fun _ => Fintype.card G ^ n • f 0 := by
  funext x
  have h : step ℤ x * weight ℤ G ^ n ∈ aug ℤ G ^ (n+1) := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul (step_mem _) (Ideal.pow_mem_pow weight_aug _)
  have hz := (degree_iff _).mp hf _ h
  rw [mul_weight (step_mem _) _,map_nsmul,step,← pt_zero,map_sub,
    eval_pt,eval_pt,smul_sub,sub_eq_zero] at hz
  exact hz

theorem local_card_pow_of_representative [Nonempty ι]
    (hf : ∃ g, Local L g ∧ DegreeLT (n+1) (f-g)) :
    Local L (Fintype.card G ^ n • f) := by
  obtain ⟨g,hg,hd⟩ := hf
  have he : Local L (Fintype.card G ^ n • (f-g)) := by
    rw [hd.card_pow_constant]
    exact Local.const _
  simpa only [smul_sub,sub_add_cancel] using he.add (hg.nsmul (Fintype.card G ^ n))

variable [hp : Fact p.Prime]

/-- One augmentation threshold works simultaneously at all p-power
levels and for all abelian targets. -/
theorem primary_degree_bound (hcard : Fintype.card G = p^s) :
    ∃ d : ℕ, ∀ k : ℕ, ∀ f : G → A, p^k • f = 0 → DegreeLT (d*k+1) f := by
  obtain ⟨d,hd⟩ := integral_aug_primary hcard
  refine ⟨d,fun k f hf => (degree_iff _).mpr ?_⟩
  intro x hx
  have hm := Ideal.pow_le_pow_right (I := aug ℤ G) (Nat.le_succ (d*k)) hx
  rw [pow_mul] at hm
  have hv := pow_le_pow_left hd k hm
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,← Nat.cast_pow] at hv
  obtain ⟨y,rfl⟩ := hv
  rw [← nsmul_eq_mul,map_nsmul,← LinearMap.smul_apply,← eval_nsmul_phase,hf]
  have hzero : eval (0 : G → A) = 0 := eval_ext fun _ => rfl
  rw [hzero,LinearMap.zero_apply]

variable [IsDivisibleBy A ℕ]

/-- A local multiple can first be divided locally. The resulting
representative has p-power-torsion values, and hence finite degree. -/
theorem finite_of_primary (hcard : Fintype.card G = p^s)
    (hf : Local L (p^k • f)) : FiniteDegree L f := by
  obtain ⟨g,hg,he⟩ := hf.root (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨d,hd⟩ := primary_degree_bound (A := A) hcard
  exact ⟨d*k,g,hg,hd _ _ (by rw [smul_sub,he,sub_self])⟩

variable [Nonempty ι]

theorem finite_iff_primary (hcard : Fintype.card G = p^s) :
    FiniteDegree L f ↔ ∃ k : ℕ, Local L (p^k • f) := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨s*n,?_⟩
    rw [pow_mul,← hcard]
    exact local_card_pow_of_representative h
  rintro ⟨k,h⟩
  exact finite_of_primary hcard h

theorem joint_finite_iff_primary (hcard : Fintype.card G = p^s) (hr : 0 < r) :
    FiniteDegree (fun i => axes r (L i)) (dd r f) ↔ ∃ k : ℕ, Local L (p^k • f) :=
  (joint_finite_iff hcard hr).trans (finite_iff_primary hcard)

end PhasePrices.Polar
