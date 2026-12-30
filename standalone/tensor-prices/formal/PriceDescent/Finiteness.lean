module

public import PriceDescent.Terminal

/-! Over any finite abelian p-group, one jointly local difference suffices
for a representative of finite degree. Thus the sequence of positive joint
orders is either everywhere infinite or finite with a zero tail. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {G H A : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]
variable {ι : Type*} [Nonempty ι]
variable {L : ι → G →+ H} {f : G → A}
variable [Fintype G] {p s r : ℕ} [hp : Fact p.Prime]

/-- A sufficiently deep augmentation power is divisible by p. -/
theorem integral_aug_primary (hcard : Fintype.card G = p^s) :
    ∃ n, aug ℤ G ^ n ≤ Ideal.span {(p : Table ℤ G)} := by
  have hspan : aug ℤ G = Ideal.span (Set.range (step ℤ : G → Table ℤ G)) := by
    apply le_antisymm
    · intro x hx
      refine aug_ind (P := fun y => y ∈ Ideal.span (Set.range (step ℤ : G → Table ℤ G)))
        (fun _ _ => add_mem) ?_ (fun v => Ideal.subset_span ⟨v,rfl⟩) hx
      intro a y hy
      rw [smul_unit]
      exact Ideal.mul_mem_left _ _ hy
    · exact Ideal.span_le.mpr (by rintro _ ⟨v,rfl⟩; exact step_mem _)
  rw [hspan]
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨v,rfl⟩
  refine ⟨p^s, Ideal.mem_span_singleton.mpr ?_⟩
  let _ : CharP (Table (ZMod p) G) p := by
    refine ⟨fun n => ?_⟩
    rw [← CharP.cast_eq_zero_iff (ZMod p) p]
    have h : (n : Table (ZMod p) G) = single 0 (n : ZMod p) := by
      rw [← mul_one (n : Table (ZMod p) G), ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul (ZMod p),one_def,smul_single',mul_one]
    rw [h]
    simp
  have hpt (n : ℕ) : pt (ZMod p) v ^ n = pt (ZMod p) (n • v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,succ_nsmul,pt_sum]
  have hz : modTable G p (step ℤ v ^ p^s) = 0 := by
    rw [map_pow,step,map_sub,map_one,modTable,pt,mapRingHom_single,map_one,
      ← pt,sub_pow_char_pow,hpt,← hcard,card_nsmul_eq_zero,pt_zero,one_pow,sub_self]
  obtain ⟨u,hu⟩ := mod_dvd _ hz
  exact ⟨u,by rwa [← nsmul_eq_mul]⟩

/-- The crude existence threshold need not be the optimal degree. The
argument uses only the group order to choose the power. -/
theorem integral_eventual_split (hcard : Fintype.card G = p^s) (r : ℕ) :
    ∃ n : ℕ, ∀ x ∈ aug ℤ G ^ n, (∀ i, push ℤ (L i) x = 0) →
      ∃ z : Table ℤ (Fin (r+1) → G), (∀ i, push ℤ (axes (r+1) (L i)) z = 0) ∧
        polar ℤ (r+1) z = x := by
  obtain ⟨n,hn⟩ := integral_aug_primary hcard
  refine ⟨n*(s*r),fun x hx hb => ?_⟩
  rw [pow_mul] at hx
  have h := pow_le_pow_left hn (s*r) hx
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,← Nat.cast_pow,pow_mul,
    ← hcard] at h
  obtain ⟨y,rfl⟩ := h
  rw [← nsmul_eq_mul] at hb ⊢
  apply correction_table
  intro i
  have h := hb i
  rw [map_nsmul] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ Fintype.card_pos.ne')

variable [Fintype ι] [IsDivisibleBy A ℕ]

theorem finite_of_joint_local (hcard : Fintype.card G = p^s)
    (hr : 0 < r) (hf : Local (fun i => axes r (L i)) (dd r f)) :
    ∃ n : ℕ, ∃ g, Local L g ∧ DegreeLT (n+1) (f-g) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨n,hs⟩ := integral_eventual_split (L := L) hcard d
  obtain ⟨g,hg,he⟩ := relative_degree_of_split L hs f hf
  exact ⟨n,g,hg,he.mono (Nat.le_succ n)⟩

/-- Finiteness at even a single positive order forces finiteness at
every positive order and eventual vanishing modulo local functions. -/
theorem joint_finite_iff (hcard : Fintype.card G = p^s) (hr : 0 < r) :
    (∃ n : ℕ, ∃ g, Local (fun i => axes r (L i)) g ∧ DegreeLT (n+1) (dd r f-g)) ↔
      ∃ n : ℕ, ∃ g, Local L g ∧ DegreeLT (n+1) (f-g) := by
  constructor
  · rintro ⟨n,h⟩
    exact finite_of_joint_local hcard (hr.trans_le (le_max_left _ _)) (joint_terminal_max hr h)
  · rintro ⟨n,h⟩
    exact ⟨n,original_to_joint r h⟩


theorem finite_iff_local_tail (hcard : Fintype.card G = p^s) :
    (∃ n : ℕ, ∃ g, Local L g ∧ DegreeLT (n+1) (f-g)) ↔
      ∃ n : ℕ, ∀ r : ℕ, n < r → Local (fun i => axes r (L i)) (dd r f) := by
  constructor
  · rintro ⟨n,g,hg,hf⟩
    refine ⟨n,fun r hr => ?_⟩
    exact joint_terminal (Nat.succ_pos 0) (by omega)
      (joint_first.mpr ⟨g,hg,hf.mono hr⟩)
  · rintro ⟨n,h⟩
    exact finite_of_joint_local hcard (Nat.succ_pos n) (h _ (Nat.lt_succ_self n))

end PhasePrices.Polar
