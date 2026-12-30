module

public import PriceInfinite.Unbounded
public import PriceAttain.Staircase

/-! One fixed connected readout list supports all finite staircases
up to the requested cutoff and also the infinite profile. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Attain

open PhasePrices.Polar PhasePrices.Spectrum
open scoped Classical

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {L : ι → G →+ H} {f : G → UnitAddCircle} {h : ℕ → ℕ}
variable {K : Type*} [Field K] [Fintype K]
variable {p a m R : ℕ} [hp : Fact p.Prime] [NeZero a]

theorem Profile.not_local (hf : Profile L f h) (hh : 0 < h 1) : ¬ Local L f := by
  intro hl
  apply hh.not_ge
  apply (hf 1 Nat.zero_lt_one).minimal
  exact joint_first.mpr ⟨f,hl,by rw [sub_self]; exact zero_degree _⟩

theorem through_two (hR : 2 ≤ R) : Through p a m R (plateau 2 2) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    simp only [plateau]
    split_ifs <;> omega
  · intro j hj ht
    have hj2 : j = 2 := by
      simp only [plateau] at ht
      split_ifs at ht <;> omega
    subst j
    exact ⟨le_rfl,le_rfl,Nat.ModEq.refl _,Or.inl ((strict_upper hp.out.pos a).id_le 2)⟩
  intro j hj
  exact ite_eq_right (by omega)

variable [CharP K p]

/-- The same list works at every alphabet size. Each irrational spike
works at every site, without choosing its weight to fit the list.
A cutoff below two can be raised internally to include the product witness. -/
theorem staircase_with_infinity (ha : Fintype.card K = p^a) (R : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (S : Finset (Y → K)),
      2 ≤ Module.finrank K (Y → K) ∧
      (∀ j : S, row j.val ≠ 0) ∧
      (∀ i j : S, ∀ z : K, row i.val = z • row j.val → i = j) ∧
      Submodule.span K (Set.range (fun i : S => row i.val)) = ⊤ ∧
      Frame S ∧ Connected S ∧ FullField S ∧
      ∀ (m : ℕ), 0 < m →
        (∀ h : ℕ → ℕ, Through p a m R h →
          ∃ f : (Fin m → Y → K) → UnitAddCircle,
            (∀ x, p • f x = 0) ∧ Profile (readings m S) f h) ∧
        (∀ b : Fin m → Y → K, ∀ u : ℝ, Irrational u →
          InfiniteProfile (readings m S) (spike b (u : UnitAddCircle))) ∧
        (∀ b : Fin m → Y → K, ∀ t : UnitAddCircle, ∀ r : ℕ, 0 < r →
          (FiniteDegree (fun i => axes r (readings m S i)) (dd r (spike b t)) ↔
            ∃ k : ℕ, addOrderOf t = p^k)) ∧
        (∀ b : Fin m → Y → K, ∀ n : ℕ, ∃ t : UnitAddCircle,
          FiniteDegree (readings m S) (spike b t) ∧
          ∀ r : ℕ, 0 < r → r ≤ n+1 →
            ¬ AtMost (fun i => axes r (readings m S i)) (dd r (spike b t)) n) := by
  obtain ⟨Y,hY,S,hy,hz,he,hd,hframe,hc,hfield,hs⟩ := staircase_attainment ha (max 2 R)
  refine ⟨Y,hY,S,hy,hz,he,hd,hframe,hc,hfield,fun m hm => ?_⟩
  obtain ⟨_,hstar⟩ := hframe.2
  let _ : Nonempty S := Finset.nonempty_coe_sort.mpr hstar.nonempty
  have hcard : Fintype.card (Fin m → Y → K) = p^(a * Fintype.card Y * m) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ha,pow_mul,pow_mul]
  obtain ⟨f,_,hf⟩ := hs m _ hm (through_two (le_max_left _ _))
  have hn : ¬ Local (readings m S) f := hf.not_local (by decide)
  refine ⟨?_,fun b _ hu => irrational_spike hcard hn b hu,
    fun b t _ hr => joint_finite_spike_iff_order hcard hn b t hr,?_⟩
  · intro h hh
    exact hs m h hm ⟨hh.1,hh.2.1,fun j hj => hh.2.2 _ ((le_max_right _ _).trans_lt hj)⟩
  intro b n
  obtain ⟨hfin,_,hhigh⟩ := high_finite_spike hcard hn b n
  exact ⟨_,hfin,hhigh⟩

end PhasePrices.Attain
