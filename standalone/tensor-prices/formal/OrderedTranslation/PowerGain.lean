module

public import OrderedTranslation.Coefficients
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

/-!
# Sharp power gain

Induct on the gain, not on the class of a nilpotent quotient. A
sequence of weight r-1 vanishing at 0 and 1 has every intermediate
Newton factor in level r+1 or deeper. Thus one more power gain costs
only the previous uniform gain. The product argument uses weight r-1
for all three geometric progressions.
-/

namespace OrderedPhases.Calculus

open scoped commutatorElement
open Newton

variable {G : Type*} [Group G] {p : ℕ}

def Gain (G : Type*) [Group G] (p t : ℕ) :=
  ∀ r, 1 ≤ r → ∀ x ∈ level G r, x^p ∈ level G (r+t)

def Generated (G : Type*) [Group G] (p : ℕ) :=
  ∀ U : Subgroup G, (∀ x : G, x^p = 1 → x ∈ U) → U = ⊤

theorem gain_sequence (hp : p.Prime) {r t : ℕ} (ht : t+1 ≤ p-1)
    (ih : Gain G p t) {f : ℕ → G} (hf : Weight next r f)
    (h₀ : f 0 = 1) (h₁ : f 1 = 1) : f p ∈ level G (r+1+(t+1)) := by
  have h := coefficient (MonoidHom.id G) f hf (p+1)
  rw [← expansion f (p+1) p (Nat.lt_succ_self _), evaluate]
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  have hi := index_lt f _ _ hd
  have hg : d.2 ∈ level G (r+d.1) := h _ hd
  by_cases hl : d.1 ≤ 1
  · rw [first_terms h₀ _ _ hd hl]
    obtain ht'|ht' : d.1 = 0 ∨ d.1 = 1 := by omega
    · rw [ht',h₀,one_pow]; exact Subgroup.one_mem _
    rw [ht',h₁,one_pow]; exact Subgroup.one_mem _
  by_cases he : d.1 = p
  · exact Subgroup.pow_mem _ (level_mono (by omega : r+1+(t+1) ≤ r+d.1) hg) _
  obtain ⟨a,ha⟩ := hp.dvd_choose_self (by omega : d.1 ≠ 0) (by omega)
  rw [ha,pow_mul]
  exact Subgroup.pow_mem _ (level_mono (by omega : r+1+(t+1) ≤ r+d.1+t)
    (ih _ (by omega) _ hg)) _

theorem gain (hp : p.Prime) (gen : Generated G p) {t : ℕ} (ht : t ≤ p-1) :
    Gain G p t := by
  induction t with
  | zero => exact fun r _ x hx => Subgroup.pow_mem _ hx _
  | succ t ih =>
    have hg := ih (by omega)
    rintro (_|r) hr
    · omega
    let D := level G (r+1+(t+1))
    let U : Subgroup G :=
      { carrier := {x | x ∈ level G (r+1) ∧ x^p ∈ D}
        one_mem' := ⟨Subgroup.one_mem _,by rw [one_pow]; exact D.one_mem⟩
        inv_mem' := by
          intro x hx
          refine ⟨Subgroup.inv_mem _ hx.1,?_⟩
          rw [inv_pow]
          exact D.inv_mem hx.2
        mul_mem' := by
          intro x y hx hy
          have hxy := (level G (r+1)).mul_mem hx.1 hy.1
          refine ⟨hxy,?_⟩
          have hw := ((weight_power hxy).mul (weight_power hy.1).inv).mul
            (weight_power hx.1).inv
          have h := gain_sequence hp ht hg hw (by simp) (by simp)
          change (x*y)^p * (y^p)⁻¹ * (x^p)⁻¹ ∈ D at h
          exact (D.mul_mem_cancel_right (D.inv_mem hy.2)).mp
            ((D.mul_mem_cancel_right (D.inv_mem hx.2)).mp h) }
    suffices level G (r+1) ≤ U from fun _ hx => (this hx).2
    have nU : U.Normal := by
      constructor
      intro x hx y
      refine ⟨(inferInstance : (level G (r+1)).Normal).conj_mem _ hx.1 _,?_⟩
      rw [conj_pow]
      exact (inferInstance : D.Normal).conj_mem _ hx.2 _
    cases r with
    | zero =>
      rw [gen U (fun x hx => ⟨Subgroup.mem_top _,by rw [hx]; exact D.one_mem⟩)]
      exact le_top
    | succ r =>
      change lowerCentralSeries G (r+1) ≤ U
      rw [central_step]
      apply Subgroup.commutator_le.mpr
      intro g _ y hy
      let π := QuotientGroup.mk' U
      have eq (x : G) : x ∈ (Subgroup.centralizer {π y}).comap π ↔ ⁅x,y⁆ ∈ U := by
        rw [Subgroup.mem_comap,Subgroup.mem_centralizer_singleton_iff,
          ← QuotientGroup.eq_one_iff]
        change _ ↔ π ⁅x,y⁆ = 1
        rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
        rfl
      suffices (Subgroup.centralizer {π y}).comap π = ⊤ by
        exact (eq g).mp (by rw [this]; exact Subgroup.mem_top _)
      apply gen
      intro x hx
      rw [eq]
      have hbr : ⁅x,y⁆ ∈ level G (r+1+1) := by
        change ⁅x,y⁆ ∈ lowerCentralSeries G (r+1)
        rw [central_step]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hy
      refine ⟨hbr,?_⟩
      have hw := ((weight_power (b := 0) (g := x) (Subgroup.mem_top _)).br
        (weight_const next (i := r+1) hy))
      rw [Nat.zero_add] at hw
      have hf := hw.mul (weight_power hbr).inv
      have hz := gain_sequence hp ht hg hf (by simp [commutatorElement_def])
        (by simp [commutatorElement_def])
      change ⁅x^p,y⁆ * (⁅x,y⁆ ^ p)⁻¹ ∈ D at hz
      rw [hx,commutatorElement_one_left,one_mul] at hz
      exact D.inv_mem_iff.mp hz

end OrderedPhases.Calculus

namespace OrderedPhases.Translation

open Calculus

theorem generated (p : ℕ) [NeZero p] : Generated (Ambient (ZMod p)) p := by
  intro U h
  have hn : N (ZMod p) ≤ U := by
    apply kernel_le
    intro s
    rw [show u s = B s * (A s)⁻¹ by simp [B]]
    exact U.mul_mem (h _ (cyclic_powers B_add _)) (U.inv_mem (h _ (cyclic_powers A_add _)))
  apply top_unique
  intro g _
  obtain ⟨k,y,hy,rfl⟩ := (cyclic p).decompose g
  rw [← A_nat]
  exact U.mul_mem (hn hy) (h _ (cyclic_powers A_add _))

theorem power_gain (p : ℕ) [Fact p.Prime] : Gain (Ambient (ZMod p)) p (p-1) :=
  gain Fact.out (generated p) le_rfl

end OrderedPhases.Translation
