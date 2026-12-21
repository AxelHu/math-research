import CutOverlaps.NoRival
import CutOverlaps.RawUniform

/-! A rate criterion with no unspecified partitions. The two
entropy estimates refer to the actual components. The return
comparison is restricted to the positions before the last target. -/

noncomputable section
open MeasureTheory Filter Topology Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Components
open Slots

universe uA
variable {A : Type uA} {M ι : Type*} [Monoid M] [MetricSpace M] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A] {p : Process A}
    {ν : ι → Measure (Future A)} {ε η S c₀ : ℝ} {ℓ n K a D : ℕ}
    {f : A → M} {e : Ends p ν ε η}

def Estimates (f : A → M) (S : ℝ) (e : Ends p ν ε η)
    (ℓ : ℕ) (c₀ : ℝ) (n K : ℕ) (u : Scales K) (a : ℕ) : Prop :=
  let h := rawLength ℓ n
  let b := a*h
  let s := (K+1)*b
  let q := Q f u.c b
  let z := Z f u.c b s
  ∃ j : ℕ → ι,
    (∀ i, q.splits i → ∀ l, l+1 < 2^i →
      Nonempty (e.returnData q (productLabel f b) z a h K u.c j i l
        (fair A ℓ) (attenuation c₀) (chosen ℓ n) (surroundings ℓ n))) ∧
    (∀ i, q.splits i → Cells.entropy
      (ProbabilityTheory.cond p.law (e.keep b s (fun t => 2^t) (width u.c b) j i))
      univ (z i) (q.initial i s (2^i)) ≤ treeBound u.C u.profile u.c b i) ∧
    entropyOf p (q.reading 0) ≤ (S+u.err a) * (b:ℝ)

def Requirements (f : A → M) (S : ℝ) (e : Ends p ν ε η) (ℓ : ℕ) (c₀ : ℝ) : Prop :=
  ∃ᶠ n in atTop, ∃ᶠ K in atTop, ∃ u : Scales K,
    ∀ᶠ a in atTop, Estimates f S e ℓ c₀ n K u a

theorem to_input (lower : InverseBound f D) (hℓ : 0 < ℓ) (u : Scales K)
    (hm : Fintype.card A ≤ a) (big : 2 ≤ a) (hd : D ≤ a)
    (z : Estimates f S e ℓ c₀ n K u a) :
    Nonempty (Slots.Input.{_,_,_,uA} f S e (fair A ℓ) (attenuation c₀) n K u a) := by
  let b := a*rawLength ℓ n
  have hc : 0 < u.c := (Nat.succ_pos K).trans_le u.scale
  have long : a ≤ b := Nat.le_mul_of_pos_right a (raw_pos hℓ n)
  have hb : 0 < b := (by omega : 0 < a).trans_le long
  obtain ⟨m,stop⟩ := (terminal_Q f hc hb).exists
  obtain ⟨j,earlier,price,coarse⟩ := z
  refine ⟨⟨fun _ => Set (Word A b),Q f u.c b,m,Z f u.c b ((K+1)*b),j,stop,
    (fun i => resolves_Q _ _ _ _),?_,?_,coarse⟩⟩
  · intro i hi l hl
    exact all_positions e j lower hc u.scale (hm.trans long) (big.trans long)
      (hd.trans long) (Real.exp_pos _).le (earlier i ((Q f u.c b).active_strict m i hi)) hl
  · intro i hi
    exact price i ((Q f u.c b).active_strict m i hi)

theorem component_rate (lower : InverseBound f D) (hp : p.Positive) (hℓ : 0 < ℓ)
    (h₀ : 0 < c₀) (b : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (b j) k).real (R j)) (hε : 0 < ε)
    (geometry : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∀ d : Ends p (selected p b k R) ε η, Requirements f S d ℓ c₀) :
    rateOf f p ≤ S := by
  apply uniform_selection hp hℓ h₀ b k R hδ hm mass hε
  filter_upwards [geometry] with η g
  intro d
  refine (g d).mono fun n many => many.mono fun K u => ?_
  obtain ⟨u,given⟩ := u
  refine ⟨u,?_⟩
  filter_upwards [given,eventually_ge_atTop (Fintype.card A),eventually_ge_atTop 2,
    eventually_ge_atTop D] with a good large two high
  exact to_input lower hℓ u large two high good

end CutOverlaps.Components
