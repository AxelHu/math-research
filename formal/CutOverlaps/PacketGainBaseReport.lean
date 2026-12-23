import CutOverlaps.PacketGainBaseScore
import CutOverlaps.PacketGainBaseLabel

/-! First hypothesis of the packet clock. The choice of c and
the subsequence depends only on the two prescribed marginals.
Choosing clocks, external marks and input record spaces afterwards
does not change the refinement budget. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


open Phase Filter

variable (o : Source K) {b δ : ℝ}

theorem stable_base (size : ℕ → ℕ) (grows : Tendsto size atTop atTop)
    {I J : ℕ → Type*} (hb : 0 < b) (target : ∀ n, S.Target n (p n))
    (r : ∀ i, ℕ → Scale.Support S (size i) → I i)
    (v : ∀ i, ℕ → Word o.A (o.data.copies b (size i)) → J i)
    (start : ℕ) (pos : 0 < δ) :
    ∃ c ≥ start, ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ d ≥ c, ∀ᶠ i in atTop,
        combined o S (p (size (j i))) (r (j i) d) (v (j i) d) -
          combined o S (p (size (j i))) (r (j i) c) (v (j i) c) ≤ δ * size (j i) := by
  let h := fun c i => combined o S (p (size i)) (r i c) (v i c)
  have bound (c : ℕ) : ∀ᶠ i in atTop, 0 ≤ h c i ∧
      h c i ≤ (Pressure.bits S.letters.card + (b+1)*logLetters o)*size i := by
    filter_upwards [grows.eventually (eventually_ge_atTop o.data.slots)] with i large
    exact combined_bound o hb large (target (size i)) (r i c) (v i c)
  obtain ⟨c,large,j,mono,bill⟩ := stable_accuracy h size grows start
    ((bound start).mono (fun _ h => h.1))
    (fun d => (bound d).mono (fun _ h => h.2)) pos
  exact ⟨c,large,j,mono,fun d hd => bill d (large.trans hd)⟩

variable (q : Source K) {n m : ℕ} {I J G : Type*}
    (u : q.A → Scale.Support S n) (π : q.A → Word o.A m)
    (g : q.A → G) {w : α → ℝ}

def Defines (q : Source K) {I : Type*} (v : q.A → I) (k : ℕ) : Prop :=
  ∀ a b, v a = v b → ∀ z ∈ Line.segment, dist (q.f a z) (q.f b z) ≤ period k

def Forward (q : Source K) {I : Type*} (L : q.A → I) (k : ℕ) (budget : ℝ) : Prop :=
  ∃ F : q.A → ℕ, Defines q F k ∧ entropy q.paths univ (symbol F) (symbol L) ≤ budget

theorem exact_forward {L : q.A → I} {k : ℕ} (diam : Defines q L k)
    (nn : 0 ≤ δ) : Forward q L k δ := by
  obtain ⟨F,eq⟩ := compress L
  refine ⟨F,fun a b h => diam a b ((eq a b).mp h),?_⟩
  rw [symbol_same eq,Dictionary.Shared.known q.paths
    (show (symbol L).refines (symbol L) from fun _ => Subset.rfl)]
  exact nn

theorem forward {k : ℕ} {r s : Scale.Support S n → I} {v t : Word o.A m → J}
    (law : ∀ x, q.ν.real (u ⁻¹' {x}) = Scale.law S n w x)
    (mp : MeasurePreserving π q.ν (marginal (bernoulli o.ν) m))
    (sr : ∀ x y, s x = s y → r x = r y) (tv : ∀ x y, t x = t y → v x = v y)
    (diam : Defines q (tripleLabel (s ∘ u) g (t ∘ π)) k)
    (bill : combined o S w s t - combined o S w r v ≤ δ) :
    Forward q (tripleLabel (r ∘ u) g (v ∘ π)) k δ := by
  obtain ⟨F,eq⟩ := compress (tripleLabel (s ∘ u) g (t ∘ π))
  refine ⟨F,fun a b h => diam a b ((eq a b).mp h),?_⟩
  rw [symbol_same eq,symbol_triple,symbol_triple]
  have fine₁ : (symbol (s ∘ u)).refines (symbol (r ∘ u)) :=
    fun _ _ h => sr _ _ h
  have fine₂ : (symbol (t ∘ π)).refines (symbol (v ∘ π)) :=
    fun _ _ h => tv _ _ h
  refine (label_cost q.paths fine₁ fine₂).trans (le_trans ?_ bill)
  change _ ≤ CollisionSum.entropy _ s + oldPrice o t - (CollisionSum.entropy _ r + oldPrice o v)
  rw [oldPrice,oldPrice,inserted_price o.ν q.ν mp,inserted_price o.ν q.ν mp,
    ←price_on_support q.ν u law s,←price_on_support q.ν u law r,
    ←symbol_price,←symbol_price]

end DistinctPressure.PacketGain
