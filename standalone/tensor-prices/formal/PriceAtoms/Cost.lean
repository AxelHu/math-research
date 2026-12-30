module

public import PriceAtoms.Support

/-! # The infimum of all certified costs -/

@[expose] public section
namespace PhasePrices

open Real

noncomputable section

variable {T : Type*} [CommMonoid T]

def atomicCost (S : Model T) (M : Submonoid T) (f : M → ℝ) (x : T) : ℝ :=
  sInf {a | Cert S M f x a}

variable {S : Model T} {M : Submonoid T} {f : M → ℝ} {L : M → T → ℝ}
variable {x y z : T} {a : ℝ}

theorem Cert.cost_le (h : Cert S M f x a) : atomicCost S M f x ≤ a :=
  csInf_le (s := {b | Cert S M f x b}) ⟨0,fun _ hb => (Cert.pos hb).le⟩ h

theorem AtomicCover.le_cost (ha : AtomicCover S M f) (h : ∀ b, Cert S M f x b → a ≤ b) :
    a ≤ atomicCost S M f x :=
  le_csInf (s := {b | Cert S M f x b}) (ha x) (fun b hb => h b hb)

theorem AtomicCover.support (ha : AtomicCover S M f) (hs : AtomSupport S M L)
    (hc : AtomComparison f L) (u : M) (x : T) :
    exp (f u) * L u x ≤ atomicCost S M f x :=
  ha.le_cost fun _ h => h.support hs hc u

theorem AtomicCover.atom (ha : AtomicCover S M f) (hs : AtomSupport S M L)
    (hc : AtomComparison f L) (u : M) : atomicCost S M f u = exp (f u) := by
  apply le_antisymm (Cert.cost_le (.atom u))
  simpa only [hs.self,mul_one] using ha.support hs hc u u

theorem AtomicCover.lower (ha : AtomicCover S M f) (hf : AdditivePrice f)
    (hs : AtomSupport S M L) (hc : AtomComparison f L) (x : T) :
    exp (S.lower x) ≤ atomicCost S M f x :=
  ha.le_cost fun _ h => h.lower hf hs hc

theorem AtomicCover.pos (ha : AtomicCover S M f) (hf : AdditivePrice f)
    (hs : AtomSupport S M L) (hc : AtomComparison f L) (x : T) :
    0 < atomicCost S M f x :=
  lt_of_lt_of_le (exp_pos _) (ha.lower hf hs hc x)

theorem AtomicCover.mono (ha : AtomicCover S M f) (h : S.step x y) :
    atomicCost S M f y ≤ atomicCost S M f x :=
  ha.le_cost fun _ hx => (Cert.step h hx).cost_le

theorem AtomicCover.scale (ha : AtomicCover S M f) (r : ℝ) (x : T) :
    atomicCost S M f (S.scale r x) = exp r * atomicCost S M f x := by
  apply le_antisymm
  · rw [mul_comm, ← div_le_iff₀ (exp_pos _)]
    apply ha.le_cost
    intro a hx
    rw [div_le_iff₀ (exp_pos _),mul_comm a]
    exact (Cert.scale r hx).cost_le
  · apply ha.le_cost
    intro a hx
    have he := (Cert.unscale r hx).cost_le
    rwa [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm _ (exp r)] at he

theorem AtomicCover.tri (ha : AtomicCover S M f) (h : S.sum x y z) :
    atomicCost S M f z ≤ atomicCost S M f x + atomicCost S M f y := by
  rw [← sub_le_iff_le_add]
  apply ha.le_cost
  intro a hx
  rw [sub_le_iff_le_add,add_comm a,← sub_le_iff_le_add]
  apply ha.le_cost
  intro b hy
  rw [sub_le_iff_le_add,add_comm b]
  exact (Cert.sum h hx hy).cost_le

theorem AtomicCover.mul (ha : AtomicCover S M f) (hf : AdditivePrice f)
    (hpos : 0 < atomicCost S M f y) :
    atomicCost S M f (x*y) ≤ atomicCost S M f x * atomicCost S M f y := by
  rw [← div_le_iff₀ hpos]
  apply ha.le_cost
  intro a hx
  rw [div_le_iff₀ hpos,mul_comm a,← div_le_iff₀ hx.pos]
  apply ha.le_cost
  intro b hy
  rw [div_le_iff₀ hx.pos,mul_comm b]
  exact (hx.mul hy hf).cost_le

end
end PhasePrices
