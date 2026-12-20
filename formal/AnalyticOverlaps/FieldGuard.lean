import AnalyticOverlaps.FieldCircuit

/-!
# Exact readings of every tracked step on a smaller invariant domain
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω L D J : Set ℂ}
variable {w : List (ℂ → ℂ)} {N m : ℕ} {c : Encoding ι} {ε : ℝ}

def Executed (D : Set ℂ) (φ : ι → ℂ → ℂ) (J : Set ℂ)
    (c : Encoding ι) (w : List (ℂ → ℂ)) (N : ℕ) : Prop :=
  LeftInvOn ((run (w.reverse.map c.back))^[N]) ((run w)^[N]) J ∧
  ∀ x ∈ J, Walk D φ (copies (c.forward w) N) x ((run w)^[N] x) ∧
    Walk D φ (copies (c.backward w) N) ((run w)^[N] x) x

theorem Encoding.Valid.execute (hv : c.Valid Ω φ L ε m w) (hd : D ⊆ L)
    (hφ : ∀ i, Branch D (φ i)) (hi : ∀ i, InjOn (φ i) D) (hJ : J ⊆ D)
    (hguard : ∀ n : ℕ, n < N → ∀ u v, w = u ++ v → ∀ x ∈ J, run u ((run w)^[n] x) ∈ D) :
    Executed D φ J c w N := by
  constructor
  · intro x hx
    exact (hv.repeat_read (N := N) (x := x) hd hφ hi (hJ hx)
      (fun n hn u v he => hguard n hn u v he x hx)).2.2
  intro x hx
  obtain ⟨hf, hb, _⟩ := hv.repeat_read (N := N) (x := x) hd hφ hi (hJ hx)
    (fun n hn u v he => hguard n hn u v he x hx)
  exact ⟨hf, hb⟩

end AnalyticOverlaps.Field
