import OrbitImages.Flags.Envelope
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Finite.Prod
import Mathlib.Order.Interval.Finset.Nat

/-! A low-rank supporting contact exists even for infinitely many
fixed subspaces: the pair of integer ranks takes only finitely many values. -/

open Set

namespace OrbitFlags

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}
  (s : Sym r ι)

theorem contact (v : L) {k : ℝ} (hk : 0 < k) (d : ℝ) (h0 : r.val ⊥ = 0) :
    ∃ a t, s.Fixed a ∧ r.dim a < k ∧ r.dim (v ⊓ a) = d + t * (r.dim a - k) ∧
      ∀ x, s.Fixed x → r.dim x < k → r.dim (v ⊓ x) ≤ d + t * (r.dim x - k) := by
  let pairs := {p : ℕ × ℕ | ∃ x, s.Fixed x ∧ r.dim x < k ∧
    p = (r.val x, r.val (v ⊓ x))}
  have hf : pairs.Finite := by
    apply ((finite_Iic (r.val ⊤)).prod (finite_Iic (r.val ⊤))).subset
    rintro _ ⟨x,_,_,rfl⟩
    exact ⟨r.strict.monotone le_top,r.strict.monotone le_top⟩
  have hn : pairs.Nonempty := ⟨_, ⊥, s.bot, by simpa [Rank.dim,h0] using hk, rfl⟩
  let slope (p : ℕ × ℕ) := (d - (p.2 : ℝ)) / (k - (p.1 : ℝ))
  obtain ⟨p, ⟨a,ha,hak,rfl⟩, hm⟩ := Set.exists_min_image pairs slope hf hn
  let t := slope (r.val a, r.val (v ⊓ a))
  refine ⟨a,t,ha,hak,?_,?_⟩
  · have he : t * (k - r.dim a) = d - r.dim (v ⊓ a) :=
      div_mul_cancel₀ _ (sub_pos.mpr hak).ne'
    linarith
  · intro x hx hxk
    have ht : t ≤ (d - r.dim (v ⊓ x)) / (k - r.dim x) := hm _ ⟨x,hx,hxk,rfl⟩
    linarith [(le_div_iff₀ (sub_pos.mpr hxk)).1 ht]

end OrbitFlags
