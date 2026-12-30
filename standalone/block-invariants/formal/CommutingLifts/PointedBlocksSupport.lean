module
public import CommutingLifts.PointedBlocksFixedPart

/-!
# Support of the local terms and the aggregate leading coefficient
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Support

variable {A B : Type*} [PartialOrder A] [PartialOrder B] [Fintype A]

/-- Weight for each subgroup, before dividing by the order of the acting group.
In the application this is the normalizer order times a fixed dimension. -/
def mass (c : A → B) (w : B → A → ℕ) (P : A) :=
  ∑ Q, if P ≤ Q then w (c P) Q else 0

omit [Fintype A] in
theorem triple {c : A → B} {d : B → A} (gc : ∀ x y, y ≤ c x ↔ x ≤ d y)
    (P : A) : c (d (c P)) = c P := by
  have h : P ≤ d (c P) := (gc _ _).mp le_rfl
  exact le_antisymm ((gc _ _).mpr (h.trans ((gc _ _).mp le_rfl))) ((gc _ _).mpr le_rfl)

/-- Central control makes any nonzero term closed under double centralizers. -/
theorem closed {c : A → B} {d : B → A} {w : B → A → ℕ}
    (gc : ∀ x y, y ≤ c x ↔ x ≤ d y) (P : A)
    (h : mass c w P = mass c w (d (c P))) (hw : 0 < w (c P) P) : P = d (c P) := by
  have hp : P ≤ d (c P) := (gc _ _).mp le_rfl
  by_contra he
  have hn : ¬ d (c P) ≤ P := fun hle => he (le_antisymm hp hle)
  unfold mass at h
  rw [triple gc] at h
  refine h.symm.not_lt (sum_lt_sum ?_ ?_)
  · intro Q _
    by_cases hq : d (c P) ≤ Q
    · rw [ite_eq_left hq, ite_eq_left (hp.trans hq)]
    · rw [ite_eq_right hq]
      exact Nat.zero_le _
  · exact ⟨P, mem_univ P, by simpa only [ite_eq_right hn, ite_eq_left le_rfl]⟩

theorem leading {c : A → B} {d : B → A} {w : B → A → ℕ}
    (gc : ∀ x y, y ≤ c x ↔ x ≤ d y)
    (h : ∀ P, mass c w P = mass c w (d (c P)))
    (vanish : ∀ U P, w (c P) P = 0 → w U P = 0)
    (L : A) (r : A → ℕ) (top : ℕ)
    (test : ∀ P, P = d (c P) → (r P = top ↔ L ≤ P)) :
    (∑ P, if r P = top then w (c L) P else 0) = mass c w L := by
  unfold mass
  refine sum_congr rfl fun P _ => ?_
  by_cases hp : w (c P) P = 0
  · simp only [vanish (c L) P hp, ite_self]
  · simp only [test P (closed gc P (h P) (Nat.pos_of_ne_zero hp))]

end Support

namespace Height

variable {D Γ : Type*} [AddCommGroup D] [Group Γ] [Fintype D] [Finite Γ]

/-- The two centralizers used in the incidence formula. -/
def cent (a : Γ →* AddMonoid.End D) (P : AddSubgroup D) : Subgroup Γ where
  carrier := {g | ∀ x ∈ P, a g x = x}
  one_mem' := fun x _ => by rw [map_one]; rfl
  mul_mem' := fun {g h} hg hh x hx => by
    rw [map_mul]
    change a g (a h x) = x
    rw [hh x hx, hg x hx]
  inv_mem' := fun {g} hg x hx => by
    have he := congrArg (fun t : Γ => a t x) (inv_mul_cancel g)
    simp only [map_mul, map_one] at he
    change a g⁻¹ (a g x) = x at he
    rwa [hg x hx] at he

def fixOf (a : Γ →* AddMonoid.End D) (H : Subgroup Γ) :=
  fixed (a.comp H.subtype)

omit [Finite Γ] [Fintype D] in
theorem polarity (a : Γ →* AddMonoid.End D) (P : AddSubgroup D) (H : Subgroup Γ) :
    H ≤ cent a P ↔ P ≤ fixOf a H := by
  constructor
  · exact fun h x hx g => h g.property x hx
  · exact fun h g hg x hx => h hx ⟨g, hg⟩

theorem leading [Fintype (AddSubgroup D)] (a : Γ →* AddMonoid.End D)
    (hc : (Nat.card Γ).Coprime (Fintype.card D))
    {p m n : ℕ} (hk : ∀ x : D, p ^ n • x = 0)
    (L : AddSubgroup D) (hl : ∀ P : AddSubgroup D, L ≤ P ↔ ∀ x : D, m • x ∈ P)
    (w : Subgroup Γ → AddSubgroup D → ℕ)
    (h : ∀ P, Support.mass (cent a) w P = Support.mass (cent a) w (fixOf a (cent a P)))
    (v : ∀ U P, w (cent a P) P = 0 → w U P = 0) :
    (∑ P : AddSubgroup D, if weight p m P = weight p m (⊤ : AddSubgroup D) then
      w (cent a L) P else 0) = Support.mass (cent a) w L := by
  refine Support.leading (polarity a) h v L _ _ fun P hp => ?_
  have hs : Splits P := by
    let := Fintype.ofFinite (cent a P)
    have hcp := hc.of_dvd_left (cent a P).card_subgroup_dvd_card
    rw [Nat.card_eq_fintype_card] at hcp
    rw [hp]
    exact average _ hcp
  exact (maximal hs hk).trans (hl P).symm

end Height

end PointedBlocks

end
end CommutingLifts
