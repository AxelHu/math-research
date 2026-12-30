module

public import NormDual.Attainment

/-! Balanced circuit inequalities on an arbitrary abelian group. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Geometry

variable {G : Type*} [AddCommGroup G]


/-- A circuit with net inventory change x is charged c after subtracting
the prescribed part of the price. Only balanced circuits are required
to have nonnegative charge. -/
structure Balanced (E : Set (G × ℝ)) : Prop where
  zero : ((0 : G), (0 : ℝ)) ∈ E
  join {x y : G} {u v : ℝ} : (x,u) ∈ E → (y,v) ∈ E → (x+y,u+v) ∈ E
  floor {u : ℝ} : ((0 : G),u) ∈ E → 0 ≤ u

namespace Balanced
variable {E : Set (G × ℝ)}

theorem replicate (h : Balanced E) {x : G} {u : ℝ} (hx : (x,u) ∈ E) (n : ℕ) :
    (n • x, (n : ℝ) * u) ∈ E := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact h.join ih hx

theorem maximal (h : Balanced E) :
    ∃ F, E ⊆ F ∧ Maximal Balanced F := by
  refine zorn_subset_nonempty {F | Balanced F} ?_ E h
  rintro c sub chain ⟨A,hA⟩
  have good {z} (hz : z ∈ c) : Balanced z := sub hz
  refine ⟨⋃₀ c, ⟨mem_sUnion.mpr ⟨A,hA,(good hA).zero⟩,?_,?_⟩,
    fun F hF _ hx => mem_sUnion.mpr ⟨F,hF,hx⟩⟩
  · intro x y u v hx hy
    obtain ⟨B,hB,hx⟩ := mem_sUnion.mp hx
    obtain ⟨C,hC,hy⟩ := mem_sUnion.mp hy
    rcases chain.total hB hC with hbc | hcb
    · exact mem_sUnion.mpr ⟨C,hC,(good hC).join (hbc hx) hy⟩
    · exact mem_sUnion.mpr ⟨B,hB,(good hB).join hx (hcb hy)⟩
  · intro u hu
    obtain ⟨B,hB,hu⟩ := mem_sUnion.mp hu
    exact (good hB).floor hu

/-- Add arbitrarily many copies of one more inequality. -/
theorem adjoin (hm : Maximal Balanced E) (x : G) (u : ℝ)
    (hs : ∀ (n : ℕ) (z : ℝ), 0 < n → (-(n • x),z) ∈ E → 0 ≤ z + n * u) :
    (x,u) ∈ E := by
  let F : Set (G × ℝ) := {p | ∃ (a : G) (z : ℝ) (n : ℕ),
    (a,z) ∈ E ∧ p.1 = a + n • x ∧ p.2 = z + n * u}
  have incl : E ⊆ F := by
    rintro ⟨a,z⟩ hz
    exact ⟨a,z,0,hz,by simp,by simp⟩
  have hF : Balanced F := by
    refine ⟨incl hm.1.zero,?_,?_⟩
    · rintro a b c d ⟨a₀,c₀,n,h₁,ha,hc⟩ ⟨b₀,d₀,m,h₂,hb,hd⟩
      change a = _ at ha
      change b = _ at hb
      change c = _ at hc
      change d = _ at hd
      refine ⟨a₀+b₀,c₀+d₀,n+m,hm.1.join h₁ h₂,?_,?_⟩
      · simp only [ha,hb,add_smul,add_add_add_comm]
      · change c + d = _
        rw [hc,hd,Nat.cast_add,add_mul,add_add_add_comm]
    · rintro z ⟨a,c,n,he,ha,hc⟩
      change 0 = a + n • x at ha
      change z = c + n * u at hc
      rw [hc]
      rw [add_eq_zero_iff_eq_neg.mp ha.symm] at he
      rcases Nat.eq_zero_or_pos n with hn|hn
      · simpa [hn] using hm.1.floor (u := c) (by simpa [hn] using he)
      · exact hs n c hn he
  apply hm.le_of_ge hF incl
  exact ⟨0,0,1,hm.1.zero,by simp,by simp⟩

end Balanced

end Geometry
end PhasePrices
