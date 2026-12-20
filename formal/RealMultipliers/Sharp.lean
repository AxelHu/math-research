import RealMultipliers.Separation
import RealMultipliers.Affine

/-! Each exponent occurs for a real three-map system without affine coordinates.
For every large k, every sufficiently large length on the scale r^(-k) admits
a pair with discrepancy above the prescribed threshold, at the optimal order
of adjacent transpositions. -/
noncomputable section
open Filter Topology
namespace RealMultipliers.Example
open Letter Blocks

def Witness (r b c δ C : ℝ) (k n : ℕ) : Prop :=
  ∃ (u v : List Letter) (s : ℕ), u.length = n ∧ v.length = n ∧
    Swaps s u v ∧ (s : ℝ) ≤ C / (k*r^k) ∧
    (∀ j ≤ k, ∀ w : List Letter,
      (ordinary j u).count w = (ordinary j v).count w ∧
      (cyclic j u).count w = (cyclic j v).count w) ∧
    ∃ x ∈ disk, ∃ y ∈ disk, word (maps r b c) u x = x ∧ word (maps r b c) v y = y ∧
      δ < ‖deriv (word (maps r b c) u) x / deriv (word (maps r b c) v) y - 1‖

def Sharp (r b c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, C / r^k ≤ n → Witness r b c δ C k n

variable {r b c : ℝ}
namespace Parameters
variable (A : Parameters r b c)
include A

theorem sharp : Sharp r b c := by
  intro δ hδ
  obtain ⟨C, hC, hs⟩ := A.separation hδ
  refine ⟨C, hC, ?_⟩
  filter_upwards [hs] with k hk
  intro n hn
  obtain ⟨u,v,s,hu,hv,hmat,hsw,hlen,hcost,hgap⟩ := hk
  have ht : u.length ≤ n := by exact_mod_cast hlen.trans hn
  let j := n-u.length
  let w := List.replicate j R
  have hlen' : (u++w).length = n := by
    rw [List.length_append, show w.length = j from List.length_replicate, Nat.add_sub_of_le ht]
  have hmat' := hmat.append (Matched.refl k w)
  have hsw' : Swaps s (u++w) (v++w) := by simpa using hsw.context [] w
  obtain ⟨x,hx,fx⟩ := (A.family.embeds (u++w) (by simp [hu])).fixed_exists disk_domain
  obtain ⟨y,hy,fy⟩ := (A.family.embeds (v++w) (by simp [hv])).fixed_exists disk_domain
  exact ⟨u++w, v++w, s, hlen', hmat'.length.symm.trans hlen', hsw', hcost,
    fun _ hj => hmat'.ordinary_and_cyclic hj, x,hx,y,hy,fx,fy,hgap j x hx y hy fx fy⟩

theorem nonlinear : ¬AffineCoordinate disk (maps r b c) := by
  intro aff
  obtain ⟨C, _, hs⟩ := A.sharp 1 one_pos
  obtain ⟨_, hk⟩ := hs.exists
  obtain ⟨u,v,_,_,_,hsw,_,_,x,hx,y,hy,fx,fy,hg⟩ := hk _ (Nat.le_ceil _)
  rw [A.family.permuted aff hsw.perm hx hy fx fy, div_self (A.family.word_regular v hy),
    sub_self, norm_zero] at hg
  exact zero_le_one.not_gt hg

end Parameters

theorem sharp_at_every_exponent {α : ℝ} (hα : 0 < α) :
    let r := Real.exp (-α)
    ∃ b c : ℝ, Parameters r b c ∧ Family disk (maps r b c) ∧
      AllReal disk (maps r b c) ∧ ¬AffineCoordinate disk (maps r b c) ∧
      (∀ n : ℕ, multiplierMax disk (maps r b c) n = r^n) ∧
      Critical disk (maps r b c) α ∧ Sharp r b c := by
  intro r
  have hr : 0 < r := Real.exp_pos _
  have hs : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα)
  have A : Parameters r ((1-r)/2) ((1-r)/2) :=
    ⟨hr,hs,by linarith,by linarith,by linarith,by linarith⟩
  exact ⟨_,_,A,A.family,A.real,A.nonlinear,A.peaks,by simpa [r] using A.critical,A.sharp⟩

end RealMultipliers.Example
