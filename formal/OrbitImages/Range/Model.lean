import OrbitImages.Range.Finite

/-! An observation is specified by integer ranks and a family of
eligible quotient kernels. The fixed elements for the flags can be
strictly fewer than the eligible kernels. -/

noncomputable section
open Set OrbitFlags

namespace OrbitRange

variable {L : Type*} [Lattice L] [BoundedOrder L] {ι : Type*} {r : Rank L}

structure Model (S : Sym r ι) where
  zero : r.val ⊥ = 0
  kernels : L → Prop
  bot : kernels ⊥
  top : kernels ⊤
  rank : L → ℕ
  rank_le : ∀ V, rank V ≤ r.val V
  restore : ∀ V, rank ⊤ + r.val V ≤ rank V + r.val ⊤

structure Trial (L : Type*) where
  v : L
  a : L
  b : L

namespace Model

variable {S : Sym r ι} (M : Model S)

def valid (s : ℝ) (p : Trial L) : Prop := M.kernels p.v ∧ Across S s p.a p.b

def cost (s : ℝ) (p : Trial L) : ℝ :=
  M.rank p.v + (s - pair r p.a p.b s p.v)

def lower (s : ℝ) : ℝ := sInf (M.cost s '' {p | M.valid s p})

def upper (s : ℝ) : ℝ := min s (M.rank ⊤ : ℝ)

theorem rank_bot : M.rank ⊥ = 0 := Nat.eq_zero_of_le_zero ((M.rank_le _).trans_eq M.zero)

theorem rank_bound (x : L) : M.rank x ≤ r.val ⊤ :=
  (M.rank_le x).trans (r.strict.monotone le_top)

theorem rank_recovery (x : L) :
    (M.rank ⊤ : ℝ) ≤ M.rank x + (r.dim ⊤ - r.dim x) := by
  have h : (M.rank ⊤ : ℝ) + r.dim x ≤ M.rank x + r.dim ⊤ := by
    unfold Rank.dim
    exact_mod_cast M.restore x
  linarith

theorem finite_cost (s : ℝ) : (range (M.cost s)).Finite := by
  have hp := finite_pair r s Trial.a Trial.b Trial.v
  have hc := finite_nat (r.val ⊤) (fun p : Trial L => M.rank p.v) (fun p => M.rank_bound p.v)
  exact finite_combine hc (finite_combine (finite_const s) hp (· - ·)) (· + ·)

theorem attain {s : ℝ} (hs : 0 ≤ s) (hd : s ≤ r.dim ⊤) :
    ∃ p, M.valid s p ∧ M.cost s p = M.lower s := by
  have h0 : r.dim ⊥ = 0 := by simp [Rank.dim,M.zero]
  have hn : ∃ p, M.valid s p := ⟨⟨⊥,⊥,⊤⟩, M.bot, S.bot, S.top, bot_le, h0.trans_le hs, hd⟩
  obtain ⟨p,hp,hm⟩ := finite_min (M.finite_cost s) (M.valid s) hn
  have hL : IsLeast (M.cost s '' {p | M.valid s p}) (M.cost s p) := by
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact hm q hq
  exact ⟨p,hp,hL.csInf_eq.symm⟩

theorem compare {s : ℝ} {p : Trial L} (hp : M.valid s p) : M.lower s ≤ M.cost s p :=
  csInf_le (((M.finite_cost s).subset (image_subset_range _ _)).bddBelow) ⟨p,hp,rfl⟩

end Model
end OrbitRange
