module
public import CommutingLifts.DoublePassCount

/-!
# Cancellation of every interior discrepancy in the ordered counts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace DoublePass

open scoped Classical

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {R : ℕ} (A : Board K V R)

namespace Board

def net (i j : ℕ) := A.u i j - A.C i j

theorem C_end (i : ℕ) : A.C i (R+1) = 0 := by
  have h : A.chains (R+1) = ⊥ := by
    apply le_bot_iff.mp
    intro m hm
    change m = 0
    exact funext fun j => (A.in_chains.mp hm).vanish _ (by omega)
  rw [C,h]
  simp

theorem net_end (i : ℕ) : A.net i (R+1) = A.u i (R+1) := by
  rw [net, A.C_end, Nat.sub_zero]

theorem base_zero (i : ℕ) : A.u 0 i = 0 := by
  have h : A.box 0 i = ⊤ := by
    apply top_unique
    intro m _
    exact A.box_iff.mpr ⟨m,0,by simp⟩
  rw [u,h]
  exact Module.finrank_zero_of_subsingleton

theorem g_zero : A.g 0 = 0 := by
  have h : A.coin 0 = ⊤ := by
    apply top_unique
    intro m _
    exact Submodule.mem_sup_right (A.box_iff.mpr ⟨m,0,by simp⟩)
  rw [g,h]
  exact Module.finrank_zero_of_subsingleton

theorem terminal_inf :
    A.terminal ⊓ A.box R R = A.neg ⊓ A.box R R := by
  ext m
  constructor
  · intro hm
    exact ⟨hm.1.1, hm.2⟩
  · intro hm
    exact ⟨⟨hm.1, A.x_box hm.2⟩, hm.2⟩

variable [FiniteDimensional K V]

theorem net_total (i j : ℕ) : A.net i j + A.C i j = A.u i j :=
  Nat.sub_add_cancel (Submodule.finrank_le _)

theorem C_last [CharZero K] (hI : A.I) (hII : A.II) :
    A.C R R + finrank K (A.neg ⊓ A.box R R : Submodule K V) = finrank K A.terminal := by
  have ht := rank_at A.terminal (A.box R R).mkQ
  rw [Submodule.ker_mkQ, A.terminal_inf] at ht
  rw [C,initial,Submodule.map_comp]
  have he := A.reaches (b := R) le_rfl hI hII
  rw [Nat.sub_self] at he
  rwa [he]

theorem excess [CharZero K] (hI : A.I) (hII : A.II) :
    A.net R R + finrank K A.terminal = A.g R + finrank K A.neg := by
  have hn := A.net_total R R
  have hc := A.C_last hI hII
  have h1 := (A.box R R).finrank_quotient_add_finrank
  have h2 := (A.coin R).finrank_quotient_add_finrank
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq A.neg (A.box R R)
  change A.u R R + finrank K (A.box R R) = finrank K V at h1
  change A.g R + finrank K (A.neg ⊔ A.box R R : Submodule K V) = finrank K V at h2
  omega

/-- Exact recurrence for the corrected ordered counts. No data about
unmixed Jordan blocks, dimensions or chain ranks are left as hypotheses. -/
theorem transition [CharZero K] (hI : A.I) (hII : A.II) (hIII : A.III)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R) :
    A.step.net (i+1) (j+1) + A.net R R =
      A.net (R+1) (R+1) + A.net i (R+1) + A.net j (R+1) + A.net i j + A.g R := by
  have h1 := A.excess hI hII
  have h2 := A.correction hij hj hI hII hIII
  have h3 := A.ordered hij hj
  have h4 := A.net_total i j
  have h5 := A.step.net_total (i+1) (j+1)
  rw [A.net_end, A.net_end, A.net_end]
  omega

end Board

end DoublePass

end
end CommutingLifts
