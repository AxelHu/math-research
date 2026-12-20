import AnalyticOverlaps.LimitWalk

/-! A two-piece distance bound is enough to control a change at an
arbitrary target with the other letters fixed. In the uniform metric
it follows by inserting one mixed composition. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset

variable {Λ : Type} {A : ℕ → Type} [∀ n, MetricSpace (A n)]
variable {π : ∀ n, Row Λ n → A n} {m n N K k : ℕ}

def TwoPieces (π : ∀ n, Row Λ n → A n) : Prop :=
  ∀ m n (w v : Row Λ (m+n)),
    dist (π (m+n) w) (π (m+n) v) ≤
      dist (π m (splitWord Λ m n w).1) (π m (splitWord Λ m n v).1) +
      dist (π n (splitWord Λ m n w).2) (π n (splitWord Λ m n v).2)

lemma TwoPieces.concat (h : TwoPieces π) : Concatenates π := by
  intro m n x y he
  have hp := h m n y x
  have hl : π m (splitWord Λ m n y).1 = π m (splitWord Λ m n x).1 := congrArg Prod.fst he
  have hr : π n (splitWord Λ m n y).2 = π n (splitWord Λ m n x).2 := congrArg Prod.snd he
  rw [hl, hr, dist_self, dist_self, zero_add] at hp
  exact dist_le_zero.mp hp

def segment (w : Row Λ N) (m n : ℕ) (h : m+n ≤ N) : Row Λ n :=
  fun i => w ⟨m+i.val, by omega⟩

lemma TwoPieces.single (h : TwoPieces π) (w v : Row Λ N) (hfit : m+n ≤ N)
    (ho : ∀ j : Fin N, j.val < m ∨ m+n ≤ j.val → w j = v j) :
    dist (π N w) (π N v) ≤ dist (π n (segment w m n hfit)) (π n (segment v m n hfit)) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hfit
  rw [Nat.add_assoc] at ht
  subst N
  have hl : (splitWord Λ m (n+t) w).1 = (splitWord Λ m (n+t) v).1 := by
    funext i
    exact ho (Fin.castAdd _ i) (Or.inl i.isLt)
  let a := (splitWord Λ m (n+t) w).2
  let b := (splitWord Λ m (n+t) v).2
  have hr : (splitWord Λ n t a).2 = (splitWord Λ n t b).2 := by
    funext i
    exact ho (Fin.natAdd m (Fin.natAdd n i)) (Or.inr (by simp))
  have h₁ := h m (n+t) w v
  have h₂ := h n t a b
  rw [hl, dist_self, zero_add] at h₁
  rw [hr, dist_self, add_zero] at h₂
  exact h₁.trans h₂

lemma write_at (x : Packet Λ n K k) (s : Location n K k) :
    (readRow Λ n K k).symm x (layout n K k s) = letterAt x s := by
  change letterAt x ((layout n K k).symm (layout n K k s)) = _
  rw [Equiv.symm_apply_apply]

def offset (n K : ℕ) (i : Fin k) := i.val * (n + K*n)

lemma offset_fit (n K : ℕ) (i : Fin k) : offset n K i + n ≤ lengthRow n K k := by
  rw [lengthRow_pos ((Nat.zero_le i.val).trans_lt i.isLt)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega : i.val ≤ k-1)) _

lemma write_segment (x : Packet Λ n K k) (i : Fin k) :
    segment ((readRow Λ n K k).symm x) _ _ (offset_fit n K i) = x.1 i := by
  funext j
  exact write_at x (.inl (i,j))

lemma TwoPieces.slot (h : TwoPieces π) (g : Row (Row Λ (K*n)) (k-1))
    (u v : Row (Row Λ n) k) (i : Fin k) (he : ∀ j, j ≠ i → u j = v j) :
    dist (π _ ((readRow Λ n K k).symm (u,g))) (π _ ((readRow Λ n K k).symm (v,g))) ≤
      dist (π n (u i)) (π n (v i)) := by
  have ho : ∀ j : Fin (lengthRow n K k), j.val < offset n K i ∨ offset n K i+n ≤ j.val →
      (readRow Λ n K k).symm (u,g) j = (readRow Λ n K k).symm (v,g) j := by
    intro j hj
    obtain ⟨s, rfl⟩ := (layout n K k).surjective j
    rw [write_at, write_at]
    rcases s with ⟨l,b⟩|⟨l,b⟩
    · have hne : l ≠ i := by
        rintro rfl
        change offset n K l + b.val < offset n K l ∨
          offset n K l + n ≤ offset n K l + b.val at hj
        omega
      exact congrFun (he l hne) b
    · rfl
  have h' := h.single _ _ (offset_fit n K i) ho
  rw [write_segment, write_segment] at h'
  exact h'

end AnalyticOverlaps.Limit
