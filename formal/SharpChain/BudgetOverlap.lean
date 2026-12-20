import SharpChain.BudgetAnchors

/-! The full minimum kernel integrates to the squared point masses on
the diagonal. This avoids the truncation needed on longer paths. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical

def rawOverlap (L : Mesh) (n m : ℝ → ℕ) : ℝ :=
  L.total (fun a => L.total (fun b => min (n a : ℝ) (m b : ℝ)))

def rawProfile (L : Mesh) (n : ℝ → ℕ) (t : ℝ) : ℝ :=
  L.total (fun a => cell (t ≤ n a))

variable {L D : Mesh} {n m : ℝ → ℕ}

theorem raw_inner (hn : ∀ a ∈ L.points, (n a : ℝ) ∈ D.points)
    (hm : ∀ b ∈ L.points, (m b : ℝ) ∈ D.points) :
    rawOverlap L n m = D.total (fun t => rawProfile L n t * rawProfile L m t) := by
  unfold rawProfile rawOverlap
  rw [D.tensor_swap]
  exact L.congr fun a ha => L.congr fun b hb => (D.inter (hn a ha) (hm b hb)).symm

theorem twice_raw (L : Mesh) (n m : ℝ → ℕ) :
    2 * rawOverlap L n m ≤ rawOverlap L n n + rawOverlap L m m := by
  let s := L.points.image (fun a => (n a : ℝ)) ∪ L.points.image (fun b => (m b : ℝ))
  have hs : ∀ z ∈ s, 0 ≤ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
      exact Nat.cast_nonneg _
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h
    exact Nat.cast_nonneg _
  obtain ⟨D, hd⟩ := Mesh.exists_on s hs
  have hn (a) (ha : a ∈ L.points) : (n a : ℝ) ∈ D.points := by
    rw [hd]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hm (a) (ha : a ∈ L.points) : (m a : ℝ) ∈ D.points := by
    rw [hd]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  rw [raw_inner hn hm, raw_inner hn hn, raw_inner hm hm, ← D.scale, ← D.add]
  refine D.mono fun t _ => ?_
  linarith only [sq_nonneg (rawProfile L n t - rawProfile L m t)]

variable {α : Type*} {K V S : Finset α} {r : α → ℕ} {w : α → ℝ} {i d : ℕ}

theorem raw_diag (h : ∀ x ∈ V, w x ∈ L.points) (r : α → ℕ) (i : ℕ) :
    rawOverlap L (cut V r w i) (cut V r w i) = levelSquare V r w i := by
  simp only [rawOverlap, cut_inter, L.sum, levelSquare]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [L.tensor, L.indicator (h x (mem_level.mp hx).1), pow_two]

variable [PartialOrder α]

theorem small_pair (W : ∀ x ∈ V, Window K x) (hK : LinearSet K) (hr : RectRank r)
    (hc : CoversInterior S K V r d) (hd : ∀ x, r x ≤ d)
    (hi : 1 ≤ i) (hi' : i+1 < d) (hs : S.card < 42) (hw : ∀ x, 0 ≤ w x) :
    2 * (57/64) * levelMass V r w i * levelMass V r w (i+1) ≤
      levelSquare V r w i + levelSquare V r w (i+1) +
      2 * (adjacent V r w i + upMass V r w W i + downMass V r w W (i+1)) := by
  obtain ⟨L,hL⟩ := Mesh.exists_on (V.image w) (by
    intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    exact hw _)
  have h (x) (hx : x ∈ V) : w x ∈ L.points := hL.symm ▸ Finset.mem_image_of_mem w hx
  let n := cut V r w i
  let m := cut V r w (i+1)
  have e : L.total (fun a => L.total (fun b =>
      57/64 * n a * m b - min (n a : ℝ) (m b : ℝ))) ≤
      L.total (fun a => L.total (fun b => pairCut V r w i a b +
        (charged V r w i (upValue W r w) a b + charged V r w (i+1) (downValue W r w) b a))) :=
    L.mono fun a _ => L.mono fun b _ => small_cut W hK hr hc hd hi hi' hs a b w
  simp only [L.add, L.sub, pair_sum h hr] at e
  have he : L.total (fun a => L.total (fun b => 57/64 * n a * m b)) =
      57/64 * area L n * area L m := by
    rw [L.tensor,L.scale]
    rfl
  rw [he] at e
  have ho := twice_raw L n m
  rw [← area_eq h r i, ← area_eq h r (i+1), ← raw_diag h r i, ← raw_diag h r (i+1)]
  change 2 * (57/64) * area L n * area L m ≤ rawOverlap L n n + rawOverlap L m m + _
  unfold rawOverlap at ho ⊢
  linarith only [e, ho,up_sum W h hw r i,down_sum W h hw r (i+1)]

end SharpChain.Profile
