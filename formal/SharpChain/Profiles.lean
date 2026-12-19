import SharpChain.MeshOps

noncomputable section

namespace SharpChain

/-- The count-area measure of a family of cuts. -/
def area (L : Mesh) (n : ℝ → ℕ) : ℝ := L.total (fun a => n a)

/-- The truncated interval transform of the count function. -/
def profile (L : Mesh) (n : ℝ → ℕ) (t : ℝ) : ℝ :=
  L.total (fun a => n a * cell (t ≤ radius (n a)))

def overlap (L : Mesh) (n m : ℝ → ℕ) : ℝ :=
  L.total (fun a => L.total (fun b => kernel (n a) (m b)))

def length (L : Mesh) (n : ℝ → ℕ) : ℝ := Real.sqrt (overlap L n n)

variable {L D : Mesh} {n m : ℝ → ℕ}

theorem area_nonneg (L : Mesh) (n : ℝ → ℕ) : 0 ≤ area L n :=
  L.nonneg fun _ _ => Nat.cast_nonneg _

theorem overlap_nonneg (L : Mesh) (n m : ℝ → ℕ) : 0 ≤ overlap L n m :=
  L.nonneg fun _ _ => L.nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
       (le_min (radius_nonneg _) (radius_nonneg _))

theorem length_sq (L : Mesh) (n : ℝ → ℕ) : length L n ^ 2 = overlap L n n :=
  Real.sq_sqrt (overlap_nonneg L n n)

theorem length_le (L : Mesh) (n : ℝ → ℕ) :
    length L n ^ 2 ≤ area L n ^ 2 * (7/50) := by
  rw [length_sq, pow_two]
  unfold area overlap
  rw [← L.tensor, ← L.scaleRight]
  apply L.mono
  intro a _
  rw [← L.scaleRight]
  apply L.mono
  intro b _
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (radius_small _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem Mesh.tensor_swap (D L : Mesh) (f g : ℝ → ℝ → ℝ) :
    D.total (fun t => L.total (f t) * L.total (g t)) =
      L.total (fun a => L.total (fun b => D.total (fun t => f t a * g t b))) := by
  calc
    _ = D.total (fun t => L.total (fun a => L.total (fun b => f t a * g t b))) :=
      D.congr fun t _ => (L.tensor (f t) (g t)).symm
    _ = _ := by
      rw [D.swap]
      exact L.congr fun a _ => D.swap _ _

theorem overlap_as_inner
    (hn : ∀ a ∈ L.points, radius (n a) ∈ D.points)
    (hm : ∀ b ∈ L.points, radius (m b) ∈ D.points) :
    overlap L n m = D.total (fun t => profile L n t * profile L m t) := by
  unfold profile
  rw [D.tensor_swap]
  apply L.congr
  intro a ha
  apply L.congr
  intro b hb
  unfold kernel
  rw [← D.inter (hn a ha) (hm b hb), ← D.scale]
  apply D.congr
  intro t _
  exact mul_mul_mul_comm _ _ _ _

theorem overlap_le
    (hn : ∀ a ∈ L.points, radius (n a) ∈ D.points)
    (hm : ∀ b ∈ L.points, radius (m b) ∈ D.points) :
    overlap L n m ≤ length L n * length L m := by
  unfold length
  rw [overlap_as_inner hn hm, overlap_as_inner hn hn, overlap_as_inner hm hm]
  exact D.cauchy _ _

/-- A finite common mesh for any two count functions, including empty cuts. -/
theorem overlap_cauchy (L : Mesh) (n m : ℝ → ℕ) :
    overlap L n m ≤ length L n * length L m := by
  let s := L.points.image (fun a => radius (n a)) ∪ L.points.image (fun b => radius (m b))
  have hs : ∀ z ∈ s, 0 ≤ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
      exact radius_nonneg _
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h
      exact radius_nonneg _
  obtain ⟨D, hd⟩ := Mesh.exists_on s hs
  refine overlap_le (D := D) ?_ ?_
  · intro a ha
    rw [hd]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  · intro b hb
    rw [hd]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)

end SharpChain
