import TableFrequencies.Spacing

/-! The original thresholds need only a common error band and a direction
of resolution when two keys coincide for an identical prefix. The integer
ordering, support of the cut and seven-shift bound then follow. -/

namespace TableFrequencies.Grid

def coarse (d : Point → ℤ) (v : Point) (k : ℤ) := d v - 20000000*k

def Spaced (d : Point → ℤ) (samePrefix : Point → Point → Prop) : Prop :=
  ∀ v w, Small v → Small w → ∀ k l : ℤ,
    coarse d v k + 2516 ≤ coarse d w l ∨ coarse d w l + 2516 ≤ coarse d v k ∨
    (samePrefix v w ∧ coarse d v k = coarse d w l)

def sameX (v w : Point) := v.x = w.x
def sameXY (v w : Point) := v.x = w.x ∧ v.y = w.y
def sameXYZ (v w : Point) := v.x = w.x ∧ v.y = w.y ∧ v.z = w.z

theorem spaced_rows :
    Spaced (fun v => (row v).x) sameX ∧
    Spaced (fun v => (row v).y) sameXY ∧
    Spaced (fun v => (row v).z) sameXYZ := by
  refine ⟨?_,?_,?_⟩
  · intro v w hv hw k l
    simp only [coarse,sameX,row]
    rcases (spacing hv hw).1.1 with h | h
    · omega
    · have he := far_gap h (k-l)
      simp only [row,diff] at he
      omega
  · intro v w hv hw k l
    simp only [coarse,sameXY,row]
    rcases (spacing hv hw).1.2 with h | h
    · omega
    · have he := far_gap h (k-l)
      simp only [row,diff] at he
      omega
  · intro v w hv hw k l
    simp only [coarse,sameXYZ,row]
    rcases (spacing hv hw).2 with h | h
    · omega
    · have he := far_gap h (k-l)
      simp only [row,diff] at he
      omega

def Controlled (d a : Point → ℤ) (samePrefix : Point → Point → Prop) (b : ℤ) : Prop :=
  (∀ v, Small v → 0 ≤ a v) ∧
  (∀ v, Small v → ∀ k : ℤ, 0 ≤ k → k ≤ 20 →
    (coarse d v k ≤ b-100 → a v ≤ k) ∧ (a v ≤ k → coarse d v k ≤ b+100)) ∧
  ∀ v w, Small v → Small w → ∀ k l : ℤ, 0 ≤ k → k ≤ 20 → 0 ≤ l → l ≤ 20 →
    samePrefix v w → coarse d v k = coarse d w l → l ≤ k → a w ≤ l → a v ≤ k

theorem Controlled.ordered {a d : Point → ℤ} {p : Point → Point → Prop} {b : ℤ}
    (h : Controlled d a p b) (hd : Spaced d p) : Ordered d a := by
  refine ⟨h.1,?_⟩
  intro v w hv hw k l hk hk' hl hl' hle hpass
  rcases hd v w hv hw k l with h₁ | h₂ | ⟨hp,he⟩
  · have ha := (h.2.1 w hw l hl hl').2 hpass
    exact (h.2.1 v hv k hk hk').1 (by omega)
  · unfold key at hle
    unfold coarse at h₂
    omega
  · apply h.2.2 v w hv hw k l hk hk' hl hl' hp he _ hpass
    unfold key at hle
    unfold coarse at he
    omega

/-- Clamp a separating cut to an interval near its prescribed center. -/
theorem Controlled.clamp {a d : Point → ℤ} {p : Point → Point → Prop} {b u : ℤ}
    (h : Controlled d a p b) (hu : ∀ v, Small v → Tests u (d v) (a v)) :
    ∃ t, b-120 ≤ t ∧ t ≤ b+100 ∧ ∀ v, Small v → Tests t (d v) (a v) := by
  refine ⟨max (b-120) (min (b+100) u),by omega,by omega,?_⟩
  intro v hv
  refine ⟨h.1 v hv,?_⟩
  intro k hk hk'
  have htest := (hu v hv).2 k hk hk'
  have hband := h.2.1 v hv k hk hk'
  unfold coarse at hband
  omega

def Band (b : Point) (f : Point → Point) : Prop :=
  Controlled (fun v => (row v).x) (fun v => (f v).x) sameX b.x ∧
  Controlled (fun v => (row v).y) (fun v => (f v).y) sameXY b.y ∧
  Controlled (fun v => (row v).z) (fun v => (f v).z) sameXYZ b.z

theorem Band.ordered {b : Point} {f : Point → Point} (h : Band b f) : OrderedRows f :=
  ⟨h.1.ordered spaced_rows.1,h.2.1.ordered spaced_rows.2.1,h.2.2.ordered spaced_rows.2.2⟩

theorem Band.nearby {b : Point} {f : Point → Point} (h : Band b f) :
    ∃ u, Realizes u f ∧ Below ⟨b.x-120,b.y-120,b.z-120⟩ u ∧
      Below u ⟨b.x+100,b.y+100,b.z+100⟩ := by
  obtain ⟨u,_,hcut⟩ := realize_ordered h.ordered
  obtain ⟨x,hx,hx',tx⟩ := h.1.clamp (u := u.x) (fun v hv => (hcut v hv).1)
  obtain ⟨y,hy,hy',ty⟩ := h.2.1.clamp (u := u.y) (fun v hv => (hcut v hv).2.1)
  obtain ⟨z,hz,hz',tz⟩ := h.2.2.clamp (u := u.z) (fun v hv => (hcut v hv).2.2)
  exact ⟨⟨x,y,z⟩,fun v hv => ⟨tx v hv,ty v hv,tz v hv⟩,
    ⟨hx,hy,hz⟩,⟨hx',hy',hz'⟩⟩

theorem seven_from_band {b : Point} {f : Point → Point} (h : Band b f)
    (hj : charge f origin ≤ 4)
    (hmin : ∀ v, Small v → charge f origin ≤ charge f v) :
    charge f origin ≤ 3 ∧ (winners (charge f origin) f).length ≤ 7 :=
  seven_from_order h.ordered hj hmin

end TableFrequencies.Grid
