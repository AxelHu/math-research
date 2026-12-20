import SharpRemainder.State

/-! Updating every internal atom by x ↦ x (c + x). -/

noncomputable section
namespace SharpRemainder.Law

def advance (c : ℝ) (xs : List ℝ) := xs.map (fun x => x*(c+x))

theorem total_advance (c ζ : ℝ) (xs : List ℝ) :
    total (c*ζ) (advance c xs) =
      c*total ζ xs + total ζ xs ^ 2 - 2*pair ζ xs := by
  induction xs with
  | nil => simp only [advance,List.map_nil,total,pair]; ring
  | cons x xs ih =>
    change total (c*ζ) (advance c xs) + x*(c+x) = _
    simp only [ih,total,pair]
    ring

theorem pair_advance (c ζ : ℝ) (xs : List ℝ) :
    pair (c*ζ) (advance c xs) =
      c^2*pair ζ xs + c*(total ζ xs * pair ζ xs - 3*triple ζ xs) +
        pair ζ xs ^ 2 - 2*total ζ xs*triple ζ xs + 2*fourth ζ xs := by
  induction xs with
  | nil => simp only [advance,List.map_nil,total,pair,triple,fourth]; ring
  | cons x xs ih =>
    change pair (c*ζ) (advance c xs) + x*(c+x)*total (c*ζ) (advance c xs) = _
    simp only [ih,total_advance,total,pair,triple,fourth]
    ring

theorem gen_advance {c u v : ℝ} (hc : c*(u*v) = u+v) (ζ : ℝ) (xs : List ℝ) :
    gen (u*v) (c*ζ) (advance c xs) = gen u ζ xs * gen v ζ xs := by
  induction xs with
  | nil =>
    simp only [advance,List.map_nil,gen, ← Real.exp_add]
    congr 1
    linarith [congrArg (fun z : ℝ => ζ*z) hc]
  | cons x xs ih =>
    change (1+x*(c+x)*(u*v))*gen (u*v) (c*ζ) (advance c xs) = _
    have hf : 1+x*(c+x)*(u*v) = (1+x*u)*(1+x*v) := by
      linarith [congrArg (fun z : ℝ => x*z) hc]
    simp only [ih,hf,gen]
    ring

theorem bound.advance_atoms {a c : ℝ} {xs : List ℝ} (h : bound a xs) (hc : 0 ≤ c) :
    bound (a*(c+a)) (advance c xs) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hx0,hxa⟩ := h x hx
  exact ⟨by positivity, mul_le_mul hxa (by linarith) (by positivity) (by linarith)⟩

end SharpRemainder.Law
