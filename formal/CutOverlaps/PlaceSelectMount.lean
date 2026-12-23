import CutOverlaps.PlaceSelectCarry

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {v : Place} {D : Finset Mat}

namespace Prox

def coords (g : Prox v D) (X : Mat) : Mat := g.P⁻¹ * X * g.P

theorem coords_mul (g : Prox v D) (X Y : Mat) :
    g.coords (X*Y) = g.coords X * g.coords Y := by
  simp only [coords,mul_assoc,coadj_assoc g.p]

theorem coords_power (g : Prox v D) (k : ℕ) :
    g.coords (g.G^k) = diag2 (g.a^k) (g.b^k) := diag_exponents g.p g.diag k

theorem coords_one (g : Prox v D) : g.coords 1 = 1 := by
  rw [coords,mul_one,adj g.p]

theorem advance (g : Prox v D) (Y : Mat) (u : Y.det ≠ 0) (h : Frame D) :
    ∃ Z ∈ D, g.coords Z 0 0 ≠ 0 ∧ g.coords Z 0 1 ≠ 0 ∧ g.coords (Z*Y) 0 0 ≠ 0 := by
  let t : Fin 4 → Form := ![(entry 0 0).comp (sandwich g.P⁻¹ g.P),
    (entry 0 1).comp (sandwich g.P⁻¹ g.P),
    (entry 0 0).comp (sandwich g.P⁻¹ (Y*g.P)), entry 0 0]
  have ht (i : Fin 4) : t i ≠ 0 := by
    fin_cases i
    · exact sandwich_ne (adj_ne g.p) g.p (entry_ne _ _)
    · exact sandwich_ne (adj_ne g.p) g.p (entry_ne _ _)
    · exact sandwich_ne (adj_ne g.p) (nonsing u g.p) (entry_ne _ _)
    exact entry_ne _ _
  obtain ⟨Z,hz,e⟩ := h _ ht
  refine ⟨Z,hz,e 0,e 1,?_⟩
  have z : (g.P⁻¹ * Z * (Y*g.P)) 0 0 ≠ 0 := e 2
  simpa only [coords,mul_assoc] using z

structure Mount (g : Prox v D) where
  U : Mat
  T : Mat
  u : U ∈ D
  t : T ∈ D
  topU : g.coords U 0 0 ≠ 0
  rowU : g.coords U 0 1 ≠ 0
  topT : g.coords T 0 0 ≠ 0
  colT : g.coords T 1 0 ≠ 0
  topUT : g.coords (U*T) 0 0 ≠ 0

theorem mount (g : Prox v D) (ok : ∀ Y ∈ D, Signed Y) (d : Frame D) :
    Nonempty g.Mount := by
  obtain ⟨T,t,f⟩ := d.full (adj_ne g.p) g.p
  obtain ⟨U,u,a,b,c⟩ := g.advance T (ok T t).ne d
  exact ⟨U,T,u,t,a,b,f 0 0,f 1 0,c⟩

end Prox

end CutOverlaps.PlaceSelect
