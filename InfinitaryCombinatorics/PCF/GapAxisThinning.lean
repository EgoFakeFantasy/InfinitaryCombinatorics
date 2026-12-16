import InfinitaryCombinatorics.PCF.GapAxisLimits

/-!
# One stripe bound per test after independently thinning both axes
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

/-- The screen includes a freely chosen list of additional labels.
Only the actual generator tests are imposed. -/
structure GapScreenMesh (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i t : Point δ) (a : ℕ) (e : ℕ → Point δ) (τ : Cardinal.{u})
    (l : ℕ → Cardinal.{u}) (M N : Set ℕ) : Prop where
  stations : ThickAxis M
  heights : ThickAxis N
  upper : (gapRectangle e a M N).Eventually (G τ)
  lower : ∀ ν < omegaStep (k t), (ν ∈ range (squareCode (k i)) ∨ ν ∈ range l) →
    (gapRectangle e a M N).Eventually fun x => x ∉ G ν

/-- The output is for all escaping laws on this *new* grid. Neither
axis is claimed to be large for a previously fixed ultrafilter. -/
theorem FirstGapLadder.mesh (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d) (l : ℕ → Cardinal.{u}) :
    ∃ M N, GapScreenMesh k G i t a e (c 0) l M N := by
  let v (q : ℕ) := if q % 2 = 0 then squareCode (k i) (q / 2) else l (q / 2)
  have hv (ν : Cardinal.{u}) (hn : ν ∈ range (squareCode (k i)) ∨ ν ∈ range l) :
      ∃ q, v q = ν := by
    rcases hn with ⟨q,rfl⟩|⟨q,rfl⟩
    · exact ⟨2*q,by simp [v]⟩
    exact ⟨2*q+1,by simp only [v,show (2*q+1)%2 ≠ 0 by omega,if_false,
      show (2*q+1)/2 = q by omega]⟩
  let P (q x y : ℕ) := v q < omegaStep (k t) → (e x,a+y+1) ∉ G (v q)
  obtain ⟨M,N,hM,hN,hp⟩ := thick_cross_thinning P fun q => p.axes h (v q)
  refine ⟨M,N,hM,hN,p.upper_screen h hs M N,?_⟩
  intro ν hν hn
  obtain ⟨q,rfl⟩ := hv ν hn
  obtain ⟨b,hb⟩ := hp q
  exact gapRectangle.eventual ⟨b,fun _ hx hxl _ hy hyl => hb _ hx hxl _ hy hyl hν⟩

end InfinitaryCombinatorics.PCF
