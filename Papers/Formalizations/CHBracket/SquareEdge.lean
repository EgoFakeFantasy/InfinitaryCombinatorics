import Formalizations.CHBracket.Double

/-!
# A single event for admissible pairs

Decide the comparison on a finite rectangle. In the matching case
the same rectangle forces the palette. The two marginal laws and
only finite Boolean operations then give the full pair event.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

open Forcing.Boolean
variable {B : Type} [CompleteBooleanAlgebra B]

def edge (v w : Signal B) (b : B) : B :=
  solid fun o => (pointAt v o).1 ≠ (pointAt w o).1 ∧ (Match (pointAt v o) (pointAt w o) → o.holds b)

theorem edge_box {x y : Z} {n : ℕ}
    (h : ∀ a b, Close n x a → Close n y b → a.1 ≠ b.1 ∧ (Match a b ↔ Match x y))
    (v w : Signal B) (b : B) :
    nearZ v x n ⊓ nearZ w y n ⊓ (if Match x y then b else ⊤) ≤ edge v w b := by
  refine le_solid fun o e => ?_
  rw [o.inf,o.inf,nearZ_iff,nearZ_iff] at e
  obtain ⟨l,t⟩ := h _ _ e.1.1 e.1.2
  exact ⟨l,fun a => o.mono e.2 (ite_eq_left (t.mp a)).le⟩

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

variable {M} {p : M.Star} {K : Coordinates M.Later}
    {b : Stage κ → Stage κ → Cubical.B κ}

def Edges [M.Prepared] (p : M.Star) (K : Coordinates M.Later) (b : Stage κ → Stage κ → Cubical.B κ)
    (i j : Stage κ) : Cubical.B κ := edge (M.label p K i) (M.label p K j) (b i j)

class EdgeMap (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  edge : M.Allows₃ (Cubical.edge (B := Cubical.B κ))

theorem edgeMap (M : Hull κ) [HasHulls κ] :
    ∀ᶠ N in fine M.inaccessible, N.EdgeMap (κ := κ) :=
  (fine_map₃ M.inaccessible M.signal_size M.signal_size M.algebra_size edge).mono
    fun _ h => ⟨h⟩

theorem edges_grid [M.Prepared] [M.Basic] [M.Signals] [M.EdgeMap]
    (p : M.Star) (K : Coordinates M.Later) (u : M.Grid b) : M.Grid (Edges p K b) :=
  EdgeMap.edge.grid (M.label_good p K).firstCol (M.label_good p K).secondCol u

variable [M.Prepared] [M.Basic] [M.Replacements] [M.Levels]

theorem Palette.edges [M.Signals] (pal : Palette p K (M.twice b)) (z : M.Square ⊤)
    (l : z.left ≤ p) (k : z.right ≤ p) : cone z ≤ M.twice (Edges p K b) := by
  refine cone_le_of_dense fun w u => ?_
  have wl := (Sync.left_le u).trans l
  have wk := (Sync.right_le u).trans k
  let x := K.view (liftAddr wl default default)
  obtain ⟨t,ne⟩ := Family.away K wk default x.1
  let y := K.view (liftAddr wk default t)
  obtain ⟨n,cmp⟩ := match_local (a := x) (b := y) ne.symm
  obtain ⟨r,sub,a,d⟩ := Family.locate_pair K wl wk default default t n
  have rl := (Sync.left_le sub).trans wl
  have rk := (Sync.right_le sub).trans wk
  let A := fun i (_ : Stage κ) => nearZ (M.label p K i) x n
  let D := fun (_ : Stage κ) j => nearZ (M.label p K j) y n
  let E := if Match x y then b else ⊤
  have left : cone r ≤ M.twice A := M.early r (Signals.near x n (M.label_good p K)) (M.local_label K rl x n a)
  have right : cone r ≤ M.twice D := M.late r (M.local_label K rk y n d)
  have pair : cone r ≤ M.twice E := by
    unfold E
    split
    · rename_i h
      exact pal r rl rk (fun g s t => (cmp _ _ (a g s) (d g t)).2.mpr h)
    rw [TopHomClass.map_top]; exact le_top
  have inc : A ⊓ D ⊓ E ≤ Edges p K b := by
    intro i j
    have eq : E i j = (if Match x y then b i j else ⊤) := by unfold E; split <;> rfl
    change A i j ⊓ D i j ⊓ E i j ≤ _
    rw [eq]
    exact edge_box cmp _ _ _
  refine ⟨r,sub,le_trans ?_ (OrderHomClass.mono M.twice inc)⟩
  rw [InfHomClass.map_inf,InfHomClass.map_inf]
  exact le_inf (le_inf left right) pair

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
