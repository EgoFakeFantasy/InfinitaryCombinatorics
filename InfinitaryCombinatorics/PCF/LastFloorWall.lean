import InfinitaryCombinatorics.PCF.FirstDipWall

/-!
# A genuine receiver value and every later height on the original law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

theorem RectangleFloor.receiver_wall (q : RectangleFloor k K (horizontalRow k 0 t) (c 0))
    (h : CutRowData k μ G C) (p : FirstGapLadder k μ S i t a e c)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hb : SlopeBlock k t a c) (ht : horizontalRow k 0 t < c 0) :
    ∃ g, FloorWall k K (horizontalRow k 0 t) (c 0) true g := by
  have hf := p.floor_ends h he ht
  obtain ⟨b,hb'⟩ := p.floor_enters h he hb
  have hh (n : ℕ) : K.Eventually fun j => ∃ m ≥ n, (j,m+1) ∈ G (horizontalRow k 0 t) :=
    K.eventually_mono (hb' (max b n) (le_max_left _ _))
      fun _ h' => ⟨max b n,le_max_right _ _,h'⟩
  obtain ⟨f,hd,hm⟩ := divergent_graph_of_rectangular_hit hh hf
  obtain ⟨g,hg,hw⟩ := divergent_last_fibre
    (D := fun j n => (j,n+1) ∈ G (horizontalRow k 0 t)) hf hm hd
  exact ⟨g,q.right_wall h q.proper (fun _ h' => h') hg hw⟩

/-- Three possible outcomes when the late readings lie in the receiving
omega block. The comparison on a prescribed ultrafilter is literal. -/
def WallAlternative (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (K : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  (∃ ρ, k i < ρ ∧ ρ < horizontalRow k 0 t ∧ RectangleFloor k K ρ τ ∧ FloorDip k K ρ τ) ∨
  (horizontalRow k 0 t = τ ∧ HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ)) ∨
  (horizontalRow k 0 t < τ ∧ RectangleFloor k K (horizontalRow k 0 t) τ ∧
    ∃ g, FloorWall k K (horizontalRow k 0 t) τ true g)

theorem FirstGapLadder.walls (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hb : SlopeBlock k t a c) : WallAlternative k i t K (c 0) := by
  obtain ⟨ρ,hρ,q⟩ := p.rectangle_floor h hs hk he
  rcases (q.le_receiver h p he hb).lt_or_eq with hl|hl
  · exact Or.inl ⟨ρ,hρ,hl,q,q.dip h p he hl⟩
  subst ρ
  rcases p.large.lt_or_eq with ht|ht
  · exact Or.inr (Or.inr ⟨ht,q,q.receiver_wall h p he hb ht⟩)
  exact Or.inr (Or.inl ⟨ht,q.full h ht⟩)

end InfinitaryCombinatorics.PCF
