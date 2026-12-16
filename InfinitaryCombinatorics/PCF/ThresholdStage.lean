import InfinitaryCombinatorics.PCF.ThresholdDip

/-!
# A trichotomy over every prescribed station ideal, including the unanchored case
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

/-- The threshold depends only on the fixed-height readings, not on K. -/
def ThresholdStage (k : Point δ → Cardinal.{u}) (i : Point δ)
    (K : Ideal (Point δ)) (σ τ : Cardinal.{u}) : Prop :=
  (∃ ρ, k i < ρ ∧ ρ < σ ∧ RectangleFloor k K ρ τ ∧ FloorDip k K ρ τ) ∨
  (σ = τ ∧ HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ)) ∨
  (σ < τ ∧ RectangleFloor k K σ τ ∧ ∃ g, FloorWall k K σ τ true g)

theorem RowThreshold.stage (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hs : TracePlateau k μ G S d) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ThresholdStage k i K σ (c 0) := by
  obtain ⟨ρ,hρ,q⟩ := p.rectangle_floor h hs hj he
  rcases (q.le_threshold h p he z).lt_or_eq with hl|hl
  · exact Or.inl ⟨ρ,hρ,hl,q,q.threshold_dip z p h he hl⟩
  subst ρ
  rcases (z.upper _ z.least.1).lt_or_eq with ht|ht
  · exact Or.inr (Or.inr ⟨ht,q,q.threshold_wall z p h he ht⟩)
  exact Or.inr (Or.inl ⟨ht,q.full h ht⟩)

theorem RowThreshold.eq_of_block (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hb : SlopeBlock k t a c) : σ = horizontalRow k 0 t := by
  have hj := Ideal.finiteSet_isProper.pushforward e
  obtain ⟨b,hb'⟩ := p.floor_enters h (K := (Ideal.finiteSet ℕ).pushforward e) (fun _ h' => h') hb
  refine le_antisymm (le_of_not_gt fun hh => ?_) z.receiver
  obtain ⟨d,hd⟩ := z.misses p h hh
  exact hj.not_eventually_false
    (((Ideal.finiteSet ℕ).pushforward e).eventually_mono
      (((Ideal.finiteSet ℕ).pushforward e).eventually_and
        (hb' (max b d) (le_max_left _ _)) (hd _ (le_max_right _ _))) fun _ hx => hx.2 hx.1)

end InfinitaryCombinatorics.PCF
