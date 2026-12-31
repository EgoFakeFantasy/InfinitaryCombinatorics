import Formalizations.CHBracket.Hits
import Formalizations.CHBracket.BlockName
import Formalizations.CHBracket.Subsequence
import Formalizations.CHBracket.DiagonalGround

/-!
# Extracting a single sequence from the simultaneous graph hits

The two compatible pieces refer to strictly increasing stages.
This gives both distinctness of the actual ordinals and the
Boolean bound on the colour of their edge.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

variable {M} (p : M.Star) (K : Coordinates M.Later) (L : Layout K.schedule)
  (w : OmegaOne → Vertex (κ := κ) p.base)
  (b : Stage κ → Stage κ → B κ)

def chosenPairs (b : Stage κ → Stage κ → B κ) (a : P κ) :=
  ∃ u : SelectionName (Stage κ) (B κ), ∀ α β, α < β → ∀ i j,
    cone a ⊓ u.cell α i ⊓ u.cell β j ≤ b i j

theorem chosen_of_hits [M.Prepared] (z : Bits (B κ)) {a : P κ}
    (h : cone a ≤ cofinalHits p K L w z)
    (prev : ∀ α β, α < β → ∀ x ∈ (w α).parts, ∀ y ∈ (w β).parts,
      x.2 < y.2 ∧ cone x.1 ⊓ cone y.1 ≤ Edges p K b x.2 y.2) : chosenPairs b a := by
  let Y := fun η => ↥(w η).parts
  let E (η) (x : Y η) := cone x.val.1 ⊓ meetsGraph (M.label p K x.val.2) z (sheet L)
  have high : cofinalEvents a E := fun ν => h.trans (iInf_le _ ν)
  obtain ⟨W,ok,ord⟩ := high.sequence
  let f (x : ChoicePiece (@Chip (Stage κ) _) Y) := x.entry.val.2
  have cmp (α β) (l : α < β) (x) (m : x ∈ (W α).parts) (y) (n : y ∈ (W β).parts)
      (co : Compatible x.base y.base) :=
    prev _ _ (ord α β l x m y n co) _ x.entry.property _ y.entry.property
  have dist : Block.Distinct W f := fun α β l x m y n co => (cmp α β l x m y n co).1.ne
  obtain ⟨e⟩ := (show #OmegaOne ≤ #(Stage κ) from
    size_one.le.trans (M.large.le.trans_eq (mk_ord_toType κ).symm))
  refine ⟨Block.selection W f e dist,fun α β l i j => Block.below W f e dist α β i j ?_⟩
  rintro x m y n rfl rfl co
  have hx := ok α x m
  have hy := ok β y n
  have edge := (inf_le_inf (hx.trans inf_le_left) (hy.trans inf_le_left)).trans
    (cmp α β l x m y n co).2
  exact (le_inf edge (inf_le_inf (hx.trans inf_le_right) (hy.trans inf_le_right))).trans
    (edge_meets L _ _ _ _)

theorem Palette.chosen [HasHulls κ] [M.Prepared] [M.Basic] [M.Replacements] [M.Levels]
    [M.Signals] [M.EdgeMap] [M.Logic] [M.Requests] [M.ClosedEvents] [M.Incidences] [M.Targets]
    [M.Arrays] [M.Codes] [M.FiniteLists]
    (pal : Palette p K (M.twice b)) (good : M.Grid b) : ∃ a ≤ p.base, chosenPairs b a := by
  obtain ⟨L⟩ := layout_exists K.fair
  obtain ⟨v,hv,freq⟩ := M.test_partition
  let G : Game M := ⟨p,K,b,target p K L v,good,target_rows p K L v,pal,target_dense p K L v hv⟩
  obtain ⟨u,targets,pairs⟩ := G.sequence
  have aim : realizes p K L u v := fun η x m => (targets η x m).2
  obtain ⟨a,l,i,h⟩ := one_selector p K L u v hv freq aim
  exact ⟨a,l,chosen_of_hits p K L u b _ h pairs⟩

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
