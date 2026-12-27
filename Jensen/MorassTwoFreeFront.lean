import MorassTwoSingleView
import MorassTwoInstalled

/-! # Choose the limit panels before the lower last row

At a continuous endpoint every level already belongs to a smaller
row. This proves the column minimum condition directly, even when
the upper height has countable cofinality. One can recover the old
lower table from these panels without choosing any terminal arrows.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

set_predicate CommonPanels_d / morassTwoCommonPanels_m (D θ U H G V R E A) in M :=
  ⟪ProjectionAt_d(D,θ,U,V,H,G,θ) ∧ ResetsAt_d(V,H) ∧
    InducedLimit_d(D,U,V,H,θ,R,E,A) ∧ Copies_d(θ,D,E) ∧
    (∀ i f, Map_d(V,i,H,f) ↔ OldMap_d(V,H,i,f)) ∧
    ∀ W L, ProjectionAt_d(D,θ,U,W,H,L,θ) →
      ∀ T, Projects_d(T,V,G) → Projects_d(T,W,G)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CommonPanelsLaw_d / morassTwoCommonPanelsLaw_m () in M using I :=
  ⟪∀ κ D θ U H G, OpenTower_d(κ,D,θ,U,H) → Rooted_d(U,H) → BottomMoves_d(U,H) →
    Formula.satisfies_isSuccessor_iff(G,H) → ∃ V R E A, CommonPanels_d(D,θ,U,H,G,V,R,E,A)⟫

theoremₛ OpenTower_d.common_panels (p : OpenTower_d (pairs Z) κ D θ U H)
    (root : Rooted_d U H) (moves : BottomMoves_d U H) (gh : M.SuccessorOf G H) :
    ∃ V R E A, CommonPanels_d D θ U H G V R E A := by
  obtain ⟨V,h,_⟩ := p.ordinary root gh
  have ctx := (projectionAt_iff Z).mp h
  obtain ⟨_,_,_,_,_,_,_,_,cof,_⟩ := p
  have least : AllMin_d D U V H θ := fun _ yt _ => ctx.old_min cof yt
  obtain ⟨R,E,A,q⟩ := ctx.induce_iff.mpr least
  have l : PanelLimit Z D θ U V H G θ R E := ⟨⟨ctx,q.1⟩,q.2.1⟩
  exact ⟨V,R,E,A,h,ctx.bottom_iff.mp moves,q,l.copies cof,fun _ _ => ctx.old_iff cof moves,
    fun _ _ w _ => ctx.same_view ((projectionAt_iff Z).mp w) cof moves gh⟩

theoremₛ CommonPanels_d.start (c : CommonPanels_d D θ U H G V R E A)
    (p : OpenTower_d (pairs Z) κ D θ U H) : SmallStart_d (pairs Z) κ D θ U V H G θ := by
  obtain ⟨hk,_,tk,_,_,n,_,_,_,light⟩ := p
  exact ⟨c.1,c.2.1,hk,tk,n,light⟩

theoremₛ CommonPanels_d.align (c : CommonPanels_d D θ U H G V R E A)
    (same : Copies_d θ D F) : Copies_d θ E F :=
  fun _ l _ _ => (same _ l _ _).trans (c.2.2.2.1 _ l _ _).symm

def commonPanelsLaw : Sentence :=
  ⟨morassTwoCommonPanelsLaw_m,morassTwoCommonPanelsLaw_m_freeClosed⟩

theoremₛ commonPanelsLaw_models (Z : M.Models ZF) : M.SatisfiesSentence commonPanelsLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoCommonPanelsLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  exact fun _ _ _ _ _ _ p => p.common_panels

theoremₛ commonPanelsLaw_derives : Derives ZF commonPanelsLaw :=
  of_models .extensionality fun _ => commonPanelsLaw_models

theoremₛ commonPanelsLaw_in_L_derives : Derives ZF (inL commonPanelsLaw) :=
  in_L _ fun _ h => commonPanelsLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
