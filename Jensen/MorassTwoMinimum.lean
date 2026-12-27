import MorassTwoReadDescent

/-! # Minimum columns at arbitrary limit heights

The least bad coordinate cannot be old, since its ancestors would be
eventually constant. It cannot be new either: a final segment there
produces a bad coordinate strictly below it. No cofinality or continuity
assumption on the height or on the projected widths is needed.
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


namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ bad_positive (ap : Ancestors_d V H z p) (bad : ¬ ColumnMin_d D U p) :
    ∃ t, M.mem t z := by
  obtain ⟨i,ih⟩ := ctx.lim.2.1
  obtain ⟨x,ix⟩ := ap.1.get ih
  obtain ⟨a,A,ci,xa⟩ := (ctx.along ap).coordinate ix
  have xn := ctx.inside ap ix
  refine ⟨x,Le_d.lt_of_not_rev Z (ctx.low.ord.mem xn)
    (ctx.target.mem (ctx.at_level ap ix)) ?_⟩
  intro zx
  have za := zx.inside (ctx.up.ord ih ci) xa
  obtain ⟨_,_,cell⟩ := ctx.low.cell (ctx.low.down (ctx.bound _ ih _ _ ci) za)
  obtain ⟨_,rank,_⟩ := (ctx.along ap).constant_rank (ctx.constant ap ih ci za) cell
  exact bad (rank.min Z)

theoremₛ good_min (ln : M.IsLimitOrdinal N) (good : GoodEntrances_d D U H) :
    AllMin_d D U V H θ := by
  obtainₛ X, read := ⟪z ∈ θ | BadColumn_d(D,U,V,H,z)⟫
  intro y yt p ap
  apply Classical.byContradiction
  intro fail
  obtain ⟨z,zx,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨y,(read _).mpr ⟨yt,p,ap,fail⟩⟩
  obtain ⟨zt,q,aq,bad⟩ := (read _).mp zx
  obtain ⟨_,pos⟩ := ctx.bad_positive aq bad
  obtain ⟨_,cut⟩ := (ctx.along aq).final_cut bad
  obtain ⟨w,wz,b⟩ := cut.below_bad ln good ctx.top ctx.hl aq pos
  exact min w ((read _).mpr ⟨ctx.target.transitive _ zt _ wz,b⟩) wz

end LimitProjection

set_predicate MinimumLaw_d / morassTwoMinimumLaw_m () in M :=
  ⟪∀ D N U V H L θ, ProjectionAt_d(D,N,U,V,H,L,θ) →
    Formula.satisfies_isLimitOrdinal_iff(N) → GoodEntrances_d(D,U,H) →
    AllMin_d(D,U,V,H,θ)⟫

def minimumLaw : Sentence := ⟨morassTwoMinimumLaw_m,morassTwoMinimumLaw_m_freeClosed⟩

theoremₛ minimumLaw_models (Z : M.Models ZF) : M.SatisfiesSentence minimumLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoMinimumLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U V H L θ view
  exact ((projectionAt_iff Z).mp view).good_min

theoremₛ minimumLaw_derives : Derives ZF minimumLaw :=
  of_models .extensionality fun _ => minimumLaw_models

theoremₛ minimumLaw_in_L_derives : Derives ZF (inL minimumLaw) :=
  in_L _ fun _ h => minimumLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
