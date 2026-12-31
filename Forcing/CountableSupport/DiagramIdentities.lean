import DiagramLayout
import CategoryEquality
import DiagramAvoidance

/-! Read the four pairs as the ten classical invariants. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
open InternalRelation

theoremₛ double (R₀ : InternalRelation M) : R₀.dual.dual = R₀ := by
  cases R₀ with
  | mk A B R =>
    have eq : (fun x y => ¬ ¬ R x y) = R :=
      funext fun _ => funext fun _ => propext ⟨Classical.byContradiction,fun h no => no h⟩
    exact congrArg (InternalRelation.mk A B) eq

theoremₛ bd_iff (hw : M.IsOmega w) (rect : prod N w w) :
    Values_d pairs domination w N N b d ↔ Values.UnbLeast_d pairs w b ∧
      Values.DomLeast_d pairs w d := by
  rw [Presents.numbers Z (presents_domination Z hw rect)]
  exact and_congr minimum_iff minimum_iff

theoremₛ category_iff (hw : M.IsOmega w) (rect : prod N w w)
    (space : BaireCategory.Space_d pairs w S X) :
    Values_d pairs difference w N N n v ↔ BaireCategory.Non_d pairs w S X n ∧
      BaireCategory.Cov_d pairs w S X v := by
  rw [Presents.numbers Z (presents_difference Z rect)]
  have eq := BaireCategory.category_equivalence Z hw space
    (C := fun f g => ¬ Stem.Matches_d M w f g) (fun _ _ => Iff.rfl)
  exact and_congr (eq n).1.symm (eq v).2.symm

theoremₛ null_iff (params : Layout_d pairs w N c h) (power : M.IsPowerSetOf P w) :
    Values_d pairs avoidance c N w v n ∧ Values_d pairs localization h N N a l ↔
      CantorMass.Spectrum_d pairs w P a v n l := by
  obtain ⟨hw,rect,⟨E,J,code,alpha,part⟩,fh,grow⟩ := params
  rw [Presents.numbers Z (null_incidence Z hw rect power code alpha part),
    double, Presents.numbers Z (local_ideal Z hw rect power fh grow)]
  unfold CantorMass.Spectrum_d
  rw [CantorMass.add_iff,CantorMass.cov_iff,CantorMass.non_iff,CantorMass.cof_iff]
  exact ⟨fun ⟨⟨u,v⟩,a,b⟩ => ⟨a,u,v,b⟩,fun ⟨a,u,v,b⟩ => ⟨⟨u,v⟩,a,b⟩⟩

/-- The order b ≤ cov(ℳ), non(ℳ) ≤ d fixes both derived entries. -/
theoremₛ category (hw : M.IsOmega w) (space : BaireCategory.Space_d pairs w S X)
    (power : M.IsPowerSetOf P w) (size : M.IsCardinalOf pairs γ P)
    (bv : M.MemberSubset b v) (nd : M.MemberSubset n d)
    (bd : Values.UnbLeast_d pairs w b ∧ Values.DomLeast_d pairs w d)
    (non : BaireCategory.Non_d pairs w S X n) (cov : BaireCategory.Cov_d pairs w S X v) :
    BaireCategory.Spectrum_d pairs w S X b v n d := by
  obtain_dep ⟨a,_,_,l,ad,_,_,cof⟩ := BaireCategory.existence Z hw space power size
  obtain ⟨le,_,lo,ge,_,hi⟩ := BaireCategory.equations Z hw ⟨space,ad,cov,non,cof⟩ bd.1 bd.2
  have ab : a = b := le.resolve_right fun lt =>
    KP.mem_irrefl_d kp v (bv v ((lo.resolve_left (Matrix.nz Z lt)) ▸ lt))
  have dl : d = l := by
    rcases ge with eq | lt
    · exact eq
    have eq := hi.resolve_left (Matrix.nz Z lt)
    exact (KP.mem_irrefl_d kp d (nd d (eq.symm ▸ lt))).elim
  exact ⟨space,ab ▸ ad,cov,non,dl.symm ▸ cof⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
