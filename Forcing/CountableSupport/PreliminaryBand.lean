import PreliminaryLift
import DiagramTransport

/-! Small bounds and two independent LCU witnesses for a single relation. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
open InternalRelation

variable (I : kpair_convention_l.Interpretation M) (ψ : BinarySchema 1) in
/-- A lower bound for the bounding number together with two
linearly cofinally unbounded families in the same universe. -/
set_predicate Band_d / band_m (c N L α τ β) in M using I, ψ :=
  ⟪∃ X Y T, Formula.satisfies_isPowerSet_iff(X,N) ∧
    Formula.satisfies_isPowerSet_iff(Y,L) ∧ Represents_d(c,X,Y,T) ∧
    ¬ Cones.unbounded_sat_l(X,Y,T,β) ∧
    Cones.lcu_sat_l(X,Y,T,α) ∧ Cones.lcu_sat_l(X,Y,T,τ)⟫

variable {ψ : BinarySchema 1}

/-- The graph outside the two domains is immaterial. -/
theoremₛ presents_graph (px : M.IsPowerSetOf X N) (py : M.IsPowerSetOf Y L)
    (code : Represents_d M ψ c X Y T) :
    Presents Z ψ c N L (Cones.system M X Y T) := by
  intro A B R pa pb r
  have ax := Z.1.eq_of_same_members A X fun i => (pa i).trans (px i).symm
  have by' := Z.1.eq_of_same_members B Y fun j => (pb j).trans (py j).symm
  subst A B
  obtain_dep ⟨u,fu,same⟩ := BaireCategory.identity_map Z (X := X)
    (Q := fun x => M.mem x X) (fun _ => Iff.rfl)
  obtain_dep ⟨v,fv,fixed⟩ := BaireCategory.identity_map Z (X := Y)
    (Q := fun y => M.mem y Y) (fun _ => Iff.rfl)
  refine ⟨⟨u,v,fu,fv,?_⟩,u,v,fu,fv,?_⟩
  · intro x a y b hx hy xa yb
    have h := same x a xa
    have k := fixed y b yb
    subst a b
    exact fun e => (r x hx y hy).mpr ((code x hx y hy).mp e)
  intro x a y b hx hy xa yb
  have h := same x a xa
  have k := fixed y b yb
  subst a b
  exact fun e => (code x hx y hy).mpr ((r x hx y hy).mp e)

theoremₛ band_escapes (a : M.IsLimitOrdinal α) (t : M.IsLimitOrdinal τ)
    (qa : Cones.Line_d M α Q) (rt : Cones.Line_d M τ R)
    (band : Band_d pairs ψ c N L α τ β) :
    RealCone_d pairs (opposite ψ) c L N α Q ∧
    RealCone_d pairs (opposite ψ) c L N τ R := by
  obtain_dep ⟨X,Y,T,px,py,code,_,l,r⟩ := band
  have p := presents_graph Z px py code
  exact ⟨(p.escape Z).mpr ((Cones.escape_reduces Z).mp ((Cones.line_iff Z a qa).mp l)),
    (p.escape Z).mpr ((Cones.escape_reduces Z).mp ((Cones.line_iff Z t rt).mp r))⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
