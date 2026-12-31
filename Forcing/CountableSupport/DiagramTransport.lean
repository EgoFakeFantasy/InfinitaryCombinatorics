import DiagramPadding
import ConeReadout

/-! Transport cones, dual cones and minima between a system and its codes. -/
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

/-- Both reductions are required. This supports forcing with
the original systems and reading minima with the coded systems. -/
def Presents (ψ : BinarySchema 1) (c N L : M.Domain) (S₀ : InternalRelation M) : Prop :=
  ∀ X Y T, M.IsPowerSetOf X N → M.IsPowerSetOf Y L → Represents_d M ψ c X Y T →
    (Cones.system M X Y T).Reduces S₀ pairs ∧ S₀.Reduces (Cones.system M X Y T) pairs

variable {ψ : BinarySchema 1} {S₀ : InternalRelation M}

theoremₛ Presents.cone (p : Presents Z ψ c N L S₀) :
    RealCone_d pairs ψ c N L D E ↔ S₀.Reduces (Cones.system M D D E) pairs := by
  constructor
  · rintro ⟨X,Y,T,px,py,r,h⟩
    exact (p X Y T px py r).2.trans Z ((Cones.cob_reduces Z).mp h)
  intro h
  obtainₛ X,px := ⟪𝒫(N)⟫
  obtainₛ Y,py := ⟪𝒫(L)⟫
  obtain_dep ⟨T,r⟩ := graph Z ψ c X Y
  exact ⟨X,Y,T,px,py,r,(Cones.cob_reduces Z).mpr ((p X Y T px py r).1.trans Z h)⟩

theoremₛ Presents.escape (p : Presents Z ψ c N L S₀) :
    RealCone_d pairs (opposite ψ) c L N D E ↔ S₀.dual.Reduces (Cones.system M D D E) pairs := by
  constructor
  · rintro ⟨Y,X,U,py,px,o,f,cone⟩
    obtain_dep ⟨T,r⟩ := graph Z ψ c X Y
    have opp : Cones.Opposite_d M X Y T U :=
      fun x hx y hy => (o y hy x hx).trans ((opposite_iff ψ M c x y).trans
        (not_congr (r x hx y hy).symm))
    exact (p X Y T px py r).1.dual.trans Z
      ((Cones.escape_reduces Z).mp ⟨f,(Cones.escape_iff Z opp).mpr cone⟩)
  intro h
  obtainₛ X,px := ⟪𝒫(N)⟫
  obtainₛ Y,py := ⟪𝒫(L)⟫
  obtain_dep ⟨T,r⟩ := graph Z ψ c X Y
  obtain_dep ⟨U,o⟩ := graph Z (opposite ψ) c Y X
  have opp : Cones.Opposite_d M X Y T U :=
    fun x hx y hy => (o y hy x hx).trans ((opposite_iff ψ M c x y).trans
      (not_congr (r x hx y hy).symm))
  obtain_dep ⟨f,hf⟩ := (Cones.escape_reduces Z).mpr ((p X Y T px py r).2.dual.trans Z h)
  exact ⟨Y,X,U,py,px,o,f,(Cones.escape_iff Z opp).mp hf⟩

theoremₛ Presents.numbers (p : Presents Z ψ c N L S₀) :
    Values_d pairs ψ c N L κ ρ ↔ S₀.dual.Minimum pairs κ ∧ S₀.Minimum pairs ρ := by
  constructor
  · rintro ⟨X,Y,T,px,py,r,h⟩
    obtain ⟨a,b⟩ := p X Y T px py r
    obtain ⟨lo,hi⟩ := (Cones.numbers_iff Z).mp h
    exact ⟨transfer Z b.dual a.dual lo,transfer Z a b hi⟩
  rintro ⟨lo,hi⟩
  obtainₛ X,px := ⟪𝒫(N)⟫
  obtainₛ Y,py := ⟪𝒫(L)⟫
  obtain_dep ⟨T,r⟩ := graph Z ψ c X Y
  obtain ⟨a,b⟩ := p X Y T px py r
  exact ⟨X,Y,T,px,py,r,(Cones.numbers_iff Z).mpr
    ⟨transfer Z a.dual b.dual lo,transfer Z b a hi⟩⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
