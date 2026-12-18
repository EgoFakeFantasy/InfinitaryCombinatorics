import ConeTriple

/-! Calculate both exact values from the three cones in the extension. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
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
variable (I : kpair_convention_l.Interpretation M) (ψ : BinarySchema 1) in
/-- Both minima are taken over the full power sets of N and L. -/
set_predicate Values_d / values_m (c N L κ ρ) in M using I, ψ :=
  ⟪∃ X Y T, Formula.satisfies_isPowerSet_iff(X,N) ∧ Formula.satisfies_isPowerSet_iff(Y,L) ∧
    Represents_d(c,X,Y,T) ∧ Cones.numbers_sat_l(X,Y,T,κ,ρ)⟫

theoremₛ read_escape {ψ : BinarySchema 1} (px : M.IsPowerSetOf X N) (py : M.IsPowerSetOf Y L)
    (test : Represents_d M ψ c X Y T) (dual : RealCone_d pairs (opposite ψ) c L N S E) :
    ∃ f, Cones.Escape_d pairs X Y T S E f := by
  obtain_dep ⟨Y',X',U,py',px',opp,f,hf⟩ := dual
  have eqx := Z.1.eq_of_same_members X' X fun x => (px' x).trans (px x).symm
  have eqy := Z.1.eq_of_same_members Y' Y fun y => (py' y).trans (py y).symm
  subst X' Y'
  have edge : Cones.Opposite_d M X Y T U :=
    fun x hx y hy => (opp y hy x hx).trans
      ((opposite_iff ψ M c x y).trans (not_congr (test x hx y hy).symm))
  exact ⟨f,(Cones.escape_iff Z edge).mpr hf⟩

theoremₛ read_numbers {ψ : BinarySchema 1} (lo : M.IsCardinal pairs κ)
    (hi : M.IsCardinal pairs ρ) (u : Cones.Index_d pairs X E κ ρ)
    (v : Cones.Index_d pairs Y Q ρ ρ) (t : Cones.Index_d pairs U R κ κ)
    (cone : RealCone_d pairs ψ c N L X E)
    (d : RealCone_d pairs (opposite ψ) c L N Y Q)
    (a : RealCone_d pairs (opposite ψ) c L N U R) :
    Values_d pairs ψ c N L κ ρ := by
  obtain_dep ⟨P,W,T,p,q,code,h⟩ := cone
  obtain_dep ⟨f,first⟩ := read_escape Z p q code a
  obtain_dep ⟨g,last⟩ := read_escape Z p q code d
  exact ⟨P,W,T,p,q,code,Cones.exact_numbers Z lo hi u h t first v last⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
