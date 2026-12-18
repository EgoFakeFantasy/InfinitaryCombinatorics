import ConeControl

/-! A direct cone and the two independent escape families on one suborder. -/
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
section
variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (ψ : BinarySchema 1)

/-- The direct cone and two dual cones supplied by the preliminary
forcing. Only the underlying sets N and L have to be countable.
The parameter c can encode arbitrary ground data. -/
set_predicate Supply_d / supply_m (w D V b c N L α τ β S E Q R) in M using I, hE :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(N,w) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(L,w) ∧ Triple_d(α,τ,β,S,E,Q,R) ∧
    On_d[ψ] (D,V,b,c,N,L,S,E) ∧ on_sat_l[opposite ψ] (D,V,b,c,L,N,α,Q) ∧
    on_sat_l[opposite ψ] (D,V,b,c,L,N,τ,R)⟫

set_predicate Evidence_d / evidence_m (D V b c N L κ ρ) in M using I, hE :=
  ⟪∃ X E Y Q U R, Cones.index_sat_l(X,E,κ,ρ) ∧
    Cones.index_sat_l(Y,Q,ρ,ρ) ∧ Cones.index_sat_l(U,R,κ,κ) ∧
    On_d[ψ] (D,V,b,c,N,L,X,E) ∧ on_sat_l[opposite ψ] (D,V,b,c,L,N,Y,Q) ∧
    on_sat_l[opposite ψ] (D,V,b,c,L,N,U,R)⟫
end

variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (hw : M.IsOmega w) (O : order D V D) (cc : Ccc_d M pairs w D V D)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj hw O cc hb top

theoremₛ triple_control {ψ : BinarySchema 1} (abs : Absolute.{u} ψ.code.erase)
    (hi : card w τ) (lo : card w β)
    (g : Supply_d pairs ψ w D V b c N L α τ β S E Q R) :
    Controls Z w (fun H => ∀ B V' κ ρ, Trace_d M D H B → RegularPart_d pairs w D V B V' →
      M.mem b B → Marks_d pairs α τ κ ρ S E Q R H → Evidence_d pairs ψ B V' b c N L κ ρ) := by
  obtain ⟨sn,sl,⟨o₀,d₀,o₁,d₁,o₂,d₂⟩,f₀,f₁,f₂⟩ := g
  have dual : Absolute.{u} (opposite ψ).code.erase := absolute_opposite ψ abs
  have a := control Z enum surj hw O cc hb top abs sn sl o₀
    (fun A sub sz => d₀ A sub (compose_size Z sz lo)) f₀
  have v := control Z enum surj hw O cc hb top dual sl sn o₁
    (fun A sub sz => d₁ A sub (compose_size Z sz hi)) f₁
  have t := control Z enum surj hw O cc hb top dual sl sn o₂
    (fun A sub sz => d₂ A sub (compose_size Z sz lo)) f₂
  apply Controls.map Z (Controls.and Z hw a (Controls.and Z hw v t))
  rintro H ⟨m,n,l⟩ B V' κ ρ tr reg bb marks
  obtain_dep ⟨X,Y,U,sx,ix,ay,iy,tu,iu⟩ := marks
  exact ⟨X,E,Y,Q,U,R,ix,iy,iu,m B V' X tr reg bb sx,n B V' Y tr reg bb ay,l B V' U tr reg bb tu⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport
