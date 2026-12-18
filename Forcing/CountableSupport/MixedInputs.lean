import MixedBands
import MaximumReduction

/-! Supply the preliminary forcing required by the complete suborder construction. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Preliminary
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
variable {π ℓ ν₀ ν₁ ν₂ ν₃ θ₀ θ₁ θ₂ θ₃ θ₄ θ₅ θ₆ θ₇ : M.Domain}
open Bookkeeping
local_alias "key" => Matrix.Triple_d M
variable {P₀ R₀ T₀ B₀ A₀ Q₀ F₀ V₀ D₀ G₀ S₀ W₀ U₀ J₀ K₀ X₀ Y₀ L₀ H₀ N₀ E₀ : M.Domain}
open DiagramCodes

theoremₛ realize_inputs (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Inputs_d pairs := by
  intro w α μ ν θ₂ θ θ₄ ρ θ₆ ℓ lvl
  obtain_dep ⟨N,c₁,h,layout'⟩ := DiagramCodes.layout Z lvl.1
  obtain_dep ⟨c,j₁,tag,alpha,part⟩ := layout'.2.2.1
  obtain_dep ⟨b,π,δ,L,P,o,Y,A,H,W,E,T,Q,B,J,g,R,t,K,Q₀,L₀,S,F,G,row⟩ :=
    build_frame Z enum onto (sizes Z lvl) alpha layout'.2.1
  obtain_dep ⟨D,V,hd,hv⟩ := Frame.last Z row
  have st := row.sys.stages _ _ _ hd hv
  refine ⟨D,V,b,st.order,row.cc _ _ _ hd hv,st.base,st.top,N,c₁,h,layout',?_,?_,?_,?_⟩
  · apply force_band Z st.order st.base st.top enum onto
    intro Ω gen U e chk full inj ez
    exact (Frame.bands Z row hd hv gen ez e chk full inj enum onto lvl tag part layout').1
  · apply force_band Z st.order st.base st.top enum onto
    intro Ω gen U e chk full inj ez
    exact (Frame.bands Z row hd hv gen ez e chk full inj enum onto lvl tag part layout').2.1
  · apply force_band Z st.order st.base st.top enum onto
    intro Ω gen U e chk full inj ez
    exact (Frame.bands Z row hd hv gen ez e chk full inj enum onto lvl tag part layout').2.2.1
  · apply force_band Z st.order st.base st.top enum onto
    intro Ω gen U e chk full inj ez
    exact (Frame.bands Z row hd hv gen ez e chk full inj enum onto lvl tag part layout').2.2.2

/-- No extra premise on an initial forcing or any large cardinal. -/
theoremₛ derives_inputs : Derives ZFC inputs := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  exact (inputs_sat_l (pairing C) C.1 η).mpr (realize_inputs C enum onto)

/-- Prescribed regular values in the target order, allowing ties, with
a continuum closed under countable powers. -/
theoremₛ derives_construction : Derives ZFC construction :=
  construction_of_inputs derives_inputs

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
