import MixedVictory
import FactorAt

/-! Use the existing successor generic theorem for the actual name picked by the adaptive plan. -/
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
local_alias "prior" => extension_l M zf B' R' B' (fun a => M.mem a B' ∧ Ω a)
local_alias "partG" => fun a => M.mem a B' ∧ Ω a

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row
variable (hd : ent π D F) (hv : ent π V G)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e : M.Domain → (large).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include hd hv gen chk

/-- The selected order is interpreted over the actual prefix. Its
generic filter is a set of the terminal extension. -/
theoremₛ Frame.factor (hi : M.mem i π) (hb : ent i B' F) (hr : ent i R' G)
    (pick : Pick_d M S i R N' t) :
    ∃ ι, PrefixMap Z B' R' D V Ω ι ∧
      ∃ φ : M.Domain → (prior).Domain,
        (∀ a s, Check_d M b a s → Qval_d M B' R' B' partG s (φ a)) ∧
        (∀ a y, y ∈ φ a ↔ ∃ x, M.mem x a ∧ φ x = y) ∧ Function.Injective φ ∧
        (∀ x, ι (φ x) = e x) ∧ ∃ q₀ H₀,
          Qval_d M B' R' B' partG N' q₀ ∧ (large).MemberSubset H₀ (ι (φ P)) ∧
          Generic_d (prior) (φ P) q₀ (φ P) (fun q => ι q ∈ H₀) := by
  have st := row.sys.stages _ _ _ hb hr
  have last := row.sys.stages _ _ _ hd hv
  have link := row.sys.links _ _ _ _ _ _ hb hr hd hv
    (row.plan.2.2.1.1.1.transitive.memberSubset hi)
  obtain_dep ⟨ι,h⟩ := prefix_model Z st.order last.order link gen
  obtain_dep ⟨φ,vals,all,one⟩ := check_map_l st.order zf h.generic
    (at_top st.order st.base st.top h.generic)
  refine ⟨ι,h,φ,vals,all,one,?_,?_⟩
  · intro x
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf st.base x
    exact qval_unique_l (h.names _ _ (vals _ _ cs)) (chk x s cs)
  obtain_dep ⟨j,sj,hj,sub⟩ := Escape.next_index Z row.sys.conditions.1
    row.len.2.2.1.predecessor_mem hi
  obtain_dep ⟨C',hc⟩ := (row.sys.conditions.2.2 j).mp hj
  obtain_dep ⟨V',hs⟩ := (row.sys.relations.2.2 j).mp hj
  have after := row.sys.stages _ _ _ hc hs
  obtain_dep ⟨_,k⟩ := prefix_model Z after.order last.order
    (row.sys.links _ _ _ _ _ _ hc hs hd hv sub) gen
  obtain ⟨named,step⟩ := row.loaded i j hj sj _ _ _ _ _ _ _ hb hr hc hs pick
  obtain_dep ⟨q₀,vq⟩ := name_value_l (R := R') (z := B') (U := partG) named.2.1
  obtain_dep ⟨H₀,inside,filter⟩ := lift_generic Z st.order after.order
    (row.sys.links _ _ _ _ _ _ hb hr hc hs (fun a ha => (sj a).mpr (.inl ha)))
    step named.2.2.2.1 h k (vals _ _ row.cp) vq
  exact ⟨q₀,H₀,vq,inside,filter⟩

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
