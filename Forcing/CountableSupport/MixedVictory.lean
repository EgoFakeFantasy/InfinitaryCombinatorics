import MixedEstimates

/-! Carry the three prediction estimates and the independent guardrail escape argument to the terminal extension. -/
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
open Prediction

variable (row : Frame pairs w α μ ν θ ρ ℓ c N b π δ L P o Y A H W E T Q B J g R t K Q₀ L₀ S F G)
include row

theoremₛ Frame.later (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (tar : Target_d pairs w κ) (mode : Mode pairs w μ ρ ℓ κ X) :
    Later_d M w κ b t P R X δ S F G := by
  intro i j hj sj _ D V hd hv
  have hi : M.mem i π := by
    rcases (row.len.2.2.1 j).mp hj with h | eq
    · exact row.plan.2.2.1.1.1.transitive j h i sj.predecessor_mem
    exact Z.1.eq_of_same_members j π eq ▸ sj.predecessor_mem
  obtain_dep ⟨N',pick,act⟩ := row.hist i hi D V hd hv
  obtain_dep ⟨B',hb⟩ := (row.sys.conditions.2.2 j).mp hj
  obtain_dep ⟨R',hr⟩ := (row.sys.relations.2.2 j).mp hj
  have named := (row.loaded i j hj sj _ _ _ _ _ _ _ hd hv hb hr pick).1
  exact ⟨N',pick,Prediction.force Z enum onto (row.sys.stages _ _ _ hd hv)
    named.2.1 (Frame.passes Z row hd hv act named tar mode)⟩

variable (hd : ent π D F) (hv : ent π V G)
    (gen : Generic_d M D V D Ω) (ez : (large).Models ZFC)
    (e : M.Domain → (large).Domain) (chk : ∀ a s, Check_d M b a s → Qval_d M D V D Ω s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ z, M.mem z a ∧ e z = y)
    (inj : Function.Injective e)
include hd hv gen chk full inj ez

theoremₛ Frame.victory (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sub : M.MemberSubset κ α) (tar : Target_d pairs w κ)
    (legal : Alphabet_d M w X) (mode : Mode pairs w μ ρ ℓ κ X) :
    Victory_d (pairing ez) (e w) (e κ) (e X) :=
  Prediction.result Z enum onto (Frame.mix Z row) (Frame.first Z row sub) tar legal
    (Frame.later Z row enum onto tar mode) hd hv
    (fun i hi => row.len.2.2.2.1 i (sub i hi)) gen ez e chk full inj

theoremₛ Frame.escapes (sub : M.MemberSubset κ α) (tar : Target_d pairs w κ)
    (lt : M.mem θ κ) : ∃ f, Escapes_d (pairing ez) (e w) (e κ) f := by
  have base := row.sys.stages _ _ _ hd hv
  exact Escape.block Z row.scale.hw row.fixed₀ row.sys row.fs row.along row.loaded hd hv
    (fun i hi => row.len.2.2.2.1 i (sub i hi)) row.cp row.ck
    (fun _ hi => history_free Z row.sys row.len.2.2.1 row.hist
      (row.len.2.2.2.1 _ (sub _ hi)) (row.plan.2.1 _ (sub _ hi)))
    tar row.scale.it lt row.sy row.ct row.top row.pre row.book gen
    (at_top base.order base.base base.top gen) ez e chk full inj

end Guardrail.Preliminary
end InfinitaryCombinatorics.CountableSupport
