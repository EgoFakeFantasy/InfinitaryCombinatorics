import SmallAbsolute
import SmallHandles

/-! A specified ground σ-linked factor can use the very same checked names throughout the iteration. Its colouring is absolute. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Small
open Eventual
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
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
theoremₛ checked (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (fixed₀ : Fixed_d pairs w b δ P Y A H W E T Q B)
    (hi : M.mem i δ) (seq : M.IsSequenceOfLength pairs S i) (term : Terminal_d pairs w b S i D V)
    (cp : Check_d M b P R) (ct : Check_d M b o t)
    (debts : Ledger_d pairs w i b t P D V H B L)
    (req : ∀ h, M.mem h H → ∀ X R U, Pick_d M L h X R U → Requests_d pairs w D V X R U)
    (pr : Coded_d pairs P J o A X K u f)
    (pre : Preord_d M X K) (top' : Top_d (M := M) X K u) (linked : Linked_d pairs w X K)
    (cj : Check_d M b J N) (tag : key x R N t) :
    Install_d pairs w b t P H B S x := by
  obtain_dep ⟨j,F,G,sj,it,hd,hv⟩ := term
  have row := it.1.stages i D V hd hv
  have nn := check_name_l M (check_range_l M zf) row.base cj
  apply install Z enum onto hw fixed₀ hi debts seq ⟨j,F,G,sj,it,hd,hv⟩ cp ct nn tag
  intro Ω gen K₀ e chk full inj ez G' q read vq
  have nat := image_omega_l (hEN := ez.1) e inj full zf
    (internal_foundation_l row.order zf gen) hw
    (fun U => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) U (e w))
  obtain_dep ⟨F',bank'⟩ := fund Z ez e inj full row.order gen read hw nat debts req
  have h := image_code Z ez e inj full pr
  have ep := image_preord Z ez e inj full pre
  have eq := qval_unique_l vq (chk J N cj)
  subst q
  exact ⟨preorder ez h ep,terminal ez h (image_top Z ez e inj full top'),
    ccc ez h ep (linked_ccc ez (image_linked Z ez e inj full linked)),
    F',bank',handles ez h ep (available Z ez e inj full debts bank') (e Y) (e W)⟩

end Guardrail.Small
end InfinitaryCombinatorics.CountableSupport
