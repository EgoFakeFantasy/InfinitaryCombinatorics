import MaximumExtension
import MaximumReduction

/-! The strict model and syntactic consistency transfer from the preliminary input. -/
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
/-- A syntactic consistency assumption gives an externally
enumerable ground. Its ω and well-foundedness are unrestricted. -/
theoremₛ ground_of_consistency {σ : Sentence} (h : Consistent (Values.withSentence σ)) :
    ∃ N : Structure.{0}, N.Models (Values.withSentence σ) ∧
      ∃ e : Nat → N.Domain, Function.Surjective e := by
  have ext : Derives (Values.withSentence σ) Axioms.extensionality := by
    have member : fo_theory (Values.withSentence σ) (fo_sentence Axioms.extensionality) :=
      ⟨_,Or.inl (.zf .extensionality),rfl⟩
    unfold YesMetaZFC.SetTheory.Definitional.Project.Derives
    simpa [Logic.FirstOrder.Formula.fromSentence, Logic.FirstOrder.Renaming.emptyFree] using
      (Logic.FirstOrder.Derives.theory_axiom (free := []) (Γ := []) member)
  obtain ⟨U,model⟩ := (Logic.FirstOrder.Completeness.consistent_iff_exists_model
    (Automation.SyntaxNatCoding.schedule pure_symbols_l)).mp h
  have he := FirstOrderSemantics.extensional_iff_l.mp
    (Logic.FirstOrder.Derives.semantically_entails ext U model)
  have n := (FirstOrderSemantics.models_iff he (Values.withSentence σ)).mp model
  let W := FirstOrderSemantics.reduct U
  obtain ⟨x⟩ := W.nonempty
  obtain_dep ⟨N,_,transfer,_,_,e,surj⟩ :=
    FirstOrderSemantics.countable_env_l W n.1 (Definable.nilEnv x)
  exact ⟨N,(transfer _).mpr n,e,surj⟩

theoremₛ extension_of_inputs (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (init : Inputs_d pairs) : ∃ N : Structure.{u}, N.Models (Values.withSentence maximum) := by
  obtain_dep ⟨w,hw⟩ := ZF.exists_omega zf
  obtain_dep ⟨γ,ℓ₀,ℓ₁,ℓ₂,ℓ₃,ℓ₄,ℓ₅,ℓ₆,ℓ₇,t,strict⟩ := strict_targets Z hw
  obtain_dep ⟨D,V,b,O,_,hb,_,_,force⟩ :=
    construct Z enum surj init w γ ℓ₀ ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ ℓ₇ t
  obtain_dep ⟨H,gen,gb⟩ := internal_generic_l O enum surj hb (nz Z hb)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
  refine ⟨extension_l M zf D V D H,ez.1,fun s hs => ?_⟩
  rcases hs with ax | eq
  · exact ez.2 s ax
  subst s
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (maximum_sat_l (pairing ez) ez.1 ⟨Fin.elim0,f⟩).mpr
    (read_strict Z O gen e chk full inj ez gb strict force)

/-- Relative to the preliminary forcing statement. This step
also produces the model without assuming that ZFC is true in
any specified transitive set. -/
theoremₛ relative_to_inputs (h : Consistent (Values.withSentence inputs)) :
    Consistent (Values.withSentence maximum) := by
  obtain_dep ⟨N,n,e,surj⟩ := ground_of_consistency h
  have z : N.Models ZFC := ⟨n.1,fun s hs => n.2 s (Or.inl hs)⟩
  have sat := n.2 inputs (Or.inr rfl)
  rw [Structure.satisfiesSentence_iff] at sat
  obtain_dep ⟨_,model⟩ := extension_of_inputs z e surj
    ((inputs_sat_l (pairing z) z.1 (Definable.nilEnv (e 0))).mp (sat (fun _ => e 0)))
  exact FirstOrderSemantics.consistent_l model

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
