import Formalizations.UniversalNull.IdleMotion
import Formalizations.UniversalNull.MoveSide
import Formalizations.UniversalNull.MajoritySeed

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples
open RandomInput BooleanZF
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
open Support
variable (part : PositivePart_d M D V z I J) {Γ Γ₁ Γ₂ H₁ δ : M.Domain}

theoremₛ fixed_tail (ff : fn h P P) (fixed : ∀ x, M.mem x U → ent x x h) :
    TailMap_d M w U h := by
  intro n hn
  refine ⟨n,hn,?_⟩
  intro x hx y hy agree a c xa yc
  exact ff.1.2 _ _ _ (fixed x hx) xa ▸ ff.1.2 _ _ _ (fixed y hy) yc ▸ agree

include hw py onto stage part in
/-- The automorphism on the base is contravariant in the diagonal construction.
Move the projected condition back before transporting the majority witness. -/
theoremₛ motion_majority (hx : M.mem X I) (cu : Clopen_d M w P U)
    (high : ∀ r, M.mem r B → ent r q R → HasMajority_d M B R b w X U r)
    (hp : M.mem p B) (qp : ent q p γ)
    (motion : IdleMotion_d pairs B R b C H₁ D V γ τ)
    (adm : Admissible_d pairs w P h l) (cf : Check_d M b h d)
    (named : NamedSpatial_d M B R A T d H₁)
    (fixed : ∀ x, M.mem x U → ent x x h) :
    ∃ Y, ent X Y τ ∧ M.mem Y I ∧
      ∀ a, M.mem a B → ent a p R → HasMajority_d M B R b w Y U a := by
  obtain_dep ⟨ord,_,top,_,_,names,pool,step,_,_,_,_,_,_,_,reg,alg,_⟩ := stage
  obtain_dep ⟨ρ,aut,fix,inv,diag⟩ := motion
  have auto := preserve_bottom Z alg diag.1 diag.2.1
  obtain ⟨xd,nz⟩ := (part.1 _).mp hx
  obtain_dep ⟨Y,xy⟩ := auto.total X xd
  have yd := (auto.domain _ _ xy).2
  refine ⟨Y,xy,(part.1 _).mpr ⟨yd,mt (auto.zero _ _ xy).mpr nz⟩,?_⟩
  intro a ha ap
  have pq := (inv p q).mpr ⟨hp,qp⟩
  obtain_dep ⟨r,ar⟩ := aut.total _ ha
  obtain_dep ⟨k,hk,kr,wit⟩ := high _ (aut.domain _ _ ar).2 ((aut.order _ _ _ _ ar pq).mp ap)
  obtain_dep ⟨v,vk⟩ := aut.onto k hk
  have fl x (h : M.mem x U) := (adm.1.2.2.1 _ _).mp (fixed x h)
  have pre : Pre_d M P h U U := by
    intro x
    refine ⟨fun h => ⟨cu.1 _ h,x,h,fixed x h⟩,?_⟩
    rintro ⟨_,y,hy,xy⟩
    exact adm.1.2.1.1.2 _ _ _ (fl y hy) ((adm.1.2.2.1 _ _).mp xy) ▸ hy
  exact ⟨v,(aut.domain _ _ vk).1,(aut.order _ _ _ _ vk ar).mpr kr,
    (witness_between Z enum onto hw py ord top names pool step reg aut fix adm cf named cu pre
      (fixed_tail Z adm.1.1 fixed) (fixed_tail Z adm.1.2.1 fl) xd yd
      ((diag.2.2 _ _).mp xy).2.2 vk).mpr wit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
