import Formalizations.UniversalNull.DiagonalProduct
import Formalizations.UniversalNull.DiagonalAction

/-! The Boolean actions compose on the entire two-step completion. This
uses arbitrary matched conditions, without a density claim for old boxes. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}
variable {A' T' t' s' q' : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
  (ord : Cond_order_d M B R B)
local_alias "Ext" => extension_l M zf B R B
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ : M.Domain}
variable (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs f₁ P P)
    (gn : M.IsSetFunctionFromTo pairs f₂ P P) (unif : Uniform_d M w f₂)
    (comp : ∀ a b c, ent a b f₁ → ent b c f₂ → ent a c f₃)
    (c₁ : Check_d M b f₁ u₁) (c₂ : Check_d M b f₂ u₂) (c₃ : Check_d M b f₃ u₃)
    (one : NamedSpatial_d M B R A T u₁ H₁) (three : NamedSpatial_d M B R A T u₃ H₃)
include enum onto ord top names hw fn gn unif comp c₁ c₂ c₃ one three
variable (two : NamedSpatial_d M B R A T u₂ H₂)
    (step : Two_step_d M B R B b A T W C S)
    (a₁ : Aut_d M B R B g₁) (a₂ : Aut_d M B R B g₂) (fixed : ent b b g₁)
    (base : ∀ p r, ent p r g₃ ↔ ∃ q, ent p q g₂ ∧ ent q r g₁)
include two step a₁ a₂ fixed base

theoremₛ diagonal_product (pool : Name_pool_d M B A t W) (reg : Forest.Regular_d M C S D V z)
    (d₁ : Diagonal_d pairs B R C g₁ H₁ D V h₁) (d₂ : Diagonal_d pairs B R C g₂ H₂ D V h₂)
    (d₃ : Diagonal_d pairs B R C g₃ H₃ D V h₃) (ab : ent a c h₁) (cy : ent c Y h₂) : ent a Y h₃ := by
  have m₁ : FibreAut_d M B R A T H₁ := by balance [spatial_motion]
  have m₂ : FibreAut_d M B R A T H₂ := by balance [spatial_motion]
  have ha := d₁.1.1.1.input_mem_of_pairMember ab
  have hy := d₂.1.1.1.output_mem_of_pairMember cy
  obtain_dep ⟨L,hl,al⟩ := d₃.1.1.1.2.2 a ha
  have same x (hx : M.mem x C) : M.mem x L ↔ M.mem x Y := by
    obtain_dep ⟨u,hu,xu⟩ := match_forward Z enum onto ord top names pool step a₂ m₂ hx
    obtain_dep ⟨v,_,uv⟩ := match_forward Z enum onto ord top names pool step a₁ m₁ hu
    have xv : Match_d M B R C g₃ H₃ x v := by balance [match_product]
    exact (((d₃.2.2 a L).mp al).2.2 x v xv).trans
      ((((d₂.2.2 c Y).mp cy).2.2 x u xu).trans (((d₁.2.2 a c).mp ab).2.2 u v uv)).symm
  have eq := Z.1.eq_of_same_members L Y fun x =>
    ⟨fun h => (same x ((((reg.1 L).mp hl).1 x h).1)).mp h,
      fun h => (same x ((((reg.1 Y).mp hy).1 x h).1)).mpr h⟩
  exact eq ▸ al

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
