import Formalizations.UniversalNull.SelectSectionState
import Formalizations.UniversalNull.TableRadonNikodym

/-! The section table supplied by an arbitrary full input works at every later state, including names with a new range of values. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration

open RandomInput YesMetaZFC.SetTheory.InnerModel
variable {Ψ Φ : M.Domain}
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

include hw py stage table onto in
theoremₛ available_section (od : Cond_order_d M I J I) (hi : M.mem i I) :
    SectionAvailable_d M w K H z D V z X I J i := by
  obtain_dep ⟨ord,_,top,base,ba,names,_,step,big,_,_,_,_,pr,coord,reg,alg,emb,_⟩ := stage
  apply force_checked_row Z od hi enum onto sectionReady_m_freeClosed
  intro Ω gs e inj full η eq
  have zz := preserves_zfc_l od Z gs
  obtain_dep ⟨seq,surj⟩ := extension_countable_l zf (B := I) (R := J) (z := I) (G := Ω) enum onto
  obtain_dep ⟨N,O,rand⟩ := RandomInput.full_order Z hw py
  obtain_dep ⟨I₀,J₀,z',fam,em,rel,ground⟩ := ropen_completion_l zf rand.2.2.1
  have ez := Z.1.eq_of_same_members z' z (fun a => iff_of_false (em a) (base.2.1 a))
  subst z'
  have old : Forest.Regular_d M N O I₀ J₀ z := ⟨fam,em,rel⟩
  obtain_dep ⟨Λ,k₀,l₀,G₀,h₀,g,book,ck₀,cl₀,tab,ff₀,map₀,data,_⟩ :=
    random_conditioning Z enum onto w P N O I₀ J₀ z B R b K H A T t W C S D V f F E hw py rand old ground
      ord top base ba names step big reg alg pr coord emb
  obtain_dep ⟨Δ,code⟩ := mask_book Z w P N I₀
  obtain_dep ⟨⟨P',N',O',B',S',new,ro,ca⟩,all⟩ :=
    reopening Z hw py zz e inj full ord step big reg alg top names seq surj pr coord base emb
      book rand old ck₀ cl₀ tab ff₀ map₀ ba table ground data enum onto code
  obtain_dep ⟨_,_,_,_,_,_,ready⟩ := all _ _ _ _ _ new ro ca
  apply (sectionReady_sat_l (ip zz) zz.1 η).mpr
  rcases η with ⟨v,free⟩
  dsimp only at eq ⊢
  subst v
  intro σ cost
  obtain_dep ⟨u,_,price,sect,_⟩ := ready σ cost
  exact ⟨u,price,sect⟩

include hw stage table onto in
theoremₛ section_ground (cost : Charge_d pairs w K H z σ) :
    ∃ u, Charge_d pairs w D V z u ∧ SectionIntegral_d pairs w K H z σ X u := by
  have real := actual_realizations Z stage table
  obtain_dep ⟨ord,_,_,base,ba,_⟩ := stage
  obtain_dep ⟨_,_,_,_,_,_,_,tab⟩ := table
  obtain_dep ⟨J,I,H,F,tr,pan,_,uf,eq⟩ := votes_for_charge Z hw ba.toBoolean_d cost
  obtain_dep ⟨u,cu,cols⟩ := table_charge Z enum onto ord hw base ba tab real pan tr uf
  exact ⟨u,cu,J,I,H,F,pan,tr,uf,eq,cols⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
