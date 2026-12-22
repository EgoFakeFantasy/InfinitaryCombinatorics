import Formalizations.UniversalNull.KeyBook
import Formalizations.UniversalNull.DiagonalStage
import Formalizations.UniversalNull.KeySubaction

/-! The unary and key actions required for diagonal compression exist, and restriction to the key-preserving subgroup retains every local compression witness. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}
variable {F₀ B₀ R₀ I₀ J₀ Φ₀ Ψ₀ Γ₀ G₀ : M.Domain}
variable (grp : AutGroup_d M X R F₀) (sub : M.MemberSubset F₀ F)
    (rep : LabelAction_d pairs F₀ Y T G Γ) (alg : BooleanZF.Cba_d pairs Y T o)
open RandomInput
variable (hi : M.mem i w) (hn : M.mem n w) (fp : Pieces_d pairs w P X n f)

include cart fam rep grp sub in
theoremₛ to_fibres :
    ∃ H G₁ Γ₁, AutGroup_d M X R H ∧ (∀ f, M.mem f H ↔ M.mem f F₀ ∧ FixesKeys_d M f) ∧
      LabelAction_d pairs H Y T G₁ Γ₁ ∧ (∀ f h, ent f h Γ₁ ↔ M.mem f H ∧ ent f h Γ) ∧
      ∀ B D V Φ Ψ I, Compresses_d pairs w P B D V Φ Ψ I Γ →
        Compresses_d pairs w P B D V Φ Ψ I Γ₁ := by
  obtain_dep ⟨H,group,cut,inc⟩ := fibre_group Z cart fam grp sub
  obtain_dep ⟨G₁,Γ₁,small,read⟩ := sub_labels Z rep (H := H) (fun _ h => ((cut _).mp h).1)
  refine ⟨H,G₁,Γ₁,group,cut,small,read,?_⟩
  intro B D V Φ Ψ I comp q hq i hi U cu ne d hd
  obtain_dep ⟨m,hm,L,O,o,e,Δ,sm,lay,grid,kept,supp,hits⟩ := comp q hq i hi U cu ne d hd
  refine ⟨m,hm,L,O,o,e,Δ,sm,lay,grid,kept,?_,hits⟩
  intro f h fh
  obtain ⟨edge,s⟩ := supp _ _ fh
  exact ⟨(read _ _).mpr ⟨inc f (rep.1.input_mem_of_pairMember edge) i (supported_local s),edge⟩,s⟩

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate SpatialInputs_d / spatialInputs_m () bound in M using Λ :=
  ⟪∀ w P X F, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → Prefix.family_sat_l(w,P,X,F) →
    ∃ R π, autGroup_sat_l(X,R,F) ∧ Prefix.unaryBook_sat_l(w,P,F,π) ∧ inputModes_sat_l(w,P,π) ∧
    ∀ Y T G Γ, labelAction_sat_l(F,Y,T,G,Γ) →
    ∃ H G₁ Γ₁, autGroup_sat_l(X,R,H) ∧ (∀ f, f ∈ H ↔ f ∈ F ∧ fixesKeys_sat_l(f)) ∧
      labelAction_sat_l(H,Y,T,G₁,Γ₁) ∧ (∀ f h, entry_sat_l(f,h,Γ₁) ↔ f ∈ H ∧ entry_sat_l(f,h,Γ)) ∧
      (∀ B D V Φ Ψ I, compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ) →
        compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ₁)) ∧
      ∀ i ∈ w, ∃ ψ, Prefix.spatialBook_sat_l(w,P,H,ψ) ∧ inputModes_sat_l(w,P,ψ) ∧
        ∀ f h, entry_sat_l(f,h,ψ) → keyChart_sat_l(i,f,h)⟫

theoremₛ spatial_inputs : SpatialInputs_d pairs := by
  intro w P X F hw py cart fam
  obtain_dep ⟨R,group⟩ := spatial_group Z hw py cart fam
  obtain_dep ⟨π,book⟩ := unary_book Z hw py cart fam
  refine ⟨R,π,group,book,Or.inl ?_,?_⟩
  · intro f h fh
    obtain_dep ⟨n,_,fp⟩ := (fam f).mp (book.1.2.1 _ _ fh).1
    exact ⟨book.2 _ _ fh,X,n,fp⟩
  intro Y T G Γ rep
  obtain_dep ⟨H,G₁,Γ₁,sub,cut,small,res,comp⟩ :=
    to_fibres Z cart fam group (fun _ h => h) rep
  refine ⟨H,G₁,Γ₁,sub,cut,small,res,comp,?_⟩
  intro i hi
  obtain_dep ⟨ψ,bk,exactKey⟩ := key_book Z hw py cart fam (F₀ := H)
    (fun _ h => ((cut _).mp h).1) hi (fun _ h => ((cut _).mp h).2)
  exact ⟨ψ,bk,Or.inr fun _ _ fh => ⟨i,hi,fun _ _ _ _ p => (exactKey _ _ fh _ _).mpr p⟩,exactKey⟩

def spatialInputs : Sentence := ⟨spatialInputs_m,spatialInputs_m_freeClosed⟩

theoremₛ derives_spatialInputs : Derives ZFC spatialInputs := by
  apply Values.derive_on_countable_grounds
  intro N z _ _ η
  exact (spatialInputs_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 η).mpr (spatial_inputs z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
