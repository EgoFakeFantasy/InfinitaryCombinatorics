import Formalizations.UniversalNull.DisjointKeys
import Formalizations.UniversalNull.CompressionFixed
import Formalizations.UniversalNull.ResponseFixed

/-! The remaining keys commute with the image of the local subgroup, including for nonfaithful actions. -/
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

include rep alg in
theoremₛ label_zero (fa : ent f a Γ) : Aut_d M Y T o a :=
  preserve_bottom Z alg (aut_bij_l Z.1 (KP.exists_pair kp) (label_aut Z rep fa))
    (label_aut Z rep fa).order

include cart fam grp sub rep alg in
theoremₛ commute_local (cut : ∀ f, M.mem f H ↔ M.mem f F₀ ∧ LocalOnly_d M w P j f)
    (res : ∀ f h, ent f h Γ₁ ↔ M.mem f H ∧ ent f h Γ)
    (small : LabelAction_d pairs H Y T G₁ Γ₁) (ne : i ≠ j) :
    CommutingKey_d M w P Y T o G₁ Γ i := by
  intro f a fa lf
  refine ⟨label_zero Z rep alg fa,?_⟩
  intro b hb x y u v xy xu uv
  obtain_dep ⟨g,gb'⟩ := (small.2.1 b).mp hb
  obtain ⟨hg,gb⟩ := (res _ _).mp gb'
  obtain ⟨mg,lg⟩ := (cut g).mp hg
  have mf := rep.1.input_mem_of_pairMember fa
  obtain_dep ⟨h,mh,comp⟩ := grp.2.2.2 _ mf _ mg
  obtain_dep ⟨c,_,hc⟩ := rep.1.2.2 _ mh
  have rev := disjoint_composite Z cart fam (sub _ mf) (sub _ mg) ne lf lg comp
  have xv := rep.2.2.2 _ _ _ _ _ _ gb fa hc rev _ _ _ xu uv
  obtain_dep ⟨t,xt,tv⟩ := (label_composite Z rep fa gb hc comp x v).mp xv
  exact (label_aut Z rep fa).functional _ _ _ xt xy ▸ tv

include rep in
theoremₛ restrict_compression (cut : ∀ f, M.mem f H ↔ M.mem f F₀ ∧ LocalOnly_d M w P i f)
    (res : ∀ f h, ent f h Γ₁ ↔ M.mem f H ∧ ent f h Γ)
    (key : CompressKey_d pairs w P B D V Φ Ψ I Γ i) :
    CompressKey_d pairs w P B D V Φ Ψ I Γ₁ i := by
  intro q hq U cu ne d hd
  obtain_dep ⟨m,hm,L,O,o,e,Δ,sm,lay,grid,kept,supp,hits⟩ := key q hq U cu ne d hd
  refine ⟨m,hm,L,O,o,e,Δ,sm,lay,grid,kept,?_,hits⟩
  intro f h fh
  obtain ⟨edge,s⟩ := supp f h fh
  exact ⟨(res _ _).mpr ⟨(cut _).mpr ⟨rep.1.input_mem_of_pairMember edge,supported_local s⟩,edge⟩,s⟩

include cart fam grp sub rep alg in
theoremₛ key_subaction (j : M.Domain) :
    ∃ H G₁ Γ₁ Q, AutGroup_d M X R H ∧
      (∀ f, M.mem f H ↔ M.mem f F₀ ∧ LocalOnly_d M w P j f) ∧
      LabelAction_d pairs H Y T G₁ Γ₁ ∧ (∀ f h, ent f h Γ₁ ↔ M.mem f H ∧ ent f h Γ) ∧
      AutGroup_d M Y T G₁ ∧ Action_d pairs Y T G₁ Q ∧
      (∀ i, i ≠ j → CommutingKey_d M w P Y T o G₁ Γ i) ∧
      ∀ B D V Φ Ψ I, CompressKey_d pairs w P B D V Φ Ψ I Γ j →
        CompressKey_d pairs w P B D V Φ Ψ I Γ₁ j := by
  obtain_dep ⟨H,group,cut⟩ := local_labels Z cart grp j
  obtain_dep ⟨G₁,Γ₁,small,res⟩ := sub_labels Z rep (H := H) (fun f hf => ((cut _).mp hf).1)
  obtain_dep ⟨Q,act⟩ := label_fixed Z group small
  exact ⟨H,G₁,Γ₁,Q,group,cut,small,res,label_group Z group small,act,
    fun _ ne => commute_local Z cart fam grp sub rep alg cut res small ne,
    fun _ _ _ _ _ _ => restrict_compression Z rep cut res⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
