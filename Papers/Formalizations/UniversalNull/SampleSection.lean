import Formalizations.UniversalNull.PrincipalSample
import Formalizations.UniversalNull.PriceColumns
import Formalizations.UniversalNull.PartAdjunction
import Formalizations.UniversalNull.OrbitProduct

/-! The actual sample values of positive labels form a section. Its complete extension has exactly the sample image. -/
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
open Forest Insertion BooleanZF Support

theoremₛ sample_section (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (src : Cond_order_d M T R T) (hb : M.mem b T) (top : ∀ p, M.mem p T → ent p b R)
    (dst : Cond_order_d M C S C) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (reg : Regular_d M C S B V z) (alg : BooleanZF.Cba_d pairs B V z)
    (small : Regular_d M T R K L z) (base : Cba_d pairs K L z)
    (dom : ∀ p x, ent p x H → M.mem p T)
    (img : SampleImage_d zf T R b C S c K L B V z H F Q t f Y)
    (labels : Cba_d pairs A E o) (part : PositivePart_d M A E o T R)
    (pos : PositivePart_d M B V z I J) :
    ∃ h q, Cbh_d pairs A E o B V z h ∧ (∀ p r x, ent p x h → ent r x h → p = r) ∧
      ProjectSection_d pairs I J T R q F ∧
      (∀ p x, ent p x F ↔ M.mem p T ∧ ent p x h) ∧
      ∀ x, M.mem x Y ↔ ∃ p, ent p x h := by
  obtain_dep ⟨π,iso,raw,order⟩ := identify_part Z labels part small
  have first := labels.order_iso_l pairs base.toBoolean_d iso
    (fun _ _ _ _ u v => (order _ _ _ _ u v).symm)
  have data := img
  obtain_dep ⟨_,ff,_,_,_,_,_,hom,_,mono,ran,_⟩ := data
  obtain_dep ⟨h,fh,comp⟩ := compose_graph Z first hom
  have full := compose_complete Z first hom comp fh
  have inj : ∀ p r x, ent p x h → ent r x h → p = r := fun _ _ _ => compose_mono comp iso.1.2 mono
  have lift p x (px : ent p x F) : ent p x h := by
    have hp := ff.input_mem_of_pairMember px
    have ha := ((part.1 _).mp hp).1
    obtain_dep ⟨U,hu,pu⟩ := iso.1.1.2.2 _ ha
    have cut := ((raw p U).mp pu).2
    refine (comp _ _).mpr ⟨U,pu,principal_sample_value Z enum onto src hb top dst hc high reg alg
      small dom img px ⟨(small.1 _).mp hu,(cut _).mpr ⟨hp,labels.order.refl _ ha⟩,?_⟩⟩
    intro W ow pw r ru
    obtain ⟨rt,rp⟩ := (cut _).mp ru
    exact ow.2.1 _ _ hp ⟨rt,proper Z rt,(part.2 _ _).mpr ⟨rt,hp,rp⟩⟩ pw
  have fi : fn F T I := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro p hp
    obtain_dep ⟨x,hx,px⟩ := ff.2.2 p hp
    exact ⟨x,(pos.1 _).mpr ⟨hx,fun eq => ((part.1 _).mp hp).2 (inj _ _ _ (lift p x px)
      (eq.symm ▸ full.zero))⟩,px⟩
  obtain_dep ⟨q,pr,sec,_⟩ := part_adjunction Z labels alg part pos full inj fi lift
  refine ⟨h,q,full,inj,⟨pr,sec⟩,?_,?_⟩
  · intro p x
    refine ⟨fun px => ⟨ff.input_mem_of_pairMember px,lift p x px⟩,?_⟩
    rintro ⟨hp,px⟩
    obtain_dep ⟨y,_,py⟩ := ff.2.2 _ hp
    exact fh.1.2 _ _ _ (lift _ _ py) px ▸ py
  intro x
  rw [ran]
  constructor
  · rintro ⟨U,ux⟩
    obtain_dep ⟨p,_,pu⟩ := iso.2 _ (hom.function.input_mem_of_pairMember ux)
    exact ⟨p,(comp _ _).mpr ⟨U,pu,ux⟩⟩
  rintro ⟨p,px⟩
  obtain_dep ⟨U,_,ux⟩ := (comp _ _).mp px
  exact ⟨U,ux⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
