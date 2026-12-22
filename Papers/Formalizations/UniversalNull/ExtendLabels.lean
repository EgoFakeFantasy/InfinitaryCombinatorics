import Formalizations.UniversalNull.LabelMotion
import Formalizations.UniversalNull.CompressionDiagonal

/-! A single internal action graph on the recomputed full random algebra. The lifted image need not be indexed by distinct ground automorphisms. -/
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
open RandomInput
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (base : BooleanZF.Cba_d pairs Y L o) (act : Action_d pairs Y L G Q)
    (part : PositivePart_d M Y L o B R)
    (grp : AutGroup_d M X U F) (rep : LabelAction_d pairs F Y L G Γ)
    (book : SpatialBook_d pairs w P F π)
local_alias "lmv" => LabelMotion_d pairs w P B R b A T C D V Γ π

include hw py cart enum onto ord top names pool step big reg base act part grp rep book in
theoremₛ label_extension :
    ∃ G₁ Γ₁ Q₁, LabelAction_d pairs F D V G₁ Γ₁ ∧
      (∀ f h, ent f h Γ₁ ↔ M.mem f F ∧ lmv f h) ∧
      AutGroup_d M D V G₁ ∧ Action_d pairs D V G₁ Q₁ ∧
      SpatialLifts_d pairs w P B R b A T C D V Γ Γ₁ π := by
  have lift f (hf : M.mem f F) : ∃ h, lmv f h :=
    label_motion Z hw py enum onto ord top names pool step big reg base act part grp rep book hf
  have auto {f h} (_ : M.mem f F) (fh : lmv f h) := label_order Z fh
  have comp {f₁ f₂ f₃ h₁ h₂ h₃} (hf : M.mem f₁ F) (_ : M.mem f₂ F) (_ : M.mem f₃ F)
      (one : lmv f₁ h₁) (two : lmv f₂ h₂) (three : lmv f₃ h₃)
      (law : Composite_d M f₁ f₂ f₃) {x y u} (xy : ent x y h₁) (yu : ent y u h₂) :=
    label_product Z hw cart enum onto ord top names pool step reg grp rep book hf one two three law xy yu
  obtainₛ N,space := ⟪D ⟶ D⟫ using pairs
  obtainₛ Γ₁,ff,read := ⟪f ∈ F ↦ h ∈ N | labelMotion_sat_l(w,P,B,R,b,A,T,C,D,V,Γ,π,f,h)⟫ using pairs
  case unique => exact fun _ hf _ _ one two => image_unique Z grp (moved := lmv) auto lift comp hf one two
  case bound =>
    exact fun _ h hf fh => (space h).mpr (aut_bij_l Z.1 (KP.exists_pair kp) (auto hf fh)).1.1
  obtainₛ G₁,ran := ⟪ranₛ(Γ₁)⟫
  have ontoG : fn Γ₁ F G₁ := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro f hf
    obtain_dep ⟨h,_,fh⟩ := ff.2.2 _ hf
    exact ⟨h,(ran h).mpr ⟨f,fh⟩,fh⟩
  have group := push_group Z grp (moved := lmv) auto comp ontoG ran (fun _ _ fh => ((read _ _).mp fh).2)
  obtainₛ Q₁,cut := ⟪x ∈ D | ∀ h ∈ G₁, entry_sat_l(x,x,h)⟫
  refine ⟨G₁,Γ₁,Q₁,⟨ontoG,ran,group.1,?_⟩,read,group,action_of_group Z group cut,?_⟩
  · intro f g j a b c fa gb jc law x y u xy yu
    obtain ⟨hf,one⟩ := (read _ _).mp fa
    obtain ⟨hg,two⟩ := (read _ _).mp gb
    obtain ⟨hj,three⟩ := (read _ _).mp jc
    exact comp hf hg hj one two three law xy yu
  intro f g fg
  obtain_dep ⟨k,ak,_,sk⟩ := positive_action Z base act part step.base top
    (rep.1.output_mem_of_pairMember fg)
  obtain_dep ⟨h,_,fh⟩ := ontoG.2.2 _ (rep.1.input_mem_of_pairMember fg)
  obtain_dep ⟨_,a,H,l,r,d,fa,motion,adm,cf,named,fl⟩ := (read _ _).mp fh
  have eq := rep.1.1.2 _ _ _ fa fg
  subst a
  exact ⟨fun p hp q pq => (ak.domain _ _ (sk _ hp _ pq)).2,h,H,l,r,d,fh,motion,adm,cf,named,fl⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
