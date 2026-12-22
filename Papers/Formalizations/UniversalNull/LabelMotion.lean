import Formalizations.UniversalNull.LabelAction
import Formalizations.UniversalNull.IdleMotion
import Formalizations.UniversalNull.SpatialBook

/-! Covariant action on a full random extension. Pullback on the base uses inverse moves, while the spatial maps compose in the order of the labels. -/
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

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate LabelMotion_d / labelMotion_m (w P B R b A T C D V Γ π f h) in M using Λ :=
  ⟪∃ g H l r d, entry_sat_l(f,g,Γ) ∧ idleMotion_sat_l(B,R,b,C,H,D,V,g,h) ∧
    RandomInput.admissible_sat_l(w,P,l,r) ∧ check_sat_l(b,l,d) ∧
    RandomInput.namedSpatial_sat_l(B,R,A,T,d,H) ∧ entry_sat_l(f,l,π)⟫

theoremₛ label_order (one : lmv f h) : Aut_d M D V D h := by
  obtain_dep ⟨_,_,_,_,_,_,motion,_⟩ := one
  exact idle_order Z motion

include hw py enum onto ord top names pool step big reg base act part grp rep book in
theoremₛ label_motion (hf : M.mem f F) : ∃ h, lmv f h := by
  obtain_dep ⟨g,hg,fg⟩ := rep.1.2.2 _ hf
  obtain_dep ⟨l,fl⟩ := book.1 f hf
  obtain_dep ⟨_,r,adm⟩ := book.2.1 _ _ fl
  obtain_dep ⟨d,H,cf,_,named⟩ := spatial_name Z enum onto ord top names hw py adm step.base
  have motion := spatial_motion Z enum onto ord names named
  obtain_dep ⟨h,gh⟩ := idle_motion Z enum onto ord top names pool step big reg base
    (label_group Z grp rep) act part motion hg
  exact ⟨h,g,H,l,r,d,fg,gh,adm,cf,named,fl⟩

include hw cart enum onto ord top names pool step reg grp rep book in
theoremₛ label_product (hf : M.mem f₁ F)
    (one : lmv f₁ h₁) (two : lmv f₂ h₂) (three : lmv f₃ h₃)
    (comp : Composite_d M f₁ f₂ f₃) (xy : ent x y h₁) (yu : ent y u h₂) : ent x u h₃ := by
  obtain_dep ⟨g₁,H₁,l₁,_,_,fg₁,m₁,adm₁,cf₁,n₁,fl₁⟩ := one
  obtain_dep ⟨g₂,H₂,l₂,_,_,fg₂,m₂,adm₂,cf₂,n₂,fl₂⟩ := two
  obtain_dep ⟨g₃,H₃,l₃,_,_,fg₃,m₃,_,cf₃,n₃,fl₃⟩ := three
  have baseComp := label_composite Z rep fg₁ fg₂ fg₃ comp
  have move := book.2.2 _ _ _ _ _ _ fl₁ fl₂ fl₃
    (point_composite Z cart (aut_bij_l Z.1 (KP.exists_pair kp) (grp.1 _ hf)).1.1 comp)
  obtain_dep ⟨k₁,a₁,fix,r₁,d₁⟩ := m₁
  obtain_dep ⟨k₂,a₂,_,r₂,d₂⟩ := m₂
  obtain_dep ⟨k₃,_,_,r₃,d₃⟩ := m₃
  have base' p r : ent p r k₃ ↔ ∃ q, ent p q k₂ ∧ ent q r k₁ := by
    rw [r₃ p r,baseComp r p]
    constructor
    · rintro ⟨hp,q,rq,qp⟩
      have pq := (r₂ _ _).mpr ⟨hp,qp⟩
      exact ⟨q,pq,(r₁ _ _).mpr ⟨(a₂.domain _ _ pq).2,rq⟩⟩
    rintro ⟨q,pq,qr⟩
    exact ⟨(a₂.domain _ _ pq).1,q,((r₁ _ _).mp qr).2,((r₂ _ _).mp pq).2⟩
  exact diagonal_product Z enum onto ord top names hw adm₁.1.1 adm₂.1.1 adm₂.1.2.2.2.1
    move cf₁ cf₂ cf₃ n₁ n₃ n₂ step a₁ a₂ fix base' pool reg d₁ d₂ d₃ xy yu

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
