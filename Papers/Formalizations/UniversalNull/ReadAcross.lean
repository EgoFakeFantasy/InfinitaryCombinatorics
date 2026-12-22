import Formalizations.UniversalNull.LowerReadings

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
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (represented : ∀ x, M.mem x d → ∃ y, M.mem y X ∧
    ∀ p P, M.mem p f → ent p P Φ → (ent p x R ↔ ent P y V))

variable (M : Structure.{u}) in
set_predicate ReadAcross_d / readAcross_m (f R V Φ x y) in M :=
  ⟪∀ p P, p ∈ f → entry_sat_l(p,P,Φ) →
    (entry_sat_l(p,x,R) ↔ entry_sat_l(P,y,V))⟫

/- No functionality is required of the input. Each old condition
    can have any number of readings with the same lower cone. -/
include Z represented in
theoremₛ table_across (H : M.Domain) :
    ∃ J, ∀ t p P, M.mem p f → ent p P Φ →
      (Present_d M d R H t p ↔ Present_d M X V J t P) := by
  obtainₛ U,un := ⟪⋃H⟫
  obtainₛ W,uw := ⟪⋃U⟫
  obtainₛ E,join := ⟪W ∪ X⟫
  obtainₛ J,_gr,rule := ⟪t,y ∈ E | ∃ x ∈ d, readAcross_sat_l(f,R,V,Φ,x,y) ∧
    entry_sat_l(t,x,H)⟫ using pairs
  have dom t x (tx : ent t x H) : M.mem t W := by
    obtain_dep ⟨v,⟨_,r,_,tr,vr⟩,vh⟩ := tx
    exact (uw _).mpr ⟨r,(un _).mpr ⟨v,vh,(vr _).mpr (.inr rfl)⟩,(tr _).mpr (.inl rfl)⟩
  refine ⟨J,?_⟩
  intro t p P hp pp'
  constructor
  · rintro ⟨x,hx,px,tx⟩
    obtain_dep ⟨y,hy,law⟩ := represented _ hx
    exact ⟨y,hy,(law _ _ hp pp').mp px,(rule _ _).mpr
      ⟨(join _).mpr (.inl (dom _ _ tx)),(join _).mpr (.inr hy),x,hx,law,tx⟩⟩
  rintro ⟨y,_,py,ty⟩
  obtain_dep ⟨_,_,x,hx,law,tx⟩ := (rule _ _).mp ty
  exact ⟨x,hx,(law _ _ hp pp').mpr py,tx⟩

include Z represented in
theoremₛ says_across (H : M.Domain) :
    ∃ J, ∀ n i p P, M.mem p f → ent p P Φ →
      (Says_d M d R H n i p ↔ Says_d M X V J n i P) := by
  obtain_dep ⟨J,law⟩ := table_across Z represented H
  refine ⟨J,?_⟩
  intro n i p P hp pp'
  constructor
  · rintro ⟨x,hx,px,t,tn,tx⟩
    obtain_dep ⟨y,hy,py,ty⟩ := (law _ _ _ hp pp').mp ⟨x,hx,px,tx⟩
    exact ⟨y,hy,py,t,tn,ty⟩
  rintro ⟨y,hy,py,t,tn,ty⟩
  obtain_dep ⟨x,hx,px,tx⟩ := (law _ _ _ hp pp').mpr ⟨y,hy,py,ty⟩
  exact ⟨x,hx,px,t,tn,tx⟩

variable (iso : M.IsSetBijectionFromTo pairs Φ f A)
    (le : ∀ p q P Q, ent p P Φ → ent q Q Φ → (ent p q R ↔ ent P Q V))

include represented iso le in
theoremₛ fast_across (fast : Fast_d M w A E X V K)
    (carry : ∀ n i p P, ent p P Φ → Says_d M E V K n i P → Says_d M e R C n i p) :
    Fast_d M w f e d R C := by
  intro H l hl p hp
  obtain_dep ⟨J,law⟩ := says_across Z represented H
  obtain_dep ⟨P,hP,pP⟩ := iso.1.1.2.2 _ hp
  obtain_dep ⟨Q,hQ,qp,case'⟩ := fast J _ hl _ hP
  obtain_dep ⟨q,hq,qQ⟩ := iso.2 _ hQ
  refine ⟨q,hq,(le _ _ _ _ qQ pP).mpr qp,?_⟩
  rcases case' with ⟨n,hn,no⟩ | ⟨n,hn,nl,j,hj,i,hi,ij,a,b⟩
  · refine .inl ⟨n,hn,?_⟩
    intro r hr rq i hi ri
    obtain_dep ⟨Y,hY,rY⟩ := iso.1.1.2.2 _ hr
    exact no _ hY ((le _ _ _ _ rY qQ).mp rq) i hi ((law _ _ _ _ hr rY).mp ri)
  exact .inr ⟨n,hn,nl,j,hj,i,hi,ij,carry _ _ _ _ qQ a,(law _ _ _ _ hq qQ).mpr b⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
