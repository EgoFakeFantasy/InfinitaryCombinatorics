import Formalizations.UniversalNull.ReadAcross
import Formalizations.UniversalNull.TraceTickets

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
variable (iso : M.IsSetBijectionFromTo pairs Φ f A)
    (le : ∀ p q P Q, ent p P Φ → ent q Q Φ → (ent p q R ↔ ent P Q V))

variable (M : Structure.{u}) in
set_predicate Pulled_d / pulled_m (Φ C K) in M :=
  ⟪∀ p P, entry_sat_l(p,P,Φ) → ∀ n i, answer_sat_l(C,n,i,p) ↔ answer_sat_l(K,n,i,P)⟫

theoremₛ pull_answers (fnΦ : fn Φ f A) (K : M.Domain) : ∃ C, Pulled_d M Φ C K := by
  obtainₛ U,un := ⟪⋃K⟫
  obtainₛ W,uw := ⟪⋃U⟫
  obtainₛ E,join := ⟪W ∪ f⟫
  obtainₛ C,_gr,rule := ⟪t,p ∈ E | ∃ P, entry_sat_l(p,P,Φ) ∧ entry_sat_l(t,P,K)⟫ using pairs
  refine ⟨C,?_⟩
  intro p P pP n i
  constructor
  · rintro ⟨t,nt,tp⟩
    obtain_dep ⟨_,_,Q,pQ,tQ⟩ := (rule _ _).mp tp
    exact ⟨t,nt,fnΦ.1.2 _ _ _ pQ pP ▸ tQ⟩
  rintro ⟨t,nt,tP⟩
  have ht : M.mem t W := by
    obtain_dep ⟨v,⟨_,r,_,tr,vr⟩,vh⟩ := tP
    exact (uw _).mpr ⟨r,(un _).mpr ⟨v,vh,(vr _).mpr (.inr rfl)⟩,(tr _).mpr (.inl rfl)⟩
  exact ⟨t,nt,(rule _ _).mpr ⟨(join _).mpr (.inl ht),
    (join _).mpr (.inr (fnΦ.input_mem_of_pairMember pP)),P,pP,tP⟩⟩

variable (pull : Pulled_d M Φ C K)

include iso le pull in
theoremₛ pulled_says (pP : ent p P Φ) :
    Says_d M f R C n i p ↔ Says_d M A V K n i P := by
  constructor
  · rintro ⟨q,hq,pq,ans⟩
    obtain_dep ⟨Q,hQ,qQ⟩ := iso.1.1.2.2 _ hq
    exact ⟨Q,hQ,(le _ _ _ _ pP qQ).mp pq,(pull _ _ qQ _ _).mp ans⟩
  rintro ⟨Q,hQ,pq,ans⟩
  obtain_dep ⟨q,hq,qQ⟩ := iso.2 _ hQ
  exact ⟨q,hq,(le _ _ _ _ pP qQ).mpr pq,(pull _ _ qQ _ _).mpr ans⟩

include iso le pull in
theoremₛ pulled_total (tot : Total_d M w A V K) : Total_d M w f R C := by
  constructor
  · intro n hn p hp
    obtain_dep ⟨P,hP,pP⟩ := iso.1.1.2.2 _ hp
    obtain_dep ⟨Q,hQ,qp,i,hi,ans⟩ := tot.1 n hn P hP
    obtain_dep ⟨q,hq,qQ⟩ := iso.2 _ hQ
    exact ⟨q,hq,(le _ _ _ _ qQ pP).mpr qp,i,hi,(pull _ _ qQ _ _).mpr ans⟩
  intro p hp n hn i hi j hj pi' pj
  obtain_dep ⟨P,hP,pP⟩ := iso.1.1.2.2 _ hp
  exact tot.2 P hP n hn i hi j hj ((pulled_says Z iso le pull pP).mp pi')
    ((pulled_says Z iso le pull pP).mp pj)

include iso le pull in
theoremₛ pulled_paid (paid : Paid_d pairs w T A V K) : Paid_d pairs w T f R C := by
  constructor
  · intro i hi b hb p hp ans
    obtain_dep ⟨P,hP,pP⟩ := iso.1.1.2.2 _ hp
    exact paid.1 i hi b hb P hP ((pull _ _ pP _ _).mp ans)
  intro p hp i hi b hb c hc pb pc
  obtain_dep ⟨P,hP,pP⟩ := iso.1.1.2.2 _ hp
  exact paid.2 P hP i hi b hb c hc ((pulled_says Z iso le pull pP).mp pb)
    ((pulled_says Z iso le pull pP).mp pc)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
