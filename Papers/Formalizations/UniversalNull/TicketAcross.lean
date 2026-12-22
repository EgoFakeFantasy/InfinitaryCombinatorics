import Formalizations.UniversalNull.AnswerPull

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

include Z represented in
theoremₛ offer_across (H : M.Domain) :
    ∃ J, ∀ α i n b p P, M.mem p f → ent p P Φ →
      (Offer_d M d R H α i n b p ↔ Offer_d M X V J α i n b P) := by
  obtain_dep ⟨J,law⟩ := table_across Z represented H
  refine ⟨J,?_⟩
  intro α i n b p P hp pP
  exact ⟨fun ⟨t,key,tx⟩ => ⟨t,key,(law t _ _ hp pP).mp tx⟩,
    fun ⟨t,key,ty⟩ => ⟨t,key,(law t _ _ hp pP).mpr ty⟩⟩

include iso le in
theoremₛ pulled_earns (offers : ∀ α i n b p P, M.mem p f → ent p P Φ →
    (Offer_d M d R H α i n b p ↔ Offer_d M X V J α i n b P))
    (pw : Pulled_d M Φ W U) (pc : Pulled_d M Φ C K)
    (earns : Earns_d pairs w T X A V J U α K) :
    Earns_d pairs w T d f R H W α C := by
  intro i hi n hn p hp ans
  obtain_dep ⟨P,hP,pP⟩ := iso.1.1.2.2 _ hp
  rcases earns _ hi _ hn _ hP ((pc _ _ pP _ _).mp ans) with ⟨b,hb,ok,yes⟩ | no
  · exact .inl ⟨b,hb,(offers _ _ _ _ _ _ hp pP).mpr ok,
      (pulled_says Z iso le pw pP).mpr yes⟩
  refine .inr ?_
  intro b hb cheap r hr rp have'
  obtain_dep ⟨Q,hQ,rQ⟩ := iso.1.1.2.2 _ hr
  exact no b hb cheap Q hQ ((le _ _ _ _ rQ pP).mp rp) ((offers _ _ _ _ _ _ hr rQ).mp have')

include represented iso le in
theoremₛ pulled_cut (H : M.Domain)
    (marks : ∀ J, ∃ U, Paid_d pairs w T A V U ∧ ∀ α, ∃ K,
      Earns_d pairs w T X A V J U α K ∧ Fast_d M w A A X V K) :
    ∃ W, Paid_d pairs w T f R W ∧ ∀ α, ∃ C K,
      Earns_d pairs w T d f R H W α C ∧ Pulled_d M Φ C K ∧ Fast_d M w A A X V K := by
  obtain_dep ⟨J,offers⟩ := offer_across Z represented H
  obtain_dep ⟨U,paid,grant⟩ := marks J
  obtain_dep ⟨W,pw⟩ := pull_answers Z iso.1.1 U
  refine ⟨W,pulled_paid Z iso le pw paid,?_⟩
  intro α
  obtain_dep ⟨K,earns,fast⟩ := grant α
  obtain_dep ⟨C,pc⟩ := pull_answers Z iso.1.1 K
  exact ⟨C,K,pulled_earns Z iso le offers pw pc earns,pc,fast⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
