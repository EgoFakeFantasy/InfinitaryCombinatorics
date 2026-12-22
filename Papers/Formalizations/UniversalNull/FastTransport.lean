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
variable {F₀ F₁ F₂ C₀ C₁ C₂ : M.Domain}

section
variable (M : Structure.{u})
set_predicate SentAnswers_d / sentAnswers_m (e f F C K) in M :=
  ⟪∀ y ∈ f, ∀ n i, answer_sat_l(K,n,i,y) ↔
    ∃ x ∈ e, entry_sat_l(x,y,F) ∧ answer_sat_l(C,n,i,x)⟫

set_predicate KeepsFast_d / keepsFast_m (w e R X f V Y F) in M :=
  ⟪∀ C K, SentAnswers_d(e,f,F,C,K) → fast_sat_l(w,e,e,X,R,C) →
    fast_sat_l(w,f,f,Y,V,K)⟫
end

include Z in
theoremₛ send_answers (e f F C : M.Domain) : ∃ K, SentAnswers_d M e f F C K := by
  obtainₛ U,un := ⟪⋃C⟫
  obtainₛ W,uw := ⟪⋃U⟫
  obtainₛ A,join := ⟪W ∪ f⟫
  obtainₛ K,_gr,rule := ⟪t,y ∈ A | ∃ x ∈ e, entry_sat_l(x,y,F) ∧ entry_sat_l(t,x,C)⟫ using pairs
  refine ⟨K,?_⟩
  intro y hy n i
  constructor
  · rintro ⟨t,nt,ty⟩
    obtain_dep ⟨_,_,x,hx,xy,tx⟩ := (rule _ _).mp ty
    exact ⟨x,hx,xy,t,nt,tx⟩
  rintro ⟨x,hx,xy,t,nt,tx⟩
  have ht : M.mem t W := by
    obtain_dep ⟨v,⟨_,r,_,tr,vr⟩,vh⟩ := tx
    exact (uw _).mpr ⟨r,(un _).mpr ⟨v,vh,(vr _).mpr (.inr rfl)⟩,(tr _).mpr (.inl rfl)⟩
  exact ⟨t,nt,(rule _ _).mpr ⟨(join _).mpr (.inl ht),(join _).mpr (.inr hy),x,hx,xy,tx⟩⟩

include Z in
theoremₛ keeps_fast_comp (one : KeepsFast_d M w d T W e R X F)
    (two : KeepsFast_d M w e R X f V Y G)
    (comp : ∀ x y, M.mem x d → M.mem y f → (ent x y H ↔ ∃ p, M.mem p e ∧ ent x p F ∧ ent p y G)) :
    KeepsFast_d M w d T W f V Y H := by
  intro C K ck speed
  obtain_dep ⟨J,cj⟩ := send_answers Z d e F C
  refine two J K ?_ (one C J cj speed)
  intro y hy n i
  refine (ck y hy n i).trans ⟨?_,?_⟩
  · rintro ⟨x,hx,xy,a⟩
    obtain_dep ⟨p,hp,xp,py⟩ := (comp x y hx hy).mp xy
    exact ⟨p,hp,py,(cj _ hp _ _).mpr ⟨x,hx,xp,a⟩⟩
  rintro ⟨p,hp,py,a⟩
  obtain_dep ⟨x,hx,xp,ax⟩ := (cj _ hp _ _).mp a
  exact ⟨x,hx,(comp x y hx hy).mpr ⟨p,hp,xp,py⟩,ax⟩

theoremₛ fast_enlarge (old : Fast_d M w f e X R C)
    (carry : ∀ n i p, M.mem p f → Says_d M e R C n i p → Says_d M d R K n i p) :
    Fast_d M w f d X R K := by
  intro H l hl p hp
  obtain_dep ⟨q,hq,qp,test⟩ := old H l hl p hp
  refine ⟨q,hq,qp,test.imp (fun h => h) ?_⟩
  rintro ⟨n,hn,nl,j,hj,i,hi,ij,a,b⟩
  exact ⟨n,hn,nl,j,hj,i,hi,ij,carry _ _ _ hq a,b⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
