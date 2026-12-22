import Formalizations.UniversalNull.PlayMoves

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
variable (sys : Fibres M B R B D S)
    (ord : Cond_order_d M T V T) (proj : fn F T D)
    (start : M.mem u T) (root : ent u d F)

variable (legal : ∀ v t, ent v t H → LegalMove_d M D T V F u v t)
    (hist : History_d pairs H s i)

include legal hist in
theoremₛ history_chain :
    ∃ f, fn f i T ∧
      (∀ j m, ent j m f → ent m u V) ∧
      (∀ j l m n, M.mem j l → ent j m f → ent l n f → ent n m V) ∧
      ∀ j t, ent j t s → ∃ p m g, KPair_d M t p m ∧ ent j m f ∧
        M.mem g D ∧ M.mem p g ∧ ent m g F := by
  have get j t (jt : ent j t s) :
      ∃ p m g, KPair_d M t p m ∧ M.mem m T ∧ M.mem g D ∧ M.mem p g ∧
        ent m g F ∧ ent m u V ∧
        ∀ l r q n, M.mem l j → ent l r s → KPair_d M r q n → ent m n V := by
    obtain_dep ⟨v,cut,move⟩ := hist.2 _ ((hist.1.2.2 j).mpr ⟨_,jt⟩) _ jt
    obtain_dep ⟨p,m,g,tm,hm,hg,hp,mg,mu,ext⟩ := legal _ _ move
    exact ⟨p,m,g,tm,hm,hg,hp,mg,mu,fun l r _ _ lj lr rq =>
      ext l r _ _ ((cut.2 l r).mpr ⟨lj,lr⟩) rq⟩
  have uniq j t p m l q n (jt : ent j t s) (tm : KPair_d M t p m)
      (jl : ent j l s) (ln : KPair_d M l q n) : m = n :=
    (kpair_injective_l M (hist.1.2.1.2 _ _ _ jt jl ▸ tm) ln).2
  obtainₛ f,ff,rule := ⟪j ∈ i ↦ m ∈ T | ∃ p t, entry_sat_l(j,t,s) ∧ kpair_sat_l(t,p,m)⟫ using pairs
  case total =>
    intro j hj
    obtain_dep ⟨t,jt⟩ := (hist.1.2.2 _).mp hj
    obtain_dep ⟨p,m,_,tm,_⟩ := get _ _ jt
    exact ⟨m,p,t,jt,tm⟩
  case unique =>
    rintro j _ m n ⟨p,t,jt,tm⟩ ⟨q,l,jl,ln⟩
    exact uniq _ _ _ _ _ _ _ jt tm jl ln
  case bound =>
    rintro j m _ ⟨p,t,jt,tm⟩
    obtain_dep ⟨q,n,_,tn,hn,_⟩ := get _ _ jt
    obtain rfl := uniq _ _ _ _ _ _ _ jt tm jt tn
    exact hn
  refine ⟨f,ff,?_,?_,?_⟩
  · intro j m jm
    obtain_dep ⟨_,p,t,jt,tm⟩ := (rule _ _).mp jm
    obtain_dep ⟨_,_,_,tn,_,_,_,_,nu,_⟩ := get _ _ jt
    obtain rfl := (kpair_injective_l M tm tn).2
    exact nu
  · intro j l m n jl jm ln
    obtain_dep ⟨_,p,t,jt,tm⟩ := (rule _ _).mp jm
    obtain_dep ⟨_,q,r,lr,rn⟩ := (rule _ _).mp ln
    obtain_dep ⟨_,_,_,ra,_,_,_,_,_,down⟩ := get _ _ lr
    obtain rfl := (kpair_injective_l M rn ra).2
    exact down j t p m jl jt tm
  intro j t jt
  obtain_dep ⟨p,m,g,tm,_,hg,hp,mg,_⟩ := get _ _ jt
  exact ⟨p,m,g,tm,(rule _ _).mpr ⟨(hist.1.2.2 j).mpr ⟨t,jt⟩,p,t,jt,tm⟩,hg,hp,mg⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
