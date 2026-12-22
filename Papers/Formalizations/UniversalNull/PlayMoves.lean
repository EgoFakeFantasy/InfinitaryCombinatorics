import Formalizations.UniversalNull.PreparationReading
import Formalizations.UniversalNull.BooleanArrows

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

section
variable (M : Structure.{u})
set_predicate ExtendsHistory_d / extendsHistory_m (V s m) in M :=
  ⟪∀ i t p n, entry_sat_l(i,t,s) → kpair_sat_l(t,p,n) → entry_sat_l(m,n,V)⟫

set_predicate LegalMove_d / legalMove_m (D T V F u s t) in M :=
  ⟪∃ q m e, kpair_sat_l(t,q,m) ∧ m ∈ T ∧ e ∈ D ∧ q ∈ e ∧ entry_sat_l(m,e,F) ∧
    entry_sat_l(m,u,V) ∧ ExtendsHistory_d(V,s,m)⟫
end

include Z sys in
theoremₛ play_moves (a T V F u : M.Domain) :
    ∃ H, (∀ s t, ent s t H → LegalMove_d M D T V F u s t) ∧
      ∀ s i, M.MemberSubset i a → History_d pairs H s i →
        (∀ t, LegalMove_d M D T V F u s t → ent s t H) ∧
        ∀ j, M.mem j i → ∀ v, M.IsRestrictionOf pairs v s j →
          ∀ t, LegalMove_d M D T V F u v t → ent v t H := by
  obtainₛ A,pa := ⟪B × T⟫ using pairs
  obtainₛ Y,py := ⟪a × A⟫ using pairs
  obtainₛ X,powX := ⟪𝒫(Y)⟫
  obtainₛ U,un := ⟪X ∪ A⟫
  obtainₛ H,_gr,law := ⟪s,t ∈ U | legalMove_sat_l(D,T,V,F,u,s,t)⟫ using pairs
  have play s t (st : ent s t H) := ((law _ _).mp st).2.2
  have token s t (legal : LegalMove_d M D T V F u s t) : M.mem t A := by
    obtain_dep ⟨q,m,e,tq,hm,he,hq,_⟩ := legal
    exact (pa _).mpr ⟨q,(sys.inside _ he _ hq).1,m,hm,tq⟩
  have add s (hs : M.MemberSubset s Y) t (legal : LegalMove_d M D T V F u s t) : ent s t H :=
    (law _ _).mpr ⟨(un _).mpr (.inl ((powX _).mpr hs)),(un _).mpr (.inr (token _ _ legal)),legal⟩
  refine ⟨H,play,?_⟩
  intro s i sub hist
  have ys : M.MemberSubset s Y := by
    intro z hz
    obtain_dep ⟨j,t,zt⟩ := hist.1.2.1.1 _ hz
    have jt : ent j t s := ⟨z,zt,hz⟩
    have ji := (hist.1.2.2 j).mpr ⟨t,jt⟩
    obtain_dep ⟨v,_,vt⟩ := hist.2 _ ji _ jt
    exact (py _).mpr ⟨j,sub _ ji,t,token _ _ (play _ _ vt),zt⟩
  refine ⟨add _ ys,?_⟩
  intro j _ v cut
  apply add
  intro z hz
  obtain_dep ⟨l,t,zt⟩ := cut.1 _ hz
  exact ys _ (by
    obtain_dep ⟨a,at',ha⟩ := ((cut.2 l t).mp ⟨z,zt,hz⟩).2
    exact (pairs).unique at' zt ▸ ha)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
