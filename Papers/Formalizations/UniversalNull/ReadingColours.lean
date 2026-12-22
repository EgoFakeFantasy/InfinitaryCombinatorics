import Formalizations.UniversalNull.RowCode
import Formalizations.UniversalNull.PetalDelta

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

theoremₛ reading_colours (hw : M.IsOmega w) (ia : M.IsInfiniteCardinal pairs w a)
    (sk : Ground.Level_d pairs a k) (sub : ∀ s, M.mem s D → M.MemberSubset s B)
    (ff : fn f B a)
    (uniq : ∀ d, M.mem d D → ∀ p q r, M.mem p d → M.mem q d → ent p r f → ent q r f → p = q)
    (fl : fn L D k) (fs : fn S c D) (H : M.Domain) :
    ∃ N, fn N c k ∧ ∀ i j s t v, ent i s S → ent j t S → ent i v N → ent j v N →
      (∃ b, ent s b L ∧ ent t b L) ∧ SameRow_d M w f H i s j t := by
  have ak := inc Z (sk.1.1.1.transitive.memberSubset sk.1.2.1)
  have ik : M.IsInfiniteCardinal pairs w k := ⟨sk.1.1,CantorMass.trans Z ia.2 ak⟩
  obtainₛ A,pa := ⟪w × a⟫ using pairs
  have sa := ZF.infinite_product_l pairs zf hw ia ia.2 (CantorMass.refl Z a) pa
  obtainₛ Q,pq := ⟪𝒫(A)⟫
  have sq : card Q k := small_subsets Z hw ik sk (CantorMass.refl Z a) (CantorMass.trans Z sa ak)
    (fun X hx => ⟨(pq X).mp hx,CantorMass.trans Z (inc Z ((pq X).mp hx)) sa⟩)
  obtainₛ T,pt := ⟪k × Q⟫ using pairs
  obtain_dep ⟨g,fg⟩ := ZF.infinite_product_l pairs zf hw ik (CantorMass.refl Z k) sq pt

  obtainₛ U,fu,read := ⟪i ∈ c ↦ x ∈ T | ∃ s b Y, entry_sat_l(i,s,S) ∧ entry_sat_l(s,b,L) ∧
    rowCode_sat_l(w,s,f,H,i,Y) ∧ kpair_sat_l(x,b,Y)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨s,hs,is'⟩ := fs.2.2 i hi
    obtain_dep ⟨b,_,sb⟩ := fl.2.2 s hs
    obtain_dep ⟨Y,_,yc⟩ := code_row Z w H i pa ff (sub _ hs)
    obtain_dep ⟨x,px⟩ := (pairs).total b Y
    exact ⟨x,s,b,Y,is',sb,yc,px⟩
  case unique =>
    rintro i _ x y ⟨s,b,Y,is',sb,cy,px⟩ ⟨t,d,X,it,td,cx,py⟩
    obtain rfl := fs.1.2 i s t is' it
    obtain rfl := fl.1.2 s b d sb td
    obtain rfl := code_unique Z cy cx
    exact (pairs).unique px py
  case bound =>
    rintro i x _ ⟨s,b,Y,is',sb,cy,px⟩
    obtain_dep ⟨X,sm,cx⟩ := code_row Z w H i pa ff (sub _ (fs.output_mem_of_pairMember is'))
    exact (pt _).mpr ⟨b,fl.output_mem_of_pairMember sb,Y,(pq _).mpr (code_unique Z cx cy ▸ sm),px⟩
  obtainₛ N,fn',col := ⟪g ∘ U⟫ via fu, fg.1
  refine ⟨N,fn',?_⟩
  intro i j s t v is' jt iv jv
  obtain_dep ⟨_,x,ix,xv⟩ := (col i v).mp iv
  obtain_dep ⟨_,y,jy,yv⟩ := (col j v).mp jv
  obtain rfl := fg.2 x y v xv yv
  obtain_dep ⟨_,s',b,Y,is₁,sb,cy,px⟩ := (read _ _).mp ix
  obtain_dep ⟨_,t',d,X,jt₁,td,cx,py⟩ := (read _ _).mp jy
  obtain rfl := fs.1.2 i s s' is' is₁
  obtain rfl := fs.1.2 j t t' jt jt₁
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M px py
  exact ⟨⟨b,sb,td⟩,same_row Z cy cx uniq (fs.output_mem_of_pairMember is') (fs.output_mem_of_pairMember jt)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
