import Formalizations.UniversalNull.CohenLayer
import Formalizations.UniversalNull.PaidLeg
import Formalizations.UniversalNull.SmallCohen
import Formalizations.UniversalNull.RegraphVertex

/-! A Cohen mark over the full ambient algebra with actual hereditarily small carrier, order and action. The Boolean zero stays equal to the empty set. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples
variable (reg : M.IsRegularCardinal pairs k) (wk : M.mem w k) (layer : H_d pairs k Γ)
open BooleanZF Support Compression Samples.Pricing

include hw reg wk layer in
theoremₛ cohen_step (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sa : Ground.Level_d pairs w a) (ak : M.mem a k) (th : M.mem T Γ)
    (st : card T w) (ne : ∃ c, M.mem c T) (base : Cba_d pairs K L o)
    (kh : M.mem K Γ) (ks : card K a) (live : ∃ x, M.mem x K ∧ x ≠ o)
    (prob : Probability_d pairs w K L o σ) (empty : ∀ p, ¬ M.mem p o) :
    ∃ A R X G F E W τ, CohenVertex_d pairs w T K L o A R o X G F E W ∧
      M.mem A Γ ∧ M.mem R Γ ∧ M.mem G Γ ∧ card A a ∧
      ExtendsPrices_d pairs w K L o A R o F ∧ Probability_d pairs w A R o τ ∧
      Marginal_d M F σ τ ∧ PaidLeg_d pairs w K L o A R o F := by
  obtain_dep ⟨p,hp,pn⟩ := live
  obtain_dep ⟨D,V,b,lo⟩ := positive_carrier Z base (whole_old Z K L o) ⟨p,hp,pn⟩
  have part := lo.1
  have pd := (part.1 _).mpr ⟨hp,pn⟩
  have sub : M.MemberSubset D K := fun _ h => ((part.1 _).mp h).1
  have od := part_order Z base (fun _ h => h) part
  obtain_dep ⟨Y,B,J,C,S,f,g,A,R,z,X,U,E,W,_,G,alphabet,strings,count,_,_,grid,top,low,_,
    size,grp,action,total,marks⟩ := cohen_symmetric Z w T D V hw st ne od ⟨p,pd⟩
  obtain ⟨ordinary,oc,pr,pg,co,ro,alg,col,_⟩ := grid
  obtain rfl := Z.1.eq_of_same_members o z fun x => iff_of_false (empty x) (ro.2.1 x)
  have hb := lo.2.2.1
  have unit := lo.2.2.2
  have paid := fa_countable_factor Z hw od oc pr hb unit enum onto ordinary pg co count
  obtain_dep ⟨x,hx,_⟩ := pr.2.1 p pd
  obtain_dep ⟨P,J',c,hi⟩ := positive_carrier Z alg (whole_old Z A R o)
    ⟨C,((top _).mp (positive_opens Z hx ro alg top).2.1)⟩
  obtain_dep ⟨F,g',I',hom,inj,img,old,leg,trace,fa⟩ :=
    column_cost Z base oc pr ro alg col enum onto lo hi.1 paid
  have cost : PaidLeg_d pairs w K L o A R o F := ⟨D,V,b,P,J',c,g',I',lo,hi,leg,trace,fa⟩
  have vertex : CohenVertex_d pairs w T K L o A R o X G F E W :=
    ⟨alg,hom,inj,img,old,size,grp,action,top,low,total,marks⟩
  have all := column_prices Z hw enum onto od hb unit base alg ro hom inj img col paid
  obtain_dep ⟨τ,pt,agree⟩ := all σ prob
  have ia : M.IsInfiniteCardinal pairs w a :=
    ⟨sa.1.1,inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  have sa' := small_regular Z hw sa oc (ZF.infinite_product_l pairs zf hw ia
    (CantorMass.trans Z (inc Z sub) ks) (CantorMass.trans Z count ia.2) ordinary.1) ro alg pt
  have dh := ZF.h_subsets_l pairs zf reg.isLimitOrdinal layer kh _ sub
  have bh := strings_in_layer Z hw reg wk layer th alphabet strings count
  have ch := ZFC.h_product_l Z hw reg wk layer dh bh ordinary.1
  obtain_dep ⟨ah,R',rh,law⟩ := regular_in_layer Z hw reg wk layer ch ak sa' ro
  exact ⟨A,R',X,G,F,E,W,τ,regraph_vertex Z law vertex,ah,rh,
    group_in_layer Z hw reg wk layer ah size grp,sa',regraph_extension Z law all,
    regraph_price Z law pt,agree,paid_regraph Z law cost⟩

include hw reg wk layer in
theoremₛ hereditary_cohen (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sa : Ground.Level_d pairs w a) (ak : M.mem a k) (th : M.mem T Γ)
    (st : card T w) (ne : ∃ c, M.mem c T) (base : Cba_d pairs K L o)
    (kh : M.mem K Γ) (ks : card K a) (live : ∃ x, M.mem x K ∧ x ≠ o)
    (prob : Probability_d pairs w K L o σ) (empty : ∀ p, ¬ M.mem p o) :
    ∃ A R X G F E W τ, CohenVertex_d pairs w T K L o A R o X G F E W ∧
      M.mem A Γ ∧ M.mem R Γ ∧ M.mem G Γ ∧ card A a ∧
      ExtendsPrices_d pairs w K L o A R o F ∧ Probability_d pairs w A R o τ ∧
      Marginal_d M F σ τ := by
  obtain_dep ⟨A,R,X,G,F,E,W,τ,v,ah,rh,gh,small,ext,price,marg,_⟩ :=
    cohen_step Z hw reg wk layer enum onto sa ak th st ne base kh ks live prob empty
  exact ⟨A,R,X,G,F,E,W,τ,v,ah,rh,gh,small,ext,price,marg⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
