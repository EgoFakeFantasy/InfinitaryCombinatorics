import Formalizations.UniversalNull.RandomQuote
import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.PositiveSection
import Formalizations.UniversalNull.RandomSquare
import Formalizations.UniversalNull.NamedPrices

/-! The local common-random square over a trivial lower forcing. Its maps are fixed before the state is specified. -/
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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
open Samples Samples.Pricing
variable (stage : RandomStage_d pairs w P e J d X Y z A T t N C K c f D V F U L Λ Φ)
    (rand : RandomInput.Full_d pairs w P s O)
    (old : Regular_d M s O B R z) (small : BooleanZF.Cba_d pairs B R z)
    (lo : ∀ p, M.mem p a ↔ M.mem p B ∧ p ≠ z)
    (hi : ∀ p, M.mem p b ↔ M.mem p D ∧ p ≠ z)

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate SharedRandom_d / sharedRandom_m (w P e J d t C K D V z F Φ s B R a b) in M using J₀ :=
  ⟪cond_order_sat_l(a,R,a) ∧ s ∈ a ∧ (∀ x ∈ a, entry_sat_l(x,s,R)) ∧
    cond_order_sat_l(b,V,b) ∧ C ∈ b ∧ (∀ x ∈ b, entry_sat_l(x,C,V)) ∧
    ∃ k l W G h g I, closedBook_sat_l(w,P,W) ∧ check_sat_l(d,w,k) ∧ check_sat_l(d,W,l) ∧
      coreTable_sat_l(w,P,s,B,e,J,d,k,t,l,C,G) ∧ BooleanZF.cbh_sat_l(B,R,z,D,V,z,h) ∧
      (∀ x y v, entry_sat_l(x,v,h) → entry_sat_l(y,v,h) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
      (∀ x Y, entry_sat_l(x,Y,h) ↔ x ∈ B ∧ eventClosure_sat_l(C,K,G,x,Y)) ∧
      positiveRect_sat_l(D,V,z,F,h) ∧ Insertion.projection_sat_l(b,V,a,R,g) ∧
      section_sat_l(b,V,a,R,g,I) ∧ (∀ x y, entry_sat_l(x,y,I) ↔ x ∈ a ∧ entry_sat_l(x,y,h)) ∧
      (∀ H, rating_sat_l(w,e,J,H) → ∃ r u, check_sat_l(s,H,r) ∧
        namedRate_sat_l(w,a,R,s,b,V,g,u) ∧ namedAgreement_sat_l(a,R,s,r,Φ,u)) ∧
      fa_sat_l(w,a,R,s,b,V,g)⟫

include hw py stage rand old small lo hi in
theoremₛ shared_random (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (price : OrderPrice_d pairs w e J) :
    SharedRandom_d pairs w P e J d t C K D V z F Φ s B R a b := by
  obtain_dep ⟨ord,_,top,sm,base,names,_,step,dst,_,hc,_,_,pr,proj,reg,alg,emb,_,_,_,_,read⟩ := stage
  have od := rand.2.2.1
  have hp := rand.2.1.2.1
  have greatest := rand.2.2.2.2
  obtain ⟨oa,hs,high⟩ := positive_opens Z hp old small lo
  obtain ⟨ob,hC,roof⟩ := positive_opens Z hc reg alg hi
  obtain_dep ⟨W,k,l,G,h,g,book,ck,cl,tab,_,map,_,all⟩ :=
    random_square Z enum onto w P s O B R z e J d X Y A T t N C K D V f F U hw py rand old small
      ord top sm base names step dst reg alg pr proj emb
  obtain_dep ⟨H,rate⟩ := (rating_exists Z ord).mpr price
  obtain_dep ⟨σ,ps,_⟩ := rate_on_opens Z sm base rate
  obtain_dep ⟨hom,mono,rect,_,_⟩ := all _ ps
  obtain_dep ⟨p,I,pg,adj,sec,col⟩ := positive_section Z small lo alg hom mono hi
  have choose H' (rate' : Rating_d pairs w e J H') :=
    random_quote Z od hp greatest old small lo oa alg hom hi pg adj emb.1 emb.2.2.1 rect enum onto
      hs high sm base (I := Φ) (fun _ _ h => ((read _ _).mp h).2)
      (fun _ pr => (all _ pr).2.2.2.2) rate'
  obtain_dep ⟨_,u,_,nu,_⟩ := choose H rate
  exact ⟨oa,hs,high,ob,hC,roof,k,l,W,G,h,p,I,book,ck,cl,tab,hom,mono,map,rect,pg,sec,col,choose,
    (named_prices Z oa ob pg hs high enum onto).mpr ⟨u,nu⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
