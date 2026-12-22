import Formalizations.UniversalNull.TupleTag
import Formalizations.UniversalNull.RowFront
import Formalizations.UniversalNull.ForestModuli

/-! In the forest extension each old dense family in the finite label power
has a front working at every injective choice of the terminal cells. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)
variable (labels : Cond_order_d M K L K) (ha : M.mem a K) (great : ∀ t, M.mem t K → ent t a L)
    (rows : RowPower_d pairs E K L D V)
variable (sys : System_d pairs w P X K L a B R)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate TupleFront_d / tupleFront_m (w P E K L a D H m p) in M using I₀ :=
  ⟪∃ n ∈ w, m ⊆ n ∧ level_sat_l(w,P,a,p,n) ∧ ∃ U I g,
    Formula.satisfies_isPowerSet_iff(U,n) ∧ Formula.satisfies_isCartesianProduct_iff(I,n,U) ∧
    Formula.satisfies_isFunctionFromTo_iff(g,I,K) ∧ records_sat_l(I,p,g) ∧
    ∀ σ, Formula.satisfies_isInjectionFromTo_iff(σ,E,I) →
      ∃ f ∈ D, f ∈ H ∧ assigned_sat_l(E,σ,L,g,f)⟫

include hw py fe labels ha rows sys

theoremₛ tuple_front_dense (dense : DenseLabels_d M D V H) (hm : M.mem m w) (hp : M.mem p B) :
    ∃ q, M.mem q B ∧ ent q p R ∧ TupleFront_d pairs w P E K L a D H m q := by
  obtain_dep ⟨_,l,hl,lp⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨n,hn,mn,ln⟩ := join_nat Z hw hm hl
  obtainₛ U,pn := ⟪𝒫(n)⟫
  obtainₛ I,slots := ⟪n × U⟫ using pairs
  have fi := ZF.finite_product_l pairs zf hw ⟨n,hn,CantorMass.refl Z n⟩ (small_words Z hw hn pn) slots
  obtain_dep ⟨f,ff,rf⟩ := record Z hw py hn pn slots sys hp
  obtain_dep ⟨g,fg,gf,all⟩ := row_front Z labels rows hw fe fi dense ff
  obtain_dep ⟨q,hq,lq,rg⟩ := install Z hw py hn pn slots sys ha fg
  have qp := (row_order Z hw py hn pn slots sys labels ha hq lq fg rg hp (level_mono lp ln) ff rf).mpr gf
  exact ⟨q,hq,qp,n,hn,mn,lq,U,I,g,pn,slots,fg,rg,all⟩

theoremₛ generic_tuple_front {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
    (dense : DenseLabels_d M D V H) (hm : M.mem m w) :
    ∃ p, Ω p ∧ TupleFront_d pairs w P E K L a D H m p := by
  obtainₛ U,cut := ⟪p ∈ B | tupleFront_sat_l(w,P,E,K,L,a,D,H,m,p)⟫ using pairs
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtain_dep ⟨q,gq,hq⟩ := gen.meets p gp U (by
    intro r hr
    obtain_dep ⟨s,hs,sr,wit⟩ := tuple_front_dense Z hw py fe labels ha rows sys dense hm hr.1
    exact ⟨s,⟨hs,fun eq => KP.mem_irrefl_d kp B (eq ▸ hs),sr⟩,(cut s).mpr ⟨hs,wit⟩⟩)
  exact ⟨q,gq,((cut q).mp hq).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
