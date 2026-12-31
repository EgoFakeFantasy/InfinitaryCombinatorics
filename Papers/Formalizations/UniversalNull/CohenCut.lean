import Formalizations.UniversalNull.CohenChart
import Formalizations.UniversalNull.CohenDom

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
open Forest Insertion

include hw in
theoremₛ count_strings (st : card T w) (alphabet : prod Y T w)
    (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p) : card F w := by
  obtainₛ A,pa := ⟪w × Y⟫ using pairs
  have idw := CantorMass.refl Z w
  have sm := ZF.countable_product_l pairs zf hw idw
    (ZF.countable_product_l pairs zf hw st idw alphabet) pa
  obtain_dep ⟨K,fin,small⟩ := ZF.finite_family_space_l pairs zf hw
    ⟨ZF.omega_cardinal_l pairs zf hw,idw⟩ sm
  refine CantorMass.trans Z (CantorMass.inc Z ?_) small
  intro p hp
  obtain_dep ⟨fn,fp⟩ := (strings p).mp hp
  refine (fin p).mpr ⟨?_,fp⟩
  intro t ht
  obtain_dep ⟨i,y,iy⟩ := fn.1.1 t ht
  obtain_dep ⟨hi,hy⟩ := fn.2 i y ⟨t,iy,ht⟩
  exact (pa t).mpr ⟨i,hi,y,hy,iy⟩

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate CohenCut_d / cohenCut_m () bound in M using J₀ :=
  ⟪∀ w T D V, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_cardinalLessOrEqual_iff(T,w) →
    (∃ c, c ∈ T) → cond_order_sat_l(D,V,D) → (∃ b, b ∈ D) →
    ∃ Y F J C S f g A R z B U e d L,
      Formula.satisfies_isCartesianProduct_iff(Y,T,w) ∧
      (∀ p, p ∈ F ↔ fn_sat_l(w,w,Y,p)) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F,w) ∧
      (∀ p q, entry_sat_l(p,q,J) ↔ p ∈ F ∧ q ∈ F ∧ q ⊆ p) ∧
      cond_order_sat_l(F,J,F) ∧ ordinaryAlgebra_sat_l(D,V,F,J,C,S,f,g,A,R,z,B,U) ∧
      (∀ x, x ∈ e ↔ x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
      (∀ x, x ∈ d ↔ x ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
      cohenGrid_sat_l(e,d,R,F,L) ∧
      (∃ N, total_sat_l(w,e,R,N) ∧ fast_sat_l(w,e,e,d,R,N)) ∧
      ∀ H, ∃ W, paid_sat_l(w,T,e,R,W) ∧ ∀ α, ∃ K,
        earns_sat_l(w,T,d,e,R,H,W,α,K) ∧ fast_sat_l(w,e,e,d,R,K)⟫

theoremₛ cohen_cut : CohenCut_d pairs := by
  rintro w T D V hw st ⟨c,hc⟩ oD ⟨b,hb⟩
  obtain_dep ⟨Y,F,J,C,S,f,g,A,R,z,B,U,alphabet,strings,ext,oF,ordinary⟩ :=
    cohen_product Z hw oD hb T
  have actual := ordinary
  obtain ⟨pr,O,pf,pg,co,big,alg,fst,snd,rect⟩ := ordinary
  obtain_dep ⟨_,_,_,_,_,bx⟩ := fst
  obtain_dep ⟨_,_,_,_,_,ux⟩ := snd
  have left : Image_d M A f B := bx.2.2.2.2.1
  have right : Image_d M A g U := ux.2.2.2.2.1
  obtainₛ e,top := ⟪x ∈ A | ¬ x = z⟫
  obtainₛ d,low := ⟪x ∈ B | ¬ x = z⟫
  obtain_dep ⟨L,grid⟩ := cohen_grid Z pr pg co big alg left right rect oF strings ext top low
  have ord : Cond_order_d M A R A := ⟨alg.order.refl,alg.order.trans,
    fun x _ bad => (proper Z (((big.2.2 x A).mp bad).2.1) rfl).elim⟩
  have high : M.MemberSubset e A := fun x hx => ((top x).mp hx).1
  have small : M.MemberSubset d A := fun x hx => ((left x).mp ((low x).mp hx).1).1
  exact ⟨Y,F,J,C,S,f,g,A,R,z,B,U,e,d,L,alphabet,strings,count_strings Z hw st alphabet strings,
    ext,oF,actual,top,low,grid,
    cohen_number Z hw alphabet strings ord high small grid hc,
    cohen_marks Z hw alphabet strings ord high small grid⟩

def cohenCut : Sentence := ⟨cohenCut_m,cohenCut_m_freeClosed⟩

theoremₛ derives_cohenCut : Derives ZFC cohenCut := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (cohenCut_sat_l (pairing z) z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (cohen_cut z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
