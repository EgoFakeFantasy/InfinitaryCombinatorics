import Formalizations.UniversalNull.VoterPrice
import Formalizations.UniversalNull.DenseProbability
import Formalizations.UniversalNull.MeanSum

/-! A forced law on the old algebra, with positive possibility at every
nonzero element and exact generic indicators on the base, gives an
extension of ANY prescribed strictly positive base state. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M D V D)
variable (hw : M.IsOmega w) (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (tab : Table_d M w A B T)
    (st : State_d pairs B S z U) (hx : M.mem x A)
variable (real : Realizations Z D V w A R o L T)
variable (panel : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pos : Positive_d pairs w B z H F)

include onto ord hw reg alg tab real panel tr ultra in
theoremₛ table_charge :
    ∃ f, Charge_d pairs w A R o f ∧
      ∀ x r, ent x r f → ∃ u, Column_d pairs w J F T x u ∧ Mean_d pairs w H u r := by
  obtain ⟨P,f,pw,ff,read⟩ := prices_exist Z enum onto ord hw reg alg tab real panel tr
  refine ⟨f,⟨⟨P,pw,ff⟩,?_,?_⟩,read⟩
  · intro x r xr
    obtain ⟨u,col,mr⟩ := read _ _ xr
    have hx := ff.input_mem_of_pairMember xr
    obtain ⟨zero,one⟩ := price_endpoints Z enum onto ord hw reg hx real panel tr col mr
    exact ⟨mean_real Z hw tr col.1 mr,zero,one⟩
  · intro x y a r s t xr ys at' dis join
    obtain ⟨u,cx,mr⟩ := read _ _ xr
    obtain ⟨v,cy,ms⟩ := read _ _ ys
    obtain ⟨d,ca,mt⟩ := read _ _ at'
    obtain ⟨_,_,fn,states⟩ := panel
    refine mean_sum Z cx.1 cy.1 ca.1 ?_ hw tr ultra mr ms mt
    intro j hj
    obtain ⟨U,_,ju⟩ := fn.2.2 j hj
    exact voter_sum Z enum onto ord hw reg (states _ _ ju) (ff.input_mem_of_pairMember xr)
      real (ff.input_mem_of_pairMember ys) dis join (reading_at Z cx hj ju)
      (reading_at Z cy hj ju) (reading_at Z ca hj ju)

include onto ord hw reg alg tab real in
theoremₛ integrated_price (live : Live_d M w A o z T)
    (pr : Probability_d pairs w B S z g) (emb : fn L B A) :
    ∃ f, Probability_d pairs w A R o f ∧
      (∀ Y x r s, ent Y x L → ent Y r g → ent x s f → ValueEq_d M r s) ∧
      ∃ J I H F, Panel_d pairs B S z J F ∧ Trials_d pairs w J I H ∧
        FilterZF.Maximal_d (ℳ := M) I H ∧
        ∀ x r, ent x r f → ∃ u, Column_d pairs w J F T x u ∧ Mean_d pairs w H u r := by
  obtain ⟨J,I,H,F,h,panel,tr,ultra,pos,ph,lim,eq⟩ := representation_in_model Z
    w B S z g hw ((boolean_iff Z).mpr alg.toBoolean_d) pr
  obtain ⟨f,ch,read⟩ := table_charge Z enum onto ord hw reg alg tab real panel tr ultra
  refine ⟨f,price_of_charge Z ch ?_,?_,J,I,H,F,panel,tr,ultra,read⟩
  · intro x r xr nz
    obtain ⟨u,col,mr⟩ := read _ _ xr
    obtain ⟨_,_,ff⟩ := ch.1
    exact price_positive Z hw tab (ff.input_mem_of_pairMember xr) tr pos live nz col mr
  intro Y x r s yx yr xs
  have yb := emb.input_mem_of_pairMember yx
  have hx := emb.output_mem_of_pairMember yx
  obtain ⟨_,_,fh⟩ := ph.1
  obtain ⟨d,_,yd⟩ := fh.2.2 _ yb
  obtain ⟨u,col,ms⟩ := read _ _ xs
  have rd := eq _ _ _ yr yd
  have sd := price_indicator Z enum onto ord hw reg alg hx real panel tr ultra col ms
    yb yx (lim _ _ yd)
  have hr := (pr.2.1 _ _ yr).1
  have hd := (ph.2.1 _ _ yd).1
  have hs := mean_real Z hw tr col.1 ms
  exact ⟨value_trans Z hr hd hs rd.1 sd.2 hw,value_trans Z hs hd hr sd.1 rd.2 hw⟩

include onto ord hw reg alg tab real in
theoremₛ extend_price (live : Live_d M w A o z T)
    (pr : Probability_d pairs w B S z g) (emb : fn L B A) :
    ∃ f, Probability_d pairs w A R o f ∧
      ∀ Y x r s, ent Y x L → ent Y r g → ent x s f → ValueEq_d M r s := by
  obtain ⟨f,prob,ext,_⟩ := integrated_price Z enum onto ord hw reg alg tab real live pr emb
  exact ⟨f,prob,ext⟩

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
