import Formalizations.UniversalNull.SectionEnds
import Formalizations.UniversalNull.ClassPayoff
import Formalizations.UniversalNull.SectionSum

/-! A probability on the evaluated second forcing supplies a strict
conditional law on all ground two-step events simultaneously. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')

variable (ι : M.Domain → (Ext).Domain) (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left ez)
local_alias "member" => image_member_l ι inj all

variable (fg : (Ext).IsSetFunctionFromTo tar G' (ι D) K')
    (fib : ∀ Y, M.mem Y D → ∀ y, Entry_d Ext (ι Y) y G' ↔ ∀ s, (Ext).mem s y ↔ hit Y s)
    (price : Probability_d tar (ι w) K' H' z' g')

include ord step big reg alg pr coord base emb gen va vt gb oa ro ba inj all read chk price in
theoremₛ section_law :
    ∃ t, Conditional_d tar t Γ (ι F) (ι z) (ι V) (ι D) (ι K) (ι w) ∧
      ∀ Y, M.mem Y D → ∀ y, (∀ s, (Ext).mem s y ↔ hit Y s) →
        ∀ r, Payoff_d tar (ι w) t (ι Y) r ↔ Entry_d Ext y r g' := by
  obtain_dep ⟨G,fg,fib⟩ := section_map Z ord step big reg gen va vt gb oa ro ι inj all read chk
  obtain_dep ⟨t,get,put⟩ := code_classes ez fg price
  obtain_dep ⟨P,_,gg⟩ := price.1
  refine ⟨t,⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro x hx
    obtain_dep ⟨X,hX,xx⟩ := fg.2.2 _ hx
    obtain_dep ⟨r,_,xr⟩ := gg.2.2 _ hX
    exact ⟨r,get _ _ _ xx xr⟩
  · intro x hx r h
    obtain_dep ⟨X,hX,xx⟩ := fg.2.2 _ hx
    exact section_end Z ord step big reg pr coord base emb gen va vt gb ro ι inj all read
      fg fib price hx xx (put _ _ _ xx h)
  · intro x hx y hy a r s u dis join hr hs hu
    obtain_dep ⟨X,_,xx⟩ := fg.2.2 _ hx
    obtain_dep ⟨Y,_,yy⟩ := fg.2.2 _ hy
    obtain_dep ⟨L,_,al⟩ := fg.2.2 _ join.1
    exact section_sum Z ord step big reg alg gen va vt gb oa ro ba ι inj all fg fib price
      hx hy dis join ⟨X,xx,put _ _ _ xx hr⟩ ⟨Y,yy,put _ _ _ yy hs⟩ ⟨L,al,put _ _ _ al hu⟩
  · rintro x hx r h ⟨q,hq,s⟩
    obtain_dep ⟨Y,hy,rfl⟩ := (all D _).mp hx
    obtain_dep ⟨p,gp,rfl⟩ := (read _).mp hq
    obtain_dep ⟨y,_,yy⟩ := fg.2.2 _ hx
    have sup : Supports_d M D V K F Y p := fun X hX U hU xu yu =>
      (member).mp (s _ ((member).mpr hX) _ ((member).mpr hU) ((edge _ _ _).mp xu) ((edge _ _ _).mp yu))
    obtain_dep ⟨v,hv⟩ := section_positive Z ord step reg pr coord base emb gen hy gp sup
    have vy := ((fib _ hy _).mp yy v).mpr hv
    exact (price.2.1 _ _ (put _ _ _ yy h)).2.2.2 (fun eq => ro.2.1 _ (eq ▸ vy))
  intro Y hy y cut r
  have yy := (fib _ hy _).mpr cut
  exact ⟨put _ _ _ yy,get _ _ _ yy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
