import Formalizations.UniversalNull.SectionBase
import Formalizations.UniversalNull.SectionJoin

/-! Transport disjoint sums of ground events to the second factor. -/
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

include ord step big reg alg gen va vt gb oa ro ba inj all fg fib price in
theoremₛ section_sum {x y a r s t : (Ext).Domain}
    (hx : (Ext).mem x (ι D)) (hy : (Ext).mem y (ι D))
    (dis : BooleanZF.Meet_d tar (ι D) (ι V) x y (ι z))
    (join : BooleanZF.Join_d tar (ι D) (ι V) x y a)
    (xr : ∃ u, Entry_d Ext x u G' ∧ Entry_d Ext u r g')
    (ys : ∃ u, Entry_d Ext y u G' ∧ Entry_d Ext u s g')
    (at' : ∃ u, Entry_d Ext a u G' ∧ Entry_d Ext u t g') :
    RealSum_d tar (ι w) r s t := by
  obtain_dep ⟨X,xd,rfl⟩ := (all D x).mp hx
  obtain_dep ⟨Y,yd,rfl⟩ := (all D y).mp hy
  obtain_dep ⟨L,ld,rfl⟩ := (all D a).mp join.1
  have m : BooleanZF.Meet_d pairs D V X Y z := by
    refine ⟨alg.bot_mem,?_⟩
    intro d hd
    exact (edge _ _ _).trans ((dis.2 _ ((member).mpr hd)).trans
      (and_congr (edge _ _ _).symm (edge _ _ _).symm))
  have j : BooleanZF.Join_d pairs D V X Y L := by
    refine ⟨ld,?_⟩
    intro d hd
    exact (edge _ _ _).trans ((join.2 _ ((member).mpr hd)).trans
      (and_congr (edge _ _ _).symm (edge _ _ _).symm))
  obtain ⟨X',xx,hr⟩ := xr
  obtain ⟨Y',yy,hs⟩ := ys
  obtain ⟨L',ll,ht⟩ := at'
  have cx := (fib X xd _).mp xx
  have cy := (fib Y yd _).mp yy
  have hx' := fg.output_mem_of_pairMember xx
  have hy' := fg.output_mem_of_pairMember yy
  have cz : ∀ v, (Ext).mem v z' ↔ hit z v := by
    intro v
    exact ⟨fun h => (ro.2.1 v h).elim,fun ⟨x,_,_,xz,_⟩ => (reg.2.1 x xz).elim⟩
  exact price.2.2 _ _ _ _ _ _ hr hs ht
    (section_meet Z ord step big reg alg gen va vt oa ro ba xd yd cx cy hx' hy' cz m)
    (section_join Z ord step big reg alg gen va vt gb ro xd yd cx cy hx' hy'
      (fg.output_mem_of_pairMember ll) ((fib L ld _).mp ll) j)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
