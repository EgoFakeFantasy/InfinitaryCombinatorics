import Formalizations.UniversalNull.CellPriceAgreement
import Formalizations.UniversalNull.MixedPrice
import Formalizations.UniversalNull.FactorFilter
import Formalizations.UniversalNull.SectionBoolean
import Formalizations.UniversalNull.PullDigits
import Formalizations.UniversalNull.ActualLive

/-! Identify the charge read from the actual digit table with integration over the random section, for every choice of cell price in the extension. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing

open Samples Samples.Average Samples.Disintegration Birth BooleanZF
open YesMetaZFC.SetTheory.InnerModel
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω) (gb : Ω b)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (na : NamedCharge_d M w B R b D V z a)
    (ta : TruthDigits_d M w B R b a D K X)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l (stage.1) Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable (ι : M.Domain → (Ext).Domain)
    {A' T' P' a' K' H' z' g' : (Ext).Domain}
    (vals : FactorValue Z B R b A T t Ω ι A' T' P')
    (av : Qval_d M B R B Ω a a')
    (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')
    (data : CellPrice_d tar (ι w) P' A' K' H' z' g')

include hw py gen gb stage table na ta vals av ro ba data in
theoremₛ section_evaluation :
    ∃ G, Bh_d tar (ι D) (ι V) (ι z) K' H' z' G ∧
      (∀ Y, M.mem Y D → ∀ y, Entry_d Ext (ι Y) y G ↔ ∀ s, (Ext).mem s y ↔ hit Y s) ∧
      Marginal_d Ext G a' g' := by
  have st := stage
  obtain_dep ⟨ord,hb,top,_,_,_,_,step,big,_,_,_,_,_,_,reg,alg,_⟩ := st
  obtain_dep ⟨_,nat,rnd⟩ := factor_random Z hw py gen gb stage ι vals
  obtain_dep ⟨chk,inj,full,va,vt,vp⟩ := vals
  obtain_dep ⟨u,_,_,act,_,_,graph,tab⟩ := table
  obtain_dep ⟨v,vu⟩ := name_value_l (R := R) (z := B) (U := Ω) act.1
  obtain_dep ⟨⟨Γ,tr,_⟩,D',V',o',f',reg',alg',pr,fib⟩ :=
    read_actual_data Z ord step reg gen va vt ι inj full chk vp act vu
  obtain_dep ⟨G,fg,read⟩ := section_map Z ord step big reg gen va vt gb rnd.2.2.1 ro ι inj full tr chk
  refine ⟨G,section_boolean Z ord step big reg alg gen va vt gb rnd.2.2.1 ro ba ι inj full hw nat fg read,
    read,?_⟩
  intro X' y r s xy xr ys
  obtain_dep ⟨d,hd,rfl⟩ := (full _ _).mp (fg.input_mem_of_pairMember xy)
  obtain_dep ⟨d',hd',val,pay⟩ := fib d hd
  have eq : d' = y := (ez).1.eq_of_same_members _ _ fun p =>
    (val p).trans (((read _ hd _).mp xy) p).symm
  subst d'
  obtain_dep ⟨l,_,yl⟩ := pr.1.1.choose_spec.2.2.2 _ hd'
  have err := cell_price_agreement ez nat rnd reg' alg' pr ro ba data yl ys
  have cost := read_charge Z ord gen hb top ι chk na av
  have price := (pay _).mpr yl
  have test := graph_reads_at Z ord gen ι inj full chk gb graph vu d hd l price
  have fee := (cost.2.1 _ _ xr).1
  have rl : r = l := by
    apply fee.1.1.1.eq_of_pairMember_iff (ez).1 price.1.1.1.1
    intro n k
    have key n (hn : M.mem n w) k (hk : M.mem k w) :
        Entry_d Ext (ι n) (ι k) r ↔ Entry_d Ext (ι n) (ι k) l := by
      obtain_dep ⟨Y,_,m,_⟩ := tab _ hd _ hn _ hk
      apply Iff.trans _ (test _ hn _ hk _ m)
      have rd := read_true_digit Z ord gen hb top ta ι chk inj full av hd hn hk m
      refine ⟨fun nk => rd.mp ⟨r,xr,nk⟩,?_⟩
      intro gy
      obtain_dep ⟨s,xs,ns⟩ := rd.mpr gy
      exact cost.1.choose_spec.2.1.2 _ _ _ xs xr ▸ ns
    constructor
    · intro nk
      obtain_dep ⟨n,hn,rfl⟩ := (full _ _).mp (fee.1.input_mem_of_pairMember nk)
      obtain_dep ⟨k,hk,rfl⟩ := (full _ _).mp (fee.1.output_mem_of_pairMember nk)
      exact (key _ hn _ hk).mp nk
    intro nk
    obtain_dep ⟨n,hn,rfl⟩ := (full _ _).mp (price.1.1.input_mem_of_pairMember nk)
    obtain_dep ⟨k,hk,rfl⟩ := (full _ _).mp (price.1.1.output_mem_of_pairMember nk)
    exact (key _ hn _ hk).mpr nk
  exact rl.symm ▸ err

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
