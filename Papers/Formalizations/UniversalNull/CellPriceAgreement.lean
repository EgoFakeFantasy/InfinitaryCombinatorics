import Formalizations.UniversalNull.FairProbability
import Formalizations.UniversalNull.EventAccuracy

/-! Two cell constructions for the same full random order give equivalent real values, even with different panels. -/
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
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable (rnd : Full_d pairs w P D V)
    (lo : Forest.Regular_d M D V B S z) (ba : Cba_d pairs B S z)
    (p₀ : CellPrice_d pairs w P D B S z g)
    (hi : Forest.Regular_d M D V K H o) (ka : Cba_d pairs K H o)
    (p₁ : CellPrice_d pairs w P D K H o h)

include hw rnd lo ba p₀ hi ka p₁ in
theoremₛ cell_price_agreement (xr : ent x r g) (xs : ent x s h) : ValueEq_d M r s := by
  have py := rnd.2.1.1
  have hr := (p₀.1.2.1 _ _ xr).1
  have hs := (p₁.1.2.1 _ _ xs).1
  have left := fair_of_cell Z hw rnd lo ba p₀
  have right := fair_of_cell Z hw rnd hi ka p₁
  obtain_dep ⟨X,mx,rep⟩ := open_represents Z hw rnd
    ((lo.1 _).mp (p₀.1.1.choose_spec.2.input_mem_of_pairMember xr))
  apply from_near hr hs (((1+1)+(1+1))+1+((1+1)+(1+1)))
  intro m
  obtain_dep ⟨U,C,eu,cl,out⟩ := mx.1.2 _ (m+1+1+1+1).mem
  have mc := meas_open Z hw py (open_of_clopen cl)
  obtain_dep ⟨y,op,cy⟩ := event_of_meas Z hw rnd mc
  obtain_dep ⟨a,_,ya⟩ := p₀.1.1.choose_spec.2.2.2 _ ((lo.1 _).mpr op)
  obtain_dep ⟨b,_,yb⟩ := p₁.1.1.choose_spec.2.2.2 _ ((hi.1 _).mpr op)
  have first := event_accuracy Z hw rnd lo ba p₀ mx.1 mc rep cy xr ya m eu out
  have last := event_accuracy Z hw rnd hi ka p₁ mx.1 mc rep cy xs yb m eu out
  refine (first.trans ?_).trans last.symm
  obtain_dep ⟨sub,n,hn,dec⟩ := cl
  obtain_dep ⟨A,wa⟩ := words Z n C
  obtainₛ W,pw := ⟪𝒫(n)⟫
  have fw := small_words Z hw hn pw
  have fa := words_finite Z hw hn wa
  have aw : M.MemberSubset A W := fun x h => (pw _).mpr ((wa x).mp h).2
  have ha := (p₀.1.2.1 _ _ ya).1
  have hb := (p₁.1.2.1 _ _ yb).1
  have low := ((within_iff m (digit ha m) fw fa aw).mp
    (left.2.2 _ _ _ ya sub cy _ hn dec _ _ wa pw _ _ (digit_entry ha m))).2
  have high := ((within_iff m (digit hb m) fw fa aw).mp
    (right.2.2 _ _ _ yb sub cy _ hn dec _ _ wa pw _ _ (digit_entry hb m))).2
  have pos := cube_positive Z hw pw fw
  exact ⟨le_of_mul_le_mul_right (le_trans low.1 high.2) pos,le_of_mul_le_mul_right (le_trans high.1 low.2) pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
