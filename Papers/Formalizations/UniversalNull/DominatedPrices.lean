import Formalizations.UniversalNull.ExhaustiveContinuity
import Formalizations.UniversalNull.HighestDigit
import Formalizations.UniversalNull.CutAdditivity

/-! Finite additivity and domination by an exhaustive probability imply continuity for all internally directed suprema, including the empty one. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
open Forest Insertion Samples.Disintegration RandomInput
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g) (ph : Profile_d pairs w J h)
variable (alg : Cba_d pairs B S z) (pan : Panel_d pairs B S z J F)
local_alias "votes" => Samples.Vote_d M F
variable (pr : Probability_d pairs w B S z σ) (exh : Exhaustive_d pairs w B S z σ)

include hw alg pr exh in
theoremₛ directed_residue (sub : M.MemberSubset E B) (dir : Rising_d M E S)
    (sup : Bsup_d pairs B S E x) (inh : ∃ y, M.mem y E) (n : Mesh Z hw) :
    ∃ y l d c, M.mem y E ∧ Imp_d pairs B S y z l ∧ Meet_d pairs B S x l d ∧
      ∃ dc : ent d c σ, digit (pr.2.1 _ _ dc).1 n ≤ 1+(1+1) := by
  obtain_dep ⟨a,_,xa⟩ := pr.1.choose_spec.2.2.2 _ sup.1
  have ha := (pr.2.1 _ _ xa).1
  obtain_dep ⟨v,hv,bound,atMax⟩ := highest_digit Z hw (charge_of_price Z pr) sub inh
  have av := Laws.charge_continuous Z hw alg pr exh sub sup dir xa hv bound
  obtain_dep ⟨y,hy,b,yb,mb⟩ := atMax _ _ (digit_entry hv n)
  have hb := (pr.2.1 _ _ yb).1
  have ab : digit ha n ≤ digit hb n + 1 := by
    rw [Mesh.ext (digit_at (n := n) hb mb)]
    exact (value_le ha hv).mp av n
  obtain_dep ⟨l,neg⟩ := alg.imp _ _ (sub _ hy) alg.bot_mem
  obtain_dep ⟨d,m⟩ := alg.meet _ _ sup.1 neg.1
  obtain ⟨dis,join⟩ := divide_event Z hw alg.toBoolean_d sup.1 (sub _ hy) neg
    (meet_comm_d pairs (meet_of_le_l pairs alg.order (sub _ hy) sup.1 (sup.2.1 _ hy))) m
  obtain_dep ⟨c,_,dc⟩ := pr.1.choose_spec.2.2.2 _ m.1
  have hc := (pr.2.1 _ _ dc).1
  have small : digit hc n ≤ 1+(1+1) := by
    apply le_of_add_le_add_left (a := digit hb n)
    rw [← add_assoc]
    exact le_trans (sum_error hb hc ha (pr.2.2 _ _ _ _ _ _ yb dc xa dis join) n).1 (add_le_add_left ab _)
  exact ⟨y,l,d,c,hy,neg,m,dc,small⟩

include hw alg pr exh in
theoremₛ dominated_prices (pa : AdditivePrices Z Z id w B S z W)
    (dom : ∀ x, M.mem x B → PriceBound M W σ x) : ContinuousPrices Z Z id w B S W := by
  intro E sub dir x sup r t xr ht upper
  have hr := pa.2.1 _ _ xr
  obtain_dep ⟨a,_,xa⟩ := pr.1.choose_spec.2.2.2 _ sup.1
  have ha := (pr.2.1 _ _ xa).1
  by_cases inh : ∃ y, M.mem y E
  swap
  · have eq := alg.order.antisymm _ _ sup.1 alg.bot_mem
      (sup.2.2 _ alg.bot_mem (fun _ h => (inh ⟨_,h⟩).elim)) (alg.bot_le _ sup.1)
    apply value_trans Z hr ha ht (dom _ sup.1 _ _ xr xa) _ hw
    apply Laws.lower_zero Z hw ha ht
    rintro ⟨n,k,nk,i,ik⟩
    exact (pr.2.1 _ _ xa).2.1 eq _ _ nk _ ik
  apply from_error hr ht (1+(1+(1+(1+1)))+(1+1) : Mesh Z hw)
  intro n
  obtain_dep ⟨y,l,d,c,hy,neg,m,dc,small⟩ := directed_residue Z hw alg pr exh sub dir sup inh n
  obtain_dep ⟨s,ys,st⟩ := upper _ hy
  have hs := pa.2.1 _ _ ys
  obtain ⟨dis,join⟩ := divide_event Z hw alg.toBoolean_d sup.1 (sub _ hy) neg
    (meet_comm_d pairs (meet_of_le_l pairs alg.order (sub _ hy) sup.1 (sup.2.1 _ hy))) m
  obtain_dep ⟨u,du⟩ := pa.1 _ m.1
  have hc := (pr.2.1 _ _ dc).1
  have hu := pa.2.1 _ _ du
  have cheap := le_trans ((value_le hu hc).mp (dom _ m.1 _ _ du dc) n) (add_le_add_left small 1)
  calc
    _ ≤ digit hs n + digit hu n + (1+1) :=
      (sum_error hs hu hr (pa.2.2 _ _ _ _ _ _ ys du xr dis join) n).2
    _ ≤ (digit ht n + 1) + (1+(1+1)+1) + (1+1) :=
      add_le_add_left (add_le_add ((value_le hs ht).mp st n) cheap) _
    _ = _ := by simp only [add_assoc]

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
