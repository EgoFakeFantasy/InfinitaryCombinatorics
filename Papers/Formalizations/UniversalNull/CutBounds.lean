import Formalizations.UniversalNull.DominatedGenerators
import Formalizations.UniversalNull.CutGenerators
import Formalizations.UniversalNull.MaskSeparation

/-! Indicator profiles turn an upper bound on clopen tests into a bound on the restricted means on every event. -/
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
open Compression
variable (cost : ∀ x r s, ent x r σ → Limit_d pairs w H F x s → ValueEq_d M r s)
local_alias "restrictedTo" => fun f W => ∀ x r, ent x r W → CutMean_d pairs r x f H F J w
variable (one : ∀ j, ∀ hj : M.mem j J, votes d j → ∀ n : Mesh Z hw, term Z pg n hj = n)
    (zero : ∀ j, ∀ hj : M.mem j J, ¬ votes d j → ∀ n : Mesh Z hw, term Z pg n hj = 0)

include hw tr ultra pg pan pr cost one zero in
theoremₛ cut_indicator (hx : M.mem x B) (hd : M.mem d B) (m : Meet_d pairs B S x d v)
    (vr : ent v r σ) (a : CutMean_d pairs s x g H F J w) : ValueEq_d M r s := by
  obtain_dep ⟨h,t,ph,mt,eq,yes,no⟩ := indicator_price Z hw tr ultra cost pr vr
  obtain_dep ⟨k,b,ms⟩ := a
  have same : ValueEq_d M t s := by
    apply mean_eq Z hw tr ultra ph b.1 mt ms
    intro j hj
    obtain_dep ⟨_,_,ff,states⟩ := pan
    obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ hj
    have vote q : votes q j ↔ M.mem q U :=
      ⟨fun ⟨T,jt,qt⟩ => (ff.1.2 _ _ _ jt ju) ▸ qt,fun qu => ⟨U,ju,qu⟩⟩
    have meet : votes v j ↔ votes x j ∧ votes d j := by
      rw [vote v,vote x,vote d]
      exact (states j U ju).2.2.1 _ hx _ hd _ m
    apply from_near (voter_real Z ph hj) (voter_real Z b.1 hj) (0 : Mesh Z hw)
    intro n
    change Near (term Z ph n hj) (term Z b.1 n hj) 0
    by_cases vx : votes x j
    · rw [accepted_term Z hw pg b hj vx]
      by_cases vd : votes d j
      · rw [yes _ hj (meet.mpr ⟨vx,vd⟩),one _ hj vd]
        exact Near.refl _
      rw [no _ hj (fun h => vd (meet.mp h).2),zero _ hj vd]
      exact Near.refl _
    rw [no _ hj (fun h => vx (meet.mp h).1),rejected_term Z hw b hj vx]
    exact Near.refl _
  exact eq_chain Z hw (pr.2.1 _ _ vr).1 (mean_real Z hw tr ph mt) (mean_real Z hw tr b.1 ms) eq same

include hw tr ultra pf pg alg pan pr exh cost one zero in
theoremₛ cut_bound_from_tests (hd : M.mem d B)
    (sub : M.MemberSubset Q B) (closed : StableMeets_d pairs B S Q)
    (neg : NegClosed_d pairs B S z Q)
    (gen : ∀ H, Old_d pairs B S z H → M.MemberSubset Q H → M.MemberSubset B H)
    (top : ∀ x, Bsup_d pairs B S B x → M.mem x Q)
    (le : ∀ y, M.mem y Q → ∀ v r s, Meet_d pairs B S y d v → ent v s σ →
      CutMean_d pairs r y f H F J w → ValueLE_d M r s) (hx : M.mem x B) :
    ∃ r s, CutMean_d pairs r x f H F J w ∧ CutMean_d pairs s x g H F J w ∧ ValueLE_d M r s := by
  obtain_dep ⟨P,W₀,ff,lf⟩ := cut_means Z hw tr pf B F
  obtain_dep ⟨P',W₁,fg,lg⟩ := cut_means Z hw tr pg B F
  have af := cut_additive Z hw tr ultra pf alg pan ff lf
  have ag := cut_additive Z hw tr ultra pg alg pan fg lg
  have bd : ∀ y, M.mem y Q → PriceBound M W₀ W₁ y := by
    intro y hy r s yr ys
    obtain_dep ⟨v,m⟩ := alg.meet _ _ (sub _ hy) hd
    obtain_dep ⟨a,_,va⟩ := pr.1.choose_spec.2.2.2 _ m.1
    have eq := cut_indicator Z hw tr ultra pg pan pr cost one zero (sub _ hy) hd m va (lg _ _ ys)
    exact value_trans Z (af.2.1 _ _ yr) (pr.2.1 _ _ va).1 (ag.2.1 _ _ ys)
      (le _ hy _ _ _ m va (lf _ _ yr)) eq.1 hw
  have atX := dominated_generators Z hw alg pr exh af ag
    (fun y _ => cut_dominated Z hw tr ultra pr cost lf y)
    (fun y _ => cut_dominated Z hw tr ultra pr cost lg y) sub closed neg gen top bd hx
  obtain_dep ⟨r,_,xr⟩ := ff.2.2 x hx
  obtain_dep ⟨s,_,xs⟩ := fg.2.2 x hx
  exact ⟨r,s,lf _ _ xr,lg _ _ xs,atX r s xr xs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
