import Formalizations.UniversalNull.CutDomination

/-! A generating family of masks suffices. It need not be order dense. -/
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

include hw alg in
theoremₛ subprobability_generators
    (pa : AdditivePrices Z Z id w B S z W₀) (pb : AdditivePrices Z Z id w B S z W₁)
    (ca : ContinuousPrices Z Z id w B S W₀) (cb : ContinuousPrices Z Z id w B S W₁)
    (sub : M.MemberSubset Q B) (closed : StableMeets_d pairs B S Q)
    (gen : ∀ H, Old_d pairs B S z H → M.MemberSubset Q H → M.MemberSubset B H)
    (top : ∀ x, Bsup_d pairs B S B x → M.mem x Q)
    (same : ∀ x, M.mem x Q → EqualPrice_d M W₀ W₁ x) (hx : M.mem x B) :
    EqualPrice_d M W₀ W₁ x := by
  obtainₛ P,read := ⟪x ∈ B | equalPrice_sat_l(W₀,W₁,x)⟫
  have qp : M.MemberSubset Q P := fun x h => (read _).mpr ⟨sub _ h,same x h⟩
  have dy : BooleanDynkin_d pairs B S z P := by
    refine ⟨fun _ h => ((read _).mp h).1,fun x h => qp x (top x h),?_,?_⟩
    · intro x xp y yp yx n d neg m
      obtain ⟨xb,ex⟩ := (read x).mp xp
      obtain ⟨yb,ey⟩ := (read y).mp yp
      exact (read _).mpr ⟨m.1,subtract_equal Z hw alg Z id hw pa pb xb yb yx neg m ex ey⟩
    intro I ip dir x sup
    have ib : M.MemberSubset I B := fun _ h => ((read _).mp (ip _ h)).1
    refine (read _).mpr ⟨sup.1,?_⟩
    intro r t xr xt
    have hr := pa.2.1 _ _ xr
    have ht := pb.2.1 _ _ xt
    refine ⟨ca _ ib dir _ sup _ _ xr ht ?_,cb _ ib dir _ sup _ _ xt hr ?_⟩
    · intro y hy
      obtain_dep ⟨s,ys⟩ := pa.1 _ (ib _ hy)
      obtain_dep ⟨a,ya⟩ := pb.1 _ (ib _ hy)
      exact ⟨s,ys,value_trans Z (pa.2.1 _ _ ys) (pb.2.1 _ _ ya) ht
        (((read _).mp (ip _ hy)).2 _ _ ys ya).1
        (additive_mono Z hw alg Z id hw pb (ib _ hy) sup.1 ya xt (sup.2.1 _ hy)) hw⟩
    intro y hy
    obtain_dep ⟨s,ys⟩ := pa.1 _ (ib _ hy)
    obtain_dep ⟨a,ya⟩ := pb.1 _ (ib _ hy)
    exact ⟨a,ya,value_trans Z (pb.2.1 _ _ ya) (pa.2.1 _ _ ys) hr
      (((read _).mp (ip _ hy)).2 _ _ ys ya).2
      (additive_mono Z hw alg Z id hw pa (ib _ hy) sup.1 ys xr (sup.2.1 _ hy)) hw⟩
  obtain_dep ⟨H,old,qh,hp⟩ := dynkin_algebra Z hw alg dy qp closed
  exact ((read _).mp (hp _ (gen _ old qh _ hx))).2

include hw tr ultra pf pg alg pan pr exh cost in
theoremₛ cut_generators (sub : M.MemberSubset Q B) (closed : StableMeets_d pairs B S Q)
    (gen : ∀ H, Old_d pairs B S z H → M.MemberSubset Q H → M.MemberSubset B H)
    (top : ∀ x, Bsup_d pairs B S B x → M.mem x Q)
    (same : ∀ x, M.mem x Q → ∀ r s, CutMean_d pairs r x f H F J w →
      CutMean_d pairs s x g H F J w → ValueEq_d M r s) (hx : M.mem x B) :
    ∃ r s, CutMean_d pairs r x f H F J w ∧ CutMean_d pairs s x g H F J w ∧ ValueEq_d M r s := by
  obtain_dep ⟨P,W₀,ff,lf⟩ := cut_means Z hw tr pf B F
  obtain_dep ⟨P',W₁,fg,lg⟩ := cut_means Z hw tr pg B F
  have eq := subprobability_generators Z hw alg
    (cut_additive Z hw tr ultra pf alg pan ff lf)
    (cut_additive Z hw tr ultra pg alg pan fg lg)
    (cut_continuous Z hw tr ultra pf alg pan pr exh cost ff lf)
    (cut_continuous Z hw tr ultra pg alg pan pr exh cost fg lg)
    sub closed gen top (fun y h r s yr ys => same y h _ _ (lf _ _ yr) (lg _ _ ys)) hx
  obtain_dep ⟨r,_,xr⟩ := ff.2.2 x hx
  obtain_dep ⟨s,_,xs⟩ := fg.2.2 x hx
  exact ⟨r,s,lf _ _ xr,lg _ _ xs,eq r s xr xs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
