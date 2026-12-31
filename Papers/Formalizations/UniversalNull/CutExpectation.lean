import Formalizations.UniversalNull.DigitCuts
import Formalizations.UniversalNull.ThresholdMean
import Formalizations.UniversalNull.VoterColumn

/-! Read a bounded real name against a finitely additive charge. Threshold prices approximate the result uniformly. -/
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
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)
variable (cuts : DigitCuts_d pairs w B S z T x n.val V)
    (pan : Panel_d pairs B S z J F)
    (col : Column_d pairs w J F T x f)
    (cost : Charge_d pairs w B S z σ)
    (paid : Profile_d pairs w n.val h)
    (read : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate Expected_d / expected_m (w B S z σ T x r) in M using Λ :=
  ⟪unitReal_sat_l(w,r) ∧ ∃ J I H F f s, panel_sat_l(B,S,z,J,F) ∧
    trials_sat_l(w,J,I,H) ∧ FilterZF.maximal_sat_d(I,H) ∧
    (∀ y ∈ B, ∀ a, entry_sat_l(y,a,σ) → ∃ b, Samples.limit_sat_l(w,H,F,y,b) ∧ valueEq_sat_l(a,b)) ∧
    Pricing.column_sat_l(w,J,F,T,x,f) ∧ Average.mean_sat_l(w,H,f,s) ∧ valueEq_sat_l(r,s)⟫

include cuts pan col in
theoremₛ cut_vote (iv : ent i v V) (hj : M.mem j J) :
    Exceeds_d M f n.val j i ↔ Samples.Vote_d M F v j := by
  obtain_dep ⟨_,_,ff,states⟩ := pan
  obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ hj
  have st := states j U ju
  have rd := reading_at Z col hj ju
  let k := term Z col.1 n hj
  have nk := digit_entry (voter_real Z col.1 hj) n
  obtain_dep ⟨Y,yu,mark⟩ := (rd.2 _ n.mem _ k.mem).mp nk
  obtain ⟨yes,no⟩ := cuts.2 _ _ iv _ k.mem _ (st.1.1 _ yu) mark
  rw [exceeds_iff Z col.1 n hj]
  have vb := cuts.1.output_mem_of_pairMember iv
  refine ⟨fun ik => ⟨U,ju,st.2.1 _ yu _ vb (yes ik)⟩,?_⟩
  rintro ⟨W,jw,vw⟩
  have vu : M.mem v U := ff.1.2 _ _ _ jw ju ▸ vw
  by_contra ik
  exact st.1.2.1 ((st.2.2.1 _ (st.1.1 _ yu) _ vb z (no ik)).mpr ⟨yu,vu⟩)

include cuts cost in
theoremₛ cut_profile :
    ∃ h, Profile_d pairs w n.val h ∧ ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ := by
  obtain_dep ⟨_,_,ff⟩ := cost.1
  obtainₛ h,fh,rule := ⟪σ ∘ V⟫ via cuts.1, ff
  refine ⟨h,?_,fun i r => (rule _ _).trans ⟨And.right,
    fun ⟨v,iv,vr⟩ => ⟨cuts.1.input_mem_of_pairMember iv,v,iv,vr⟩⟩⟩
  intro i hi
  obtain_dep ⟨r,_,ir⟩ := fh.2.2 _ hi
  obtain_dep ⟨_,v,_,vr⟩ := (rule _ _).mp ir
  exact ⟨r,ir,(cost.2.1 _ _ vr).1,fun _ is' => fh.1.2 _ _ _ is' ir⟩

include cuts paid read in
theoremₛ expected_estimate (est : Expected_d pairs w B S z σ T x r) :
    Near (digit est.1 n * n) (total Z paid n (fun _ h => h) n.small)
      (n+(n+(n+n))) := by
  have data := est.2
  obtain_dep ⟨J,I,H,F,f,s,pan,tr,ultra,agree,col,mr,eq⟩ := data
  have tests : ∀ i, M.mem i n.val → ∀ r, ent i r h → ∃ y s, Samples.Limit_d pairs w H F y s ∧
      ValueEq_d M r s ∧ ∀ j, M.mem j J → (Exceeds_d M f n.val j i ↔ Samples.Vote_d M F y j) := by
    intro i _ r ir
    obtain_dep ⟨v,iv,vr⟩ := (read _ _).mp ir
    obtain_dep ⟨s,lim,rs⟩ := agree _ (cuts.1.output_mem_of_pairMember iv) _ vr
    exact ⟨v,s,lim,rs,fun _ hj => cut_vote Z hw n cuts pan col iv hj⟩
  have l := (close_digit est.1 (mean_real Z hw tr col.1 mr) eq n).scale n
  rw [one_mul] at l
  exact l.trans (mean_thresholds Z col.1 n paid tr ultra tests mr)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
