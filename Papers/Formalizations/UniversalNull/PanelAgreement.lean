import Formalizations.UniversalNull.PanelMarks
import Formalizations.UniversalNull.CrossMarks
import Formalizations.UniversalNull.PanelTransport

/-! Test equality of named charges in every generic extension using only scalar comparisons on constant panels in the ground. -/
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
open Forest Insertion Samples.Disintegration RandomInput
variable {θ χ Λ Δ Ψ Φ φ ε : M.Domain}
variable (alg : Cba_d pairs B S z)
    (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b C L c u)
variable (pan : Panel_d pairs B S z J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (st : State_d pairs B S z U)
    (one : ∀ a, M.mem a J → ent a U F)
    (hj : M.mem j J)

open Compression

include Z ord onto hb top nt nu in
theoremₛ agreement_of_cross (bound : ∀ x y, ent x y h → M.mem y C)
    (test : ∀ x y, ent x y h → CrossPrice_d M D R b t u x y) :
    NamedAgreement_d M D R b t h u := by
  apply force_agreement Z ord hb top enum onto nt.1 nu.1
  intro Γ gs e chk inj full a d va vd x y r xy xr
  obtain_dep ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp (preserves_zfc_l ord Z gs).1 e inj full xy
  have fee := read_charge Z ord gs hb top e chk nu vd
  obtain_dep ⟨s,_,ys⟩ := fee.1.choose_spec.2.2.2 _ ((image_member_l e inj full).mpr (bound _ _ pq))
  exact ⟨s,ys,(cross_price Z ord enum onto hb top nt.1 nu.1).mp
    (test p q pq) Γ gs e chk inj full a d va vd r s xr ys⟩

include hw alg ord reg onto hb top nt nu in
theoremₛ panel_cross (hx : M.mem x A) (hy : M.mem y C)
    (check : ComparePanels pairs w D R b B S z A E o t C L c u x y) :
    CrossPrice_d M D R b t u x y := by
  obtain_dep ⟨T,tab,digits⟩ := state_digits Z ord hb top reg nt
  obtain_dep ⟨Q,tab',digits'⟩ := state_digits Z ord hb top reg nu
  have ta := force_digits Z ord hb top enum onto tab digits nt
  have tb := force_digits Z ord hb top enum onto tab' digits' nu
  exact cross_of_marks Z hx ord reg enum onto hb top nt nu ta tb hy
    (compare_marks Z hw alg ord reg enum onto hb top nt nu hx hy ta tb check)

include hw alg ord reg onto hb top nt nu in
theoremₛ panel_agreement (bound : ∀ x y, ent x y h → M.mem x A ∧ M.mem y C)
    (test : ∀ x y, ent x y h → ComparePanels pairs w D R b B S z A E o t C L c u x y) :
    NamedAgreement_d M D R b t h u := by
  apply agreement_of_cross Z ord enum onto hb top nt nu (fun _ _ xy => (bound _ _ xy).2)
  intro x y xy
  exact panel_cross Z hw alg ord reg enum onto hb top nt nu (bound x y xy).1 (bound x y xy).2
    (test x y xy)

include hw alg ord reg onto hb top nt nu pan tr ultra in
theoremₛ restrict_panel (sample : PanelValue pairs w D R b B J F H A E o t σ)
    (cost : Charge_d pairs w C L c τ) (hom : Bh_d pairs C L c A E o h)
    (pull : NamedCompositeView Z (D := D) (V := R) b t h u) (margin : Marginal_d M h τ σ) :
    PanelValue pairs w D R b B J F H C L c u τ := by
  obtain_dep ⟨rate,T,truth,mix⟩ := sample
  exact ⟨cost,panel_restrict Z hw alg ord reg enum onto hb top nt pan tr ultra truth rate mix nu
    cost pull hom margin⟩

include hw alg ord reg onto hb top nt nu pan tr ultra in
theoremₛ extend_panel (sample : PanelValue pairs w D R b B J F H A E o t σ)
    (cost : Charge_d pairs w C L c τ)
    (view : SectionView Z ord w b A E o X t u)
    (sect : SectionIntegral_d pairs w A E o σ X τ)
    (cuts : ∀ y, M.mem y C → ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w A E o X y n V) :
    PanelValue pairs w D R b B J F H C L c u τ := by
  obtain_dep ⟨rate,T,truth,mix⟩ := sample
  exact ⟨cost,panel_tower Z hw alg ord reg enum onto hb top nt pan tr ultra truth rate mix nu
    cost view sect cuts⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
