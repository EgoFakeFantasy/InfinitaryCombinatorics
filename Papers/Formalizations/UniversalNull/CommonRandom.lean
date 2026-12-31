import Formalizations.UniversalNull.StageSlot
import Formalizations.UniversalNull.SquareColumns
import Formalizations.UniversalNull.PlannedSquare
import Formalizations.UniversalNull.CanRandomPlan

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
open Forest Insertion Samples
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (pq : Projection_d pairs E J D V q) (paid : Fa_d pairs w D V b E J q)
    (one : RandomStage_d pairs w P D V b K B z A T t W C S y f H O G N k Ψ Φ)
    (two : RandomStage_d pairs w P E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (lo : ∀ i, M.mem i a ↔ M.mem i H ∧ i ≠ z)
    (hi : ∀ i, M.mem i a₁ ↔ M.mem i H₁ ∧ i ≠ z)

variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate StableRandom_d / stableRandom_m
    (w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I) in M using I₀ :=
  ⟪cond_order_sat_l(a,O,a) ∧ C ∈ a ∧ (∀ x ∈ a, entry_sat_l(x,C,O)) ∧
    cond_order_sat_l(a₁,O₁,a₁) ∧ X ∈ a₁ ∧ (∀ x ∈ a₁, entry_sat_l(x,X,O₁)) ∧
    BooleanZF.cbh_sat_l(H,O,z,H₁,O₁,z,F) ∧
    (∀ i j y, entry_sat_l(i,y,F) → entry_sat_l(j,y,F) → Formula.satisfies_extensionalEq_iff_eq(i,j)) ∧
    Insertion.projection_sat_l(a₁,O₁,a,O,p) ∧ section_sat_l(a₁,O₁,a,O,p,I) ∧
    (∀ i y, entry_sat_l(i,y,I) ↔ i ∈ a ∧ entry_sat_l(i,y,F)) ∧
    stateSquare_sat_l(w,D,V,b,E,J,q,a,O,C,a₁,O₁,p,Φ,Φ₁) ∧
    (∀ v i x y, entry_sat_l(v,i,q) → entry_sat_l(i,x,Φ) → entry_sat_l(v,y,Φ₁) → entry_sat_l(y,x,p)) ∧
    (∀ Q, section_sat_l(E,J,D,V,q,Q) → ∀ i v x y,
       entry_sat_l(i,v,Q) → entry_sat_l(i,x,Φ) → entry_sat_l(v,y,Φ₁) → entry_sat_l(x,y,I)) ∧
    ∀ r i j, entry_sat_l(r,i,Ψ) → entry_sat_l(r,j,Ψ₁) → entry_sat_l(i,j,F)⟫

include hw py onto pq one two lo hi in
theoremₛ stable_random :
    ∃ F p I, StableRandom_d pairs w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I := by
  obtain_dep ⟨L,sl,_,left⟩ := stage_section Z one
  obtain_dep ⟨M₁,sr,_,right⟩ := stage_section Z two
  obtain_dep ⟨Λ,marks⟩ := matched_slots Z w P D V b A t k C E J c A₁ t₁ l X
  have st := one
  have st₁ := two
  obtain_dep ⟨od,hb,top,_,_,names,_,step,oc,_,hy,roof,_,pr,coord,reg,alg,_,ev,_,fl,col,_⟩ := st
  obtain_dep ⟨oe,hc,high,_,_,names₁,_,step₁,ox,_,hy₁,roof₁,_,pg,co,ro,big,_,ev₁,_,fr,row,_⟩ := st₁
  obtain_dep ⟨h,ph,comp⟩ := Insertion.compose Z pg pq
  have plan := can_random_plan_over Z hw py od oc hb top enum onto oe hc high pq names step
    coord ev.1 names₁ step₁ ox pg sr co ev₁.1 comp marks
  have base v x i (vx : ent v x M₁) (vi : ent v i q) :=
    (comp x i).mpr ⟨v,sr.2.1 _ _ vx,vi⟩
  obtain_dep ⟨F,p,I,hom,mono,pp,sc,im,sq,corr,send⟩ :=
    planned_square Z od ox ph hb top oc pr enum onto pq sl hy roof hy₁ roof₁ reg alg ro big lo hi
      sr.1 fl fr left right base plan
  obtain ⟨oa,hC,up⟩ := positive_opens Z hy reg alg lo
  obtain ⟨oa₁,hX,up₁⟩ := positive_opens Z hy₁ ro big hi
  refine ⟨F,p,I,oa,hC,up,oa₁,hX,up₁,hom,mono,pp,sc,im,sq,
    ?_,?_,
    fun _ _ _ => stage_transfer Z hw py enum onto one two marks hom send⟩
  · intro v i x y vi ix vy
    have yh := (hi _).mpr ⟨fr.output_mem_of_pairMember vy,live_column Z pg row vy ro.2.1 oe⟩
    obtain_dep ⟨j,_,yj⟩ := pp.1.2.2 _ yh
    exact corr _ _ _ _ _ vi ix vy yj ▸ yj
  intro Q sec i v x y iv ix vy
  have xh := (lo _).mpr ⟨fl.output_mem_of_pairMember ix,live_column Z pr col ix reg.2.1 od⟩
  obtain_dep ⟨u,_,xu⟩ := sc.1.2.2 _ xh
  exact square_columns Z od pr col reg lo oa oe pq ox pg ro hi row fl fr pp sc corr sec iv ix vy xu ▸ xu

set_predicate CommonRandom_d / commonRandom_m
    (w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I) in M using I₀ :=
  ⟪cond_order_sat_l(a,O,a) ∧ C ∈ a ∧ (∀ x ∈ a, entry_sat_l(x,C,O)) ∧
    cond_order_sat_l(a₁,O₁,a₁) ∧ X ∈ a₁ ∧ (∀ x ∈ a₁, entry_sat_l(x,X,O₁)) ∧
    BooleanZF.cbh_sat_l(H,O,z,H₁,O₁,z,F) ∧
    (∀ i j y, entry_sat_l(i,y,F) → entry_sat_l(j,y,F) → Formula.satisfies_extensionalEq_iff_eq(i,j)) ∧
    Insertion.projection_sat_l(a₁,O₁,a,O,p) ∧ section_sat_l(a₁,O₁,a,O,p,I) ∧
    (∀ i y, entry_sat_l(i,y,I) ↔ i ∈ a ∧ entry_sat_l(i,y,F)) ∧
    stateSquare_sat_l(w,D,V,b,E,J,q,a,O,C,a₁,O₁,p,Φ,Φ₁) ∧ fa_sat_l(w,a,O,C,a₁,O₁,p) ∧
    (∀ v i x y, entry_sat_l(v,i,q) → entry_sat_l(i,x,Φ) → entry_sat_l(v,y,Φ₁) → entry_sat_l(y,x,p)) ∧
    (∀ Q, section_sat_l(E,J,D,V,q,Q) → ∀ i v x y,
       entry_sat_l(i,v,Q) → entry_sat_l(i,x,Φ) → entry_sat_l(v,y,Φ₁) → entry_sat_l(x,y,I)) ∧
    ∀ r i j, entry_sat_l(r,i,Ψ) → entry_sat_l(r,j,Ψ₁) → entry_sat_l(i,j,F)⟫

include hw py onto pq paid one two lo hi in
theoremₛ common_random :
    ∃ F p I, CommonRandom_d pairs w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I := by
  obtain_dep ⟨F,p,I,oa,hC,up,oa₁,hX,up₁,hom,mono,pp,sc,im,sq,rest⟩ :=
    stable_random Z hw py enum onto pq one two lo hi
  exact ⟨F,p,I,oa,hC,up,oa₁,hX,up₁,hom,mono,pp,sc,im,sq,
    fa_of_square Z one.1 two.1 pq one.2.1 one.2.2.1 enum onto oa oa₁ pp hC up paid sq,rest⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
