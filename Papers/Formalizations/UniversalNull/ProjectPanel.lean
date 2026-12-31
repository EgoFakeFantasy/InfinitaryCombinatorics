import Formalizations.UniversalNull.ExhaustiveMarginal
import Formalizations.UniversalNull.NamedCharge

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Disintegration Birth Samples.Mesh
variable {Γ H' A' B' U' T' K' : M.Domain}
variable (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y W y, ent Y y L → ent W y L → Y = W)
    (pg : Probability_d pairs w B S z g)
    (exh : Exhaustive_d pairs w B S z g) (ch : Charge_d pairs w A R o f)
    (margin : ∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (exhaust : Exhaust_d pairs w B S z L H F)
    (live : ∀ Y y, Y ≠ z → ent Y y L → ∃ n, M.mem n w ∧ Frequent_d pairs H F n y)
    (source : ∀ x, ChargeHit_d M f x → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x)

section
variable (src : BooleanZF.Boolean_d pairs B S z) (hom : BooleanZF.Bh_d pairs B S z A R o L)

include src hom in
theoremₛ restrict_voter_finite (st : State_d pairs A R o U)
    (sub : M.MemberSubset W B) (rule : ∀ Y y, ent Y y L → (M.mem Y W ↔ M.mem y U)) :
    State_d pairs B S z W := by
  have meets X (hx : M.mem X B) Y (hy : M.mem Y B) T (m : BooleanZF.Meet_d pairs B S X Y T) :
      M.mem T W ↔ M.mem X W ∧ M.mem Y W := by
    obtain_dep ⟨x,xa,xx⟩ := hom.function.2.2 _ hx
    obtain_dep ⟨y,ya,yy⟩ := hom.function.2.2 _ hy
    obtain_dep ⟨a,_,ta⟩ := hom.function.2.2 _ m.1
    rw [rule _ _ ta,rule _ _ xx,rule _ _ yy]
    exact st.2.2.1 _ xa _ ya _ (hom.meet _ _ _ _ _ _ xx yy ta m)
  have neg X (hx : M.mem X B) Y (ny : BooleanZF.Imp_d pairs B S X z Y) :
      M.mem Y W ↔ ¬ M.mem X W := by
    obtain_dep ⟨x,xa,xx⟩ := hom.function.2.2 _ hx
    obtain_dep ⟨y,_,yy⟩ := hom.function.2.2 _ ny.1
    rw [rule _ _ yy,rule _ _ xx]
    exact st.2.2.2 _ xa _ (hom.neg _ _ _ _ xx yy ny)
  have out : ¬ M.mem z W := fun h => st.1.2.1 ((rule _ _ hom.zero).mp h)
  refine ⟨⟨sub,out,?_,?_⟩,?_,meets,neg⟩
  · obtain_dep ⟨Y,n⟩ := src.imp _ _ src.bot_mem src.bot_mem
    exact ⟨Y,(neg _ src.bot_mem _ n).mpr out⟩
  · intro X hx Y hy
    obtain_dep ⟨T,m⟩ := src.meet _ _ (sub _ hx) (sub _ hy)
    exact ⟨T,(meets _ (sub _ hx) _ (sub _ hy) _ m).mpr ⟨hx,hy⟩,
      BooleanZF.meet_bounds_d pairs src.order m⟩
  intro X hx Y hy xy
  exact ((meets _ (sub _ hx) _ hy _
    (BooleanZF.meet_of_le_l pairs src.order (sub _ hx) hy xy)).mp hx).2

include src hom pan in
theoremₛ project_panel_finite :
    ∃ G, Panel_d pairs B S z J G ∧ ∀ j, M.mem j J → ∀ Y y, ent Y y L →
      (Samples.Vote_d M G Y j ↔ Samples.Vote_d M F y j) := by
  obtainₛ P,pw := ⟪𝒫(B)⟫
  obtainₛ G,fg,read := ⟪j ∈ J ↦ W ∈ P | ∀ Y, Y ∈ W ↔ Y ∈ B ∧ ∃ y, entry_sat_l(Y,y,L) ∧
    Samples.vote_sat_l(F,y,j)⟫ using pairs
  case total =>
    intro j _
    obtainₛ W,cut := ⟪Y ∈ B | ∃ y, entry_sat_l(Y,y,L) ∧ Samples.vote_sat_l(F,y,j)⟫
    exact ⟨W,cut⟩
  case unique =>
    intro j _ X Y a d
    exact Z.1.eq_of_same_members _ _ fun s => (a s).trans (d s).symm
  case bound =>
    intro j W _ cut
    exact (pw _).mpr (fun y h => ((cut y).mp h).1)
  have rule j W (jw : ent j W G) Y y (yy : ent Y y L) :
      M.mem Y W ↔ Samples.Vote_d M F y j := by
    rw [((read _ _).mp jw).2]
    exact ⟨fun ⟨_,x,yx,h⟩ => hom.function.1.2 _ _ _ yx yy ▸ h,
      fun h => ⟨hom.function.input_mem_of_pairMember yy,y,yy,h⟩⟩
  have pg : Panel_d pairs B S z J G := by
    refine ⟨P,pw,fg,?_⟩
    intro j W jw
    have pf := pan
    obtain_dep ⟨_,_,ff,states⟩ := pf
    obtain_dep ⟨U,_,ju⟩ := ff.2.2 _ (fg.input_mem_of_pairMember jw)
    exact restrict_voter_finite Z src hom (states _ _ ju)
      ((pw _).mp (fg.output_mem_of_pairMember jw)) fun Y y yy =>
        (rule _ _ jw _ _ yy).trans (vote_at Z pan ju _)
  refine ⟨G,pg,?_⟩
  intro j hj Y y yy
  obtain_dep ⟨W,_,jw⟩ := fg.2.2 _ hj
  exact (vote_at Z pg jw _).trans (rule _ _ jw _ _ yy)
end

include alg emb in
theoremₛ restrict_voter (st : State_d pairs A R o U)
    (sub : M.MemberSubset W B) (rule : ∀ Y y, ent Y y L → (M.mem Y W ↔ M.mem y U)) :
    State_d pairs B S z W := by
  exact restrict_voter_finite Z alg.toBoolean_d emb.toBh_d st sub rule

include alg emb pan in
theoremₛ project_panel :
    ∃ G, Panel_d pairs B S z J G ∧ ∀ j, M.mem j J → ∀ Y y, ent Y y L →
      (Samples.Vote_d M G Y j ↔ Samples.Vote_d M F y j) := by
  exact project_panel_finite Z pan alg.toBoolean_d emb.toBh_d

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
