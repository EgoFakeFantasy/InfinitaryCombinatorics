import Formalizations.UniversalNull.CompletionPoints
import Formalizations.UniversalNull.CompleteProjection
import Formalizations.UniversalNull.CutAdjoints

/-! A projection with a section presents its lower completion as the saturated opens inside the upper one. -/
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
open Forest Insertion Samples BooleanZF Compression Support
variable {D' V' b' U' T' c' C' S' R' A' z' H' Q' g' f' : M.Domain}
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f) (sec : Section_d pairs C S D V f J)
    (st : OpenPart_d pairs C S A R z U T F) (dm : Dmap_d C S C U T U F)
    (img : Image_d M A f Q) (old : Old_d pairs A R z Q)
    (lo : PositiveCarrier_d pairs Q R z Y N a) (hi : PositiveCarrier_d pairs A R z U T c)
    (pg : CutAdjoint_d pairs U T Y N g)
    (fg : fn G D Y) (comp : Composite_d M J F G)

include od oc pr st img in
theoremₛ saturated_algebra : Old_d pairs A R z Q := by
  obtain_dep ⟨X,_,same,closed⟩ := complete_coordinate Z oc od pr st.1 st.2.1
  have eq := Z.1.eq_of_same_members X Q fun x => (same x).trans (img x).symm
  exact eq ▸ closed

include od oc pr sec st img in
theoremₛ section_saturated (ip : ent i p J) (px : ent p x F) : M.mem x Q := by
  obtain_dep ⟨X,⟨B,W,L,ro,_,emb⟩,same,_⟩ := complete_coordinate Z oc od pr st.1 st.2.1
  obtain_dep ⟨y,ry⟩ := ropen_condition_l zf od (sec.1.input_mem_of_pairMember ip)
    (proper Z (sec.1.input_mem_of_pairMember ip))
  obtain_dep ⟨t,ht,yt⟩ := emb.1.function.2.2 _ ((ro.1 _).mpr ry.1)
  have rt := section_principal Z od pr sec ip ry ((st.1.1 _).mp ht) ((emb.2.1 _ _).mp yt).2
  obtain rfl := rt.unique_l zf (st.2.2.2.2 _ _ px)
  exact (img _).mpr ((same _).mp ((emb.2.2.2.1 _).mpr ⟨_,yt⟩))

include od oc pr sec st img lo in
theoremₛ saturated_points : ∃ G, fn G D Y ∧ Composite_d M J F G := by
  obtainₛ G,fg,read := ⟪F ∘ J⟫ via sec.1, st.2.2.2.1
  have co : Composite_d M J F G := fun i y =>
    (read _ _).trans ⟨And.right,fun h => ⟨sec.1.input_mem_of_pairMember h.choose_spec.1,h⟩⟩
  refine ⟨G,⟨fg.1,fg.2.1,?_⟩,co⟩
  intro i h
  obtain_dep ⟨y,hy,iy⟩ := fg.2.2 _ h
  obtain_dep ⟨p,ip,py⟩ := (co _ _).mp iy
  exact ⟨y,(lo.1.1 _).mpr ⟨section_saturated Z od oc pr sec st img ip py,
    ((st.2.2.1.1 _).mp hy).2⟩,iy⟩

include sec st img old lo pg fg comp in
theoremₛ saturated_projection (pi : ent p i f) (px : ent p x F) (iy : ent i y G) : ent x y g := by
  obtain_dep ⟨q,iq,qy⟩ := (comp _ _).mp iy
  obtain_dep ⟨t,ht,xt⟩ := pg.1.1.2.2 _ (st.2.2.2.1.output_mem_of_pairMember px)
  have hy := fg.output_mem_of_pairMember iy
  have eq : t = y := by
    refine cut_equal Z lo (closed_algebra Z st.2.1 old) ht hy ?_
    intro d hd
    have h := (img _).mp ((lo.1.1 _).mp hd).1
    have eqd : M.mem p d ↔ M.mem q d :=
      ⟨h.2 _ _ _ pi (sec.2.1 _ _ iq),h.2 _ _ _ (sec.2.1 _ _ iq) pi⟩
    exact (cut_below Z pg xt hd).symm.trans
      (((st.2.2.1.2 _ _).trans ((and_iff_right (st.2.2.2.1.output_mem_of_pairMember px)).trans
        (and_iff_right ((st.2.2.1.1 _).mpr ⟨h.1,((lo.1.1 _).mp hd).2⟩)))).trans
        ((open_part_le Z st px h.1).trans (eqd.trans ((open_part_le Z st qy h.1).symm.trans
          ((lo.1.2 _ _).trans ((and_iff_right hy).trans (and_iff_right hd))).symm))))
  exact eq ▸ xt

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
