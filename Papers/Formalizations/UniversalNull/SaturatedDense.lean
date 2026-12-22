import Formalizations.UniversalNull.SaturatedCut
import Formalizations.UniversalNull.FlatColumns

/-! Principal conditions in a section are dense in the saturated subalgebra and carry its unit. -/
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

include pr sec st dm img old lo pg fg comp in
theoremₛ saturated_dense :
    Dmap_d D V D Y N Y G := by
  have sub t (ht : M.mem t Y) : M.mem t U := by
    obtain ⟨h,n⟩ := (lo.1.1 _).mp ht
    exact (st.2.2.1.1 _).mpr ⟨old.1 _ h,n⟩
  have same x y (hx : M.mem x Y) (hy : M.mem y Y) : ent x y T ↔ ent x y N :=
    ((st.2.2.1.2 _ _).trans ((and_iff_right (sub _ hx)).trans (and_iff_right (sub _ hy)))).trans
      ((lo.1.2 _ _).trans ((and_iff_right hx).trans (and_iff_right hy))).symm
  refine ⟨fun i hi _ => (fg.2.2 _ hi).imp fun _ h => h.2,?_,fg.1.2,?_,?_,?_⟩
  · intro i x ix
    have hi := fg.input_mem_of_pairMember ix
    have hx := fg.output_mem_of_pairMember ix
    exact ⟨⟨hi,proper Z hi⟩,hx,proper Z hx⟩
  · intro i j x y ix jy ij
    obtain_dep ⟨p,ip,px⟩ := (comp _ _).mp ix
    obtain_dep ⟨q,jq,qy⟩ := (comp _ _).mp jy
    exact (same _ _ (fg.output_mem_of_pairMember ix) (fg.output_mem_of_pairMember jy)).mp
      (dm.mono _ _ _ _ px qy ((sec.2.2 _ _ _ _ (sec.2.1 _ _ ip) jq).mpr ij))
  · rintro i j x y ix jy ⟨t,⟨ht,_,tx⟩,ty⟩
    obtain_dep ⟨p,ip,px⟩ := (comp _ _).mp ix
    obtain_dep ⟨q,jq,qy⟩ := (comp _ _).mp jy
    obtain_dep ⟨r,rp,rq⟩ := dm.compat _ _ _ _ px qy
      ⟨t,⟨sub _ ht,proper Z (sub _ ht),(same _ _ ht (fg.output_mem_of_pairMember ix)).mpr tx⟩,
        (same _ _ ht (fg.output_mem_of_pairMember jy)).mpr ty⟩
    obtain_dep ⟨s,hs,rs⟩ := pr.1.2.2 _ rp.1
    exact ⟨s,⟨hs,proper Z hs,(sec.2.2 _ _ _ _ rs ip).mp rp.2.2⟩,(sec.2.2 _ _ _ _ rs jq).mp rq⟩
  intro t ht _
  obtain_dep ⟨p,x,px,xt⟩ := dm.dense _ (sub _ ht) (proper Z (sub _ ht))
  obtain_dep ⟨i,hi,pi⟩ := pr.1.2.2 _ (dm.domain _ _ px).1.1
  obtain_dep ⟨y,_,iy⟩ := fg.2.2 _ hi
  have xy := saturated_projection Z sec st img old lo pg fg comp pi px iy
  exact ⟨i,y,iy,(cut_below Z pg xy ht).mp xt⟩

include st old lo fg comp pr sec in
theoremₛ saturated_unit (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V) : ent b a G := by
  obtain_dep ⟨y,hy,by'⟩ := fg.2.2 _ hb
  obtain_dep ⟨p,bp,py⟩ := (comp _ _).mp by'
  have ry := st.2.2.2.2 _ _ py
  have ha := lo.2.2.1
  have hi := section_high Z pr sec top bp
  have mem x (hx : M.mem x C) := ry.1.2.1 _ _ (sec.1.output_mem_of_pairMember bp)
    ⟨hx,proper Z hx,hi _ hx⟩ ry.2.1
  have sub : M.MemberSubset a y := fun _ h =>
    mem _ ((((st.1.1 _).mp (old.1 _ ((lo.1.1 _).mp ha).1)).1 _ h).1)
  have eq := (closed_algebra Z st.2.1 old).order.antisymm _ _
    ((lo.1.1 _).mp hy).1 ((lo.1.1 _).mp ha).1 ((lo.1.2 _ _).mp (lo.2.2.2 _ hy)).2.2
    ((st.1.2.2 _ _).mpr ⟨old.1 _ ((lo.1.1 _).mp ha).1,old.1 _ ((lo.1.1 _).mp hy).1,sub⟩)
  exact eq ▸ by'

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
