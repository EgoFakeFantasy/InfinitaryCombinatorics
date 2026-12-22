import Formalizations.UniversalNull.SaturatedSquare
import Formalizations.UniversalNull.LegPaths

/-! Transport a quotient projection to the image of its section using the two inherited orders. -/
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
    (pr : Projection_d pairs C S D V f) (sec : Section_d pairs C S D V f I)
    (alg : Cba_d pairs A S z) (old : Old_d pairs A S z Q)
    (lo : PositiveCarrier_d pairs Q S z Y N a) (hi : PositiveCarrier_d pairs A S z C T c)
    (pg : CutAdjoint_d pairs C T Y N g)
    (range : ∀ y, M.mem y Y ↔ ∃ i, ent i y I)

include Z in
theoremₛ onto_dense (od : Cond_order_d M Y N Y) (fi : fn I D Y)
    (surj : ∀ y, M.mem y Y → ∃ i, ent i y I)
    (ord : ∀ i j x y, ent i x I → ent j y I → (ent i j V ↔ ent x y N)) :
    Dmap_d D V D Y N Y I := by
  refine dmap_of_order_l od (fun _ h _ => (fi.2.2 _ h).imp fun _ v => v.2) ?_ fi.1.2 (fun _ _ _ _ ix jy => (ord _ _ _ _ ix jy).symm) ?_
  · intro i x ix
    have a := fi.input_mem_of_pairMember ix
    have b := fi.output_mem_of_pairMember ix
    exact ⟨⟨a,proper Z a⟩,b,proper Z b⟩
  intro y hy _
  obtain_dep ⟨i,iy⟩ := surj _ hy
  exact ⟨i,y,iy,od.refl _ hy⟩

include sec lo range in
theoremₛ image_section_order (ix : ent i x I) (jy : ent j y I) :
    ent i j V ↔ ent x y N := by
  have hx := (range _).mpr ⟨i,ix⟩
  have hy := (range _).mpr ⟨j,jy⟩
  exact (sec.2.2 _ _ _ _ (sec.2.1 _ _ ix) jy).symm.trans
    ((lo.1.2 _ _).trans ((and_iff_right hx).trans (and_iff_right hy))).symm

include sec alg old lo range in
theoremₛ image_section_map (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V) :
    fn I D Y ∧ Dmap_d D V D Y N Y I ∧ ent b a I := by
  have fi : fn I D Y := by
    refine ⟨sec.1.1,sec.1.2.1,?_⟩
    intro i hi
    obtain_dep ⟨y,_,iy⟩ := sec.1.2.2 _ hi
    exact ⟨y,(range _).mpr ⟨i,iy⟩,iy⟩
  have oy := part_order Z alg old.1 lo.1
  refine ⟨fi,onto_dense Z oy fi (fun _ => (range _).mp)
    (fun _ _ _ _ => image_section_order Z sec lo range),?_⟩
  obtain_dep ⟨x,hx,bx⟩ := fi.2.2 _ hb
  obtain_dep ⟨i,ia⟩ := (range _).mp lo.2.2.1
  have ax := (image_section_order Z sec lo range ia bx).mp (top _ (fi.input_mem_of_pairMember ia))
  have eq := (closed_algebra Z alg old).order.antisymm _ _
    ((lo.1.1 _).mp hx).1 ((lo.1.1 _).mp lo.2.2.1).1
    ((lo.1.2 _ _).mp (lo.2.2.2 _ hx)).2.2 ((lo.1.2 _ _).mp ax).2.2
  exact eq ▸ bx

include pr sec alg old lo hi pg range in
theoremₛ image_projection (px : ent p i f) (py : ent p y g) : ent i y I := by
  have hp := pg.1.1.input_mem_of_pairMember py
  have test d (hd : M.mem d Y) : ent p d S ↔ ent y d N :=
    ((hi.1.2 _ _).trans ((and_iff_right hp).trans (and_iff_right
      ((hi.1.1 _).mpr ⟨old.1 _ ((lo.1.1 _).mp hd).1,((lo.1.1 _).mp hd).2⟩)))).symm.trans
        (cut_below Z pg py hd)
  obtain_dep ⟨x,_,ix⟩ := sec.1.2.2 _ (pr.1.output_mem_of_pairMember px)
  have eq : x = y := by
    refine cut_equal Z lo (closed_algebra Z alg old) ((range _).mpr ⟨i,ix⟩)
      (pg.1.1.output_mem_of_pairMember py) ?_
    intro d hd
    obtain_dep ⟨k,kd⟩ := (range _).mp hd
    exact (image_section_order Z sec lo range ix kd).symm.trans
      ((sec.2.2 _ _ _ _ px kd).symm.trans (test _ hd))
  exact eq ▸ ix

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
