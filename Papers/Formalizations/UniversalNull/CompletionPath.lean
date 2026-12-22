import Formalizations.UniversalNull.CompletionFace
import Formalizations.UniversalNull.PositiveColumn

/-! A commuting raw square gives the required path on the actual column of the completed forcing. -/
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
variable {Φ Ψ : M.Domain}
variable (hb : M.mem b D) (top : ∀ i, M.mem i D → ent i b V)
    (face : LimitFace_d pairs B W t H O k D V C S f L I)
    (tb : ent t b L) (sq : StateSquare_d M w B W t H O k D V b C S f L I)
variable {B₀ R₀ l₀ : M.Domain}
variable (base : Cba_d pairs K R₀ o) (left : Old_d pairs K R₀ o B₀)
    (src : OrderPair_d pairs R₀ o B₀ K B W t H O u k)
    (alg : Cba_d pairs A R z) (ro : Regular_d M C S A R z)
    (col : ColumnMap_d pairs K R₀ o A R z l₀ E)
    (hom : Cbh_d pairs K R₀ o A R z E)
    (right : ProjectSection_d pairs C S H O l₀ I)
    (lift : ∀ i d x, ent i d L → ent d x J → ent i x I)

include sec st fg comp base src col right lift in
theoremₛ traced_column (fl : fn L B D) (px : ent p x E) (hp : M.mem p B) :
    M.mem x Y ∧ ∀ i, ent p i L → ent i x G := by
  obtain_dep ⟨i,hi,pi⟩ := fl.2.2 _ hp
  obtain_dep ⟨q,_,iq⟩ := sec.1.2.2 i hi
  obtain_dep ⟨y,_,qy⟩ := st.2.2.2.1.2.2 _ (sec.1.output_mem_of_pairMember iq)
  have ry := st.2.2.2.2 _ _ qy
  have rx := principal_leg Z st right.1 right.2 base src.2.1.1 col (lift _ _ _ pi iq) px
  obtain rfl := ry.unique_l zf rx
  have iy := (comp _ _).mpr ⟨q,iq,qy⟩
  exact ⟨fg.output_mem_of_pairMember iy,fun _ pj => fl.1.2 _ _ _ pi pj ▸ iy⟩

include hw od oc pr sec img old hb top face tb sq base left src alg ro col hom right lift in
theoremₛ completion_path (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    PathMap_d pairs w R₀ o B₀ K R z Q A E := by
  intro D' V' b' C' S' c' f' Y N a U T c g one dst
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    order_pair_unique Z base left (whole_old Z K R₀ o) src one
  obtain_dep ⟨F,st,dm⟩ := completion_points Z oc ro alg dst.2.1.1
  obtain_dep ⟨G,fg,co⟩ := saturated_points Z od oc pr sec st img dst.1
  obtain_dep ⟨_,_,sl⟩ := face.2.2.2.2.2.1
  have tr {p x} (px : ent p x E) (hp : M.mem p B) :=
    traced_column Z sec st fg co base src col right lift sl.1 px hp
  have keep x y (xy : ent x y E) (hx : M.mem x B₀) : M.mem y Q := by
    by_cases eq : x = o
    · subst x
      obtain rfl := hom.function.1.2 _ _ _ xy hom.zero
      exact (closed_algebra Z alg old).bot_mem
    exact ((dst.1.1.1 _).mp (tr xy ((src.1.1.1 _).mpr ⟨hx,eq⟩)).1).1
  obtain_dep ⟨p,Φ,small,l⟩ := closed_section Z base alg left old hom col.1.2 keep src.1.1 dst.1.1
  obtain_dep ⟨q,Ψ,big,r⟩ := closed_section Z base alg (whole_old Z K R₀ o) (whole_old Z A R z)
    hom col.1.2 (fun _ _ xy _ => hom.function.output_mem_of_pairMember xy) src.2.1.1 dst.2.1.1
  have bot := compose_on_points Z sl.1 fg small.2.1 (by
    intro x i y xi iy
    have hx := sl.1.input_mem_of_pairMember xi
    obtain_dep ⟨d,_,xd⟩ := hom.function.2.2 _ (left.1 _ ((src.1.1.1 _).mp hx).1)
    exact (l _ _).mpr ⟨hx,fg.1.2 _ _ _ ((tr xd hx).2 _ xi) iy ▸ xd⟩)
  have up := compose_on_points Z right.2.1 st.2.2.2.1 big.2.1 (by
    intro x i y xi iy
    have hx := right.2.1.input_mem_of_pairMember xi
    obtain_dep ⟨d,_,xd⟩ := hom.function.2.2 _ ((src.2.1.1.1 _).mp hx).1
    have rd := principal_leg Z st right.1 right.2 base src.2.1.1 col xi xd
    exact (r _ _).mpr ⟨hx,rd.unique_l zf (st.2.2.2.2 _ _ iy) ▸ xd⟩)
  exact ⟨Φ,Ψ,l,r,completion_face Z hw od oc pr sec st dm img old dst.1 dst.2.2 fg co hb top
    face tb sq small big bot up enum onto⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
