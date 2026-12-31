import Formalizations.UniversalNull.DenseMeets
import Formalizations.UniversalNull.CompleteProjection
import Formalizations.UniversalNull.ChargedProjection

/-! Pass generic truth from the old common algebra to every element of the new one via the dense rectangular tests. -/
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
variable {Φ Ψ Λ Θ u₂ J₀ : M.Domain}
variable (left : Projection_d pairs C S P W f) (side : Projection_d pairs Q N P W k)
    (pa : Projection_d pairs E F C S α) (pb : Projection_d pairs E F Q N β)
    (sa : Section_d pairs E F C S α Φ) (sb : Section_d pairs E F Q N β G)
    (alg : BooleanZF.Cba_d pairs A R z) (part : PositivePart_d M A R z C S)
    (big : BooleanZF.Cba_d pairs B H o) (pos : PositivePart_d M B H o E F)
    (inc : Inclusion_d pairs A R z B H o h)
    (onpos : ∀ x y, M.mem x C → ent x y h → ent x y Φ)
variable (op : Cond_order_d M P W P) (od : Cond_order_d M D V D)
    (ox : Cond_order_d M X T X) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (hc : M.mem c X) (high : ∀ p, M.mem p X → ent p c T)
    (sec : Section_d pairs C S P W f I)
    (right : Projection_d pairs D V P W g) (sct : Section_d pairs D V P W g K)
    (pj : Projection_d pairs X T D V j) (sj : Section_d pairs X T D V j L)
    (pl : Projection_d pairs X T Q N l)
    (low : Tiles_d M P W S N f k α β) (up : Tiles_d M P W V N g k j l)
    (nt : NamedCharge_d M w D V b A R z t) (truth : TruthOn_d M D V b I K t)
    (tv : Nmap_d M L t v) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
variable (nu : NamedCharge_d M w X T c B H o u)
    (agree : NamedAgreement_d M X T c v h u) (read : SideGuide_d M l G J)
    (guide : Guide_d M X T B H o J) (carry : NamedCarry_d pairs X T c B H J u)
    (oq : Cond_order_d M Q N Q)
variable {R₂ z₂ : M.Domain}
    (fixed : BooleanZF.Cba_d pairs A₂ R₂ z₂) (fixpos : PositivePart_d M A₂ R₂ z₂ Y O)
    (src : Projection_d pairs E F Y O μ) (srcSec : Section_d pairs E F Y O μ σ)
    (dst : Projection_d pairs X T Y O ν) (dstSec : Section_d pairs X T Y O ν τ)
variable (sl : Section_d pairs X T Q N l Λ)
    (dense : DenseMeets_d pairs A₂ R₂ Y O δ ρ)
    (route₁ : OnPrincipals_d M δ Φ I σ) (route₂ : OnPrincipals_d M δ L K τ)
    (side₁ : Composite_d M ρ σ G) (side₂ : Composite_d M ρ τ Λ)
    (dom : ∀ x y, ent x y δ → M.mem x P ∧ M.mem y Y)
    (aux : ∀ q d, ent q d ρ → M.mem q Q ∧ M.mem d Y)

include hw left pa sa sb alg part big pos inc onpos op od ox hb top hc high sec right sct pj sj pl nt
    truth tv onto nu agree read guide carry fixed fixpos src srcSec dst dstSec sl dense
    route₁ route₂ side₁ side₂ dom aux in
theoremₛ product_truth : TruthOn_d M X T c σ τ u := by
  apply dense_truth Z ox hc high enum onto nu fixed fixpos src srcSec dst dstSec
  intro a ha
  obtain_dep ⟨i,q,y,d,m,iy,qd,meet,hm,ma⟩ := dense _ ha
  obtain ⟨hi,hy⟩ := dom _ _ iy
  obtain ⟨_,hd⟩ := aux _ _ qd
  obtain_dep ⟨x,hx,ix⟩ := sec.1.2.2 _ hi
  obtain_dep ⟨t',ht,it⟩ := sct.1.2.2 _ hi
  obtain_dep ⟨z',_,xz⟩ := sa.1.2.2 _ hx
  obtain_dep ⟨v',_,tv'⟩ := sj.1.2.2 _ ht
  obtain_dep ⟨w',_,dw⟩ := srcSec.1.2.2 _ hd
  obtain_dep ⟨n,_,dn⟩ := dstSec.1.2.2 _ hd
  obtain ⟨my,md⟩ := BooleanZF.meet_bounds_d pairs fixed.order meet
  refine ⟨m,hm,ma,?_⟩
  intro p pm b hbe hit c' mc
  have hp := dst.1.input_mem_of_pairMember pm
  obtain_dep ⟨s,_,ps⟩ := pj.1.2.2 _ hp
  obtain_dep ⟨r,_,pr⟩ := pl.1.2.2 _ hp
  have st := (sj.2.2 _ _ _ _ ps tv').mp ((dstSec.2.2 _ _ _ _ pm (route₂ _ _ _ _ it iy tv')).mpr
    ((fixpos.2 _ _).mpr ⟨hm,hy,my⟩))
  have rq := (sl.2.2 _ _ _ _ pr ((side₂ _ _).mpr ⟨d,qd,dn⟩)).mp ((dstSec.2.2 _ _ _ _ pm dn).mpr
    ((fixpos.2 _ _).mpr ⟨hm,hd,md⟩))
  obtain_dep ⟨b',hb',bb,bw,good⟩ := cut_to_side Z sb big pos ox hc high pl enum onto nu read guide carry
    pr rq ((side₁ _ _).mpr ⟨d,qd,dw⟩) hbe hit
  obtain_dep ⟨e,eb,ez⟩ := charged_compatible Z hw left pa sa alg part big pos inc onpos op od
    ox hb top hc high sec right sct pj sj nt truth tv enum onto nu agree ps hb' good ix it st xz
  have oe := part_order Z big (fun _ h => h) pos
  obtain_dep ⟨j',hj,ej⟩ := src.1.2.2 _ eb.1
  have jy := (srcSec.2.2 _ _ _ _ ej (route₁ _ _ _ _ ix iy xz)).mp ez
  have jd := (srcSec.2.2 _ _ _ _ ej dw).mp (oe.trans _ _ _ eb.1 hb'
    (srcSec.1.output_mem_of_pairMember dw) eb.2.2 bw)
  have jm := (meet.2 _ ((fixpos.1 _).mp hj).1).mpr
    ⟨((fixpos.2 _ _).mp jy).2.2,((fixpos.2 _ _).mp jd).2.2⟩
  exact ⟨e,⟨eb.1,eb.2.1,oe.trans _ _ _ eb.1 hb' hbe eb.2.2 bb⟩,
    (srcSec.2.2 _ _ _ _ ej mc).mpr ((fixpos.2 _ _).mpr ⟨hj,hm,jm⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
