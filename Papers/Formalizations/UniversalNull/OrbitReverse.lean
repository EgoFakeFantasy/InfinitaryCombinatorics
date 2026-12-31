import Formalizations.UniversalNull.OrbitGrid
import Formalizations.UniversalNull.FlattenProjection
import Formalizations.UniversalNull.FaRestriction
import Formalizations.UniversalNull.FaGrid

/-! For the reverse projection, use the self-product over the fixed base, take the common product over the first copy, and then flatten. -/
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
open Support
variable (alg : BooleanZF.Cba_d pairs B W z) (act : Action_d pairs B W G A)
    (part : PositivePart_d M B W z C S) (fixedPart : PositivePart_d M A W z D V)
    (pr : Projection_d pairs C S D V f)
    (read : ∀ p i, ent p i f ↔ M.mem p C ∧ Ceiling_d M W A p i)
    {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
local_alias "baseGen" => projected M D V f Ξ
local_alias "alive" => Accepted M f baseGen
variable (fnG : fn N w G) (ontoG : ∀ g, M.mem g G → ∃ n, M.mem n w ∧ ent n g N)
variable (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    (hc : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
    (pg : Projection_d pairs U T C S l) (comp : Composite_d M l f g)
    (hb : M.mem b C) (top : ∀ x, M.mem x C → ent x b S)
    (paid : Fa_d pairs w C S b U T l)
    (flat : Grid_d M U T C S g f X R)
    (ph : Projection_d pairs X R C S h)
    (snd : ∀ x p, ent x p h ↔ M.mem x X ∧ ∃ u, KPair_d M x u p)

include pr hb top in
theoremₛ diagonal_top (mid : Grid_d M C S C S f f Y J) :
    ∃ d, M.mem d Y ∧ ∀ y, M.mem y Y → ent y d J := by
  obtain_dep ⟨i,_,bi⟩ := pr.1.2.2 _ hb
  obtain_dep ⟨d,bb⟩ := (pairs).total b b
  have hd := (mid.1 _).mpr ⟨b,hb,b,hb,bb,i,bi,bi⟩
  refine ⟨d,hd,?_⟩
  intro y hy
  obtain_dep ⟨p,hp,q,hq,pq,_⟩ := (mid.1 _).mp hy
  exact (mid.2 _ _).mpr ⟨hy,hd,(coord pq bb).mpr ⟨top _ hp,top _ hq⟩⟩

include hw alg act part fixedPart pr read fnG ontoG ou right pg comp hb top paid flat ph snd in
theoremₛ orbit_reverse (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Fa_d pairs w C S b X R h := by
  have oc := part_order Z alg (fun _ h => h) part
  obtain_dep ⟨Y,J,mid⟩ := make_grid Z C S C S f f
  have oy := Insertion.order Z mid oc oc
  obtain_dep ⟨d,hd,ceil⟩ := diagonal_top Z pr hb top mid
  obtain_dep ⟨i,pi,fst⟩ := Insertion.first Z pr pr mid
  obtain_dep ⟨j,pj,second⟩ := Insertion.second Z pr pr mid
  obtainₛ id,fi,law := ⟪p ∈ C ↦ q ∈ C | p = q⟫ using pairs
  have pid : Projection_d pairs C S C S id := by
    refine ⟨fi,fun p hp => ⟨p,hp,(law _ _).mpr ⟨hp,rfl⟩⟩,?_,?_⟩
    · intro p q x y px qy pq
      obtain rfl := ((law _ _).mp px).2
      obtain rfl := ((law _ _).mp qy).2
      exact pq
    intro p x px u hu ux
    obtain rfl := ((law _ _).mp px).2
    exact ⟨u,hu,ux,(law _ _).mpr ⟨hu,rfl⟩⟩
  have idcomp : Composite_d M id f f := by
    intro p x
    constructor
    · exact fun px => ⟨p,(law _ _).mpr ⟨pr.1.input_mem_of_pairMember px,rfl⟩,px⟩
    rintro ⟨q,pq,qx⟩
    exact ((law _ _).mp pq).2.symm ▸ qx
  have firstPrice := orbit_grid Z hw alg act part fixedPart pr read fnG ontoG oc pr hb top
    pid idcomp mid pj second enum onto
  obtain_dep ⟨O,K,nested⟩ := make_grid Z U T Y J l i
  have oo := Insertion.order Z nested ou oy
  obtain_dep ⟨k,pk,inner⟩ := Insertion.second Z pg pi nested
  have secondPrice := fa_grid Z hw oc ou pg hb top enum onto paid oy pi hd ceil nested pk inner
  obtain_dep ⟨m,pm,km,price⟩ := fa_compose Z hw oc oy pj hb top enum onto oo pk hd ceil
    firstPrice secondPrice
  obtain_dep ⟨a,iso⟩ := rebracket Z pg comp fst mid flat nested
  obtain_dep ⟨q,pq,qm⟩ := flatten_projection Z iso snd inner second pk km
  exact fa_shrink Z oc (Insertion.order Z flat ou oc) ph hb top enum onto oo pq pm qm price

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
