import Formalizations.UniversalNull.CohenSlice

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
variable (pr : Ordinary_d pairs D V F J C S)
    (O : Cond_order_d M C S C)
    (pf : Projection_d pairs C S D V f) (pg : Projection_d pairs C S F J g)
    (co : Coords_d M C f g) (big : Regular_d M C S A R z)
    (alg : BooleanZF.Cba_d pairs A R z) (left : Image_d M A f B) (right : Image_d M A g U)
local_alias "openAt" => fun X => (big.1 X).mp
local_alias "leAt" => big.2.2
local_alias "bounds" => BooleanZF.meet_bounds_d pairs alg.order
local_alias "step" => alg.order.trans
local_alias "meet" => BooleanZF.Meet_d pairs A R
variable (rect : Birth.Product_d pairs A R z B U)
variable (oF : Cond_order_d M F J F)
    (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p)
    (ext : ∀ p q, ent p q J ↔ M.mem p F ∧ M.mem q F ∧ M.MemberSubset q p)

include pg big alg left right rect oF in
theoremₛ slice_exists (ha : M.mem a B) (na : a ≠ z) (hp : M.mem p F) :
    ∃ x, M.mem x A ∧ x ≠ z ∧ Slice_d pairs C S g J A R U a p x := by
  obtain_dep ⟨c,hc,cp⟩ := pg.2.1 p hp
  obtain_dep ⟨u,hu,cu,refineU⟩ := cylinder_cone Z oF pg big right cp
  have nz : u ≠ z := fun eq => big.2.1 c (eq ▸ cu)
  obtain_dep ⟨x,cut⟩ := alg.meet a u ((left a).mp ha).1 ((right u).mp hu).1
  exact ⟨x,cut.1,rect.1 a ha u hu na nz x cut,u,hu,⟨⟨c,cu,cp⟩,refineU⟩,cut⟩

include pg big alg left right rect oF in
theoremₛ slice_dense (ha : M.mem a A) (na : a ≠ z) :
    ∃ b, M.mem b B ∧ b ≠ z ∧ ∃ p, M.mem p F ∧
      ∃ x, M.mem x A ∧ x ≠ z ∧ Slice_d pairs C S g J A R U b p x ∧ ent x a R := by
  obtain_dep ⟨b,hb,v,hv,t,cut,nt,ta⟩ := rect.2 a ha na
  have ba := ((left b).mp hb).1
  have va := ((right v).mp hv).1
  obtain_dep ⟨c,ct⟩ := nonempty_open Z big nt
  obtain_dep ⟨cb,cv⟩ := (ropen_meet_values_l zf big.1 big.2.2 alg.toBoolean_d ba va cut c).mp ct
  have nb : b ≠ z := fun eq => big.2.1 c (eq ▸ cb)
  obtain_dep ⟨p,hp,cp⟩ := pg.1.2.2 c (((openAt) v va).1 c cv).1
  obtain_dep ⟨x,xa,nx,sx⟩ := slice_exists Z pg big alg left right rect oF hb nb hp
  refine ⟨b,hb,nb,p,hp,x,xa,nx,sx,?_⟩
  obtain_dep ⟨u,hu,cone,xu⟩ := sx
  have uv := cone_below Z pg big right hu hv cone cv cp
  obtain_dep ⟨xb,ux⟩ := (bounds) xu
  exact (step) x t a xa cut.1 ha ((cut.2 x xa).mpr
    ⟨xb,(step) x u v xa ((right u).mp hu).1 va ux uv⟩) ta

include pg big alg left right rect oF in
theoremₛ slice_refine (ha : M.mem a B) (hb : M.mem b B) (nb : b ≠ z)
    (ba : ent b a R) (hq : M.mem q F) (qp : ent q p J)
    (sx : Slice_d pairs C S g J A R U a p x) :
    ∃ y, M.mem y A ∧ y ≠ z ∧ Slice_d pairs C S g J A R U b q y ∧ ent y x R := by
  obtain_dep ⟨y,ya,ny,sy⟩ := slice_exists Z pg big alg left right rect oF hb nb hq
  refine ⟨y,ya,ny,sy,?_⟩
  obtain_dep ⟨u,hu,⟨⟨c,cu,cp⟩,_⟩,mx⟩ := sx
  obtain_dep ⟨v,hv,cone,my⟩ := sy
  obtain_dep ⟨r,rv,rq⟩ := cone.1
  have ru := image_down Z pg big right hu cu cp rq qp
  have vu := cone_below Z pg big right hv hu cone ru rq
  obtain_dep ⟨yb,yv⟩ := (bounds) my
  exact (mx.2 y ya).mpr ⟨(step) y b a ya ((left b).mp hb).1 ((left a).mp ha).1 yb ba,
    (step) y v u ya ((right v).mp hv).1 ((right u).mp hu).1 yv vu⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
