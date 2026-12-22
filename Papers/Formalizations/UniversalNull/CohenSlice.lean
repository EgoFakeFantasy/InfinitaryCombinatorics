import Formalizations.UniversalNull.CohenProduct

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

section
variable (M : Structure.{u})
set_predicate Cone_d / cone_m (C S g J p u) in M :=
  ⟪(∃ c ∈ u, entry_sat_l(c,p,g)) ∧ ∀ r ∈ u, ∃ t q,
    below_sat_l(C,S,C,t,r) ∧ entry_sat_l(t,q,g) ∧ entry_sat_l(q,p,J)⟫
end

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate Slice_d / slice_m (C S g J A R U a p x) in M using J₀ :=
  ⟪∃ u ∈ U, cone_sat_l(C,S,g,J,p,u) ∧ BooleanZF.meet_sat_d(A,R,a,u,x)⟫

include pg big right in
theoremₛ image_down (hu : M.mem u U) (cu : M.mem c u) (cp : ent c p g)
    (rq : ent r q g) (qp : ent q p J) : M.mem r u := by
  obtain_dep ⟨ua,sat⟩ := (right u).mp hu
  have op := (openAt) u ua
  obtain_dep ⟨t,ht,tc,tq⟩ := pg.2.2.2 c p cp q (pg.1.output_mem_of_pairMember rq) qp
  exact sat t r q tq rq (op.2.1 c t (op.1 c cu).1 ⟨ht,proper Z ht,tc⟩ cu)

include pg big right in
theoremₛ cone_below (hu : M.mem u U) (hv : M.mem v U)
    (cone : Cone_d M C S g J p u) (cv : M.mem c v) (cp : ent c p g) : ent u v R := by
  have ua := ((right u).mp hu).1
  have va := ((right v).mp hv).1
  have op := (openAt) u ua
  refine ((leAt) u v).mpr ⟨ua,va,?_⟩
  intro r ru
  obtain_dep ⟨hr,nr⟩ := op.1 r ru
  apply ((openAt) v va).2.2 r hr nr
  intro s sr
  obtain_dep ⟨t,q,ts,tq,qp⟩ := cone.2 s (op.2.1 r s hr sr ru)
  exact ⟨t,ts,image_down Z pg big right hv cv cp tq qp⟩

include pr co big alg left right in
theoremₛ slice_projection (ha : M.mem a B) (hb : M.mem b B)
    (sx : Slice_d pairs C S g J A R U a p x) (hp : M.mem p F)
    :
    ent x b R ↔ ent a b R := by
  obtain_dep ⟨u,hu,⟨⟨c,cu,cp⟩,_⟩,meetX⟩ := sx
  obtain_dep ⟨aa,sa⟩ := (left a).mp ha
  obtain_dep ⟨ba,sb⟩ := (left b).mp hb
  obtain_dep ⟨ua,su⟩ := (right u).mp hu
  have inter := ropen_meet_values_l zf big.1 big.2.2 alg.toBoolean_d aa ua meetX
  constructor
  · intro xb
    refine ((leAt) a b).mpr ⟨aa,ba,?_⟩
    intro r ra
    have hr := (((openAt) a aa).1 r ra).1
    obtain_dep ⟨i,hi,j,_,rij⟩ := (pr.1 r).mp hr
    obtain_dep ⟨t,tip⟩ := (pairs).total i p
    have ht := (pr.1 t).mpr ⟨i,hi,p,hp,tip⟩
    have tf := (co.1 t i).mpr ⟨ht,p,tip⟩
    have rf := (co.1 r i).mpr ⟨hr,j,rij⟩
    have tu := su c t p cp ((co.2 t p).mpr ⟨ht,i,tip⟩) cu
    have tx := (inter t).mpr ⟨sa r t i rf tf ra,tu⟩
    exact sb t r i tf rf ((((leAt) x b).mp xb).2.2 t tx)
  intro ab
  exact ((leAt) x b).mpr ⟨meetX.1,ba,fun t h => (((leAt) a b).mp ab).2.2 t ((inter t).mp h).1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
