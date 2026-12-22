import Formalizations.UniversalNull.Charge
import Formalizations.UniversalNull.OrderPrice
import YesMetaZFC.SetTheory.Boolean.Adjoint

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
variable (base : BooleanZF.Boolean_d pairs B T z)
    (dst : BooleanZF.Boolean_d pairs A R o) (hom : BooleanZF.Bh_d pairs B T z A R o L)
    (inj : ∀ x y v, ent x v L → ent y v L → x = y)

include base in
theoremₛ complement_join (hx : M.mem x B) (hy : M.mem y B) (ht : M.mem t B)
    (nx : BooleanZF.Imp_d pairs B T x z X) (ny : BooleanZF.Imp_d pairs B T y z Y)
    (nt : BooleanZF.Imp_d pairs B T t z U) :
    BooleanZF.Join_d pairs B T x y t ↔ BooleanZF.Meet_d pairs B T X Y U := by
  constructor
  · intro j
    refine ⟨nt.1,?_⟩
    intro v hv
    obtain_dep ⟨a,va⟩ := base.imp _ _ hv base.bot_mem
    obtain_dep ⟨d,ad⟩ := base.imp _ _ va.1 base.bot_mem
    obtain rfl := base.double_neg _ _ _ hv va ad
    exact (base.neg_order_l pairs va.1 ht ad nt).trans ((j.2 _ va.1).trans
      (and_congr (base.neg_order_l pairs va.1 hx ad nx).symm
        (base.neg_order_l pairs va.1 hy ad ny).symm))
  intro m
  refine ⟨ht,?_⟩
  intro v hv
  obtain_dep ⟨a,va⟩ := base.imp _ _ hv base.bot_mem
  exact (base.neg_order_l pairs hv ht va nt).symm.trans ((m.2 _ va.1).trans
    (and_congr (base.neg_order_l pairs hv hx va nx) (base.neg_order_l pairs hv hy va ny)))

include base dst hom in
theoremₛ bh_join (xa : ent x a L) (yb : ent y b L) (tc : ent t c L)
    (j : BooleanZF.Join_d pairs B T x y t) :
    BooleanZF.Join_d pairs A R a b c := by
  have hx := hom.function.input_mem_of_pairMember xa
  have hy := hom.function.input_mem_of_pairMember yb
  obtain_dep ⟨X,nx⟩ := base.imp _ _ hx base.bot_mem
  obtain_dep ⟨Y,ny⟩ := base.imp _ _ hy base.bot_mem
  obtain_dep ⟨U,nt⟩ := base.imp _ _ j.1 base.bot_mem
  obtain_dep ⟨i,_,xi⟩ := hom.function.2.2 _ nx.1
  obtain_dep ⟨k,_,yk⟩ := hom.function.2.2 _ ny.1
  obtain_dep ⟨v,_,uv⟩ := hom.function.2.2 _ nt.1
  have out {x y} (xy : ent x y L) := hom.function.output_mem_of_pairMember xy
  exact (complement_join Z dst (out xa) (out yb) (out tc)
    (hom.neg _ _ _ _ xa xi nx) (hom.neg _ _ _ _ yb yk ny)
    (hom.neg _ _ _ _ tc uv nt)).mpr (hom.meet _ _ _ _ _ _ xi yk uv
      ((complement_join Z base hx hy j.1 nx ny nt).mp j))

include base dst hom in
theoremₛ restrict_charge (pf : Charge_d pairs w A R o f) :
    ∃ g, Charge_d pairs w B T z g ∧ Composite_d M L f g := by
  obtain_dep ⟨P,pw,ff⟩ := pf.1
  obtainₛ g,fg,law := ⟪f ∘ L⟫ via hom.function, ff
  refine ⟨g,⟨⟨P,pw,fg⟩,?_,?_⟩,fun _ _ => (law _ _).trans
    ⟨And.right,fun ⟨a,xa,ar⟩ => ⟨hom.function.input_mem_of_pairMember xa,a,xa,ar⟩⟩⟩
  · intro x r xr
    obtain_dep ⟨hx,a,xa,ar⟩ := (law _ _).mp xr
    obtain ⟨hr,zero,one⟩ := pf.2.1 _ _ ar
    refine ⟨hr,fun eq => zero (hom.function.1.2 _ _ _ (eq ▸ xa) hom.zero),?_⟩
    intro top
    have nx : BooleanZF.Imp_d pairs B T z z x := ⟨hx,fun d hd =>
      ⟨fun _ _ m => (BooleanZF.meet_bounds_d pairs base.order m).2,fun _ => top _ hd⟩⟩
    have na := hom.neg _ _ _ _ hom.zero xa nx
    exact one fun d hd => (na.2 _ hd).mpr fun _ m => (BooleanZF.meet_bounds_d pairs dst.order m).2
  intro x y t r s u xr ys tu meet join
  obtain_dep ⟨_,a,xa,ar⟩ := (law _ _).mp xr
  obtain_dep ⟨_,b,yb,bs⟩ := (law _ _).mp ys
  obtain_dep ⟨_,c,tc,cu⟩ := (law _ _).mp tu
  exact pf.2.2 _ _ _ _ _ _ ar bs cu (hom.meet _ _ _ _ _ _ xa yb hom.zero meet)
    (bh_join Z base dst hom xa yb tc join)

include base dst hom inj in
theoremₛ restrict_price (pf : Probability_d pairs w A R o f) :
    ∃ g, Probability_d pairs w B T z g ∧ Composite_d M L f g := by
  obtain_dep ⟨g,ch,co⟩ := restrict_charge Z base dst hom (charge_of_price Z pf)
  refine ⟨g,⟨ch.1,?_,ch.2.2⟩,co⟩
  intro x r xr
  obtain ⟨hr,zero,one⟩ := ch.2.1 _ _ xr
  obtain ⟨a,xa,ar⟩ := (co _ _).mp xr
  exact ⟨hr,zero,one,fun ne => (pf.2.1 _ _ ar).2.2.2
    (fun eq => ne (inj _ _ _ (eq ▸ xa) hom.zero))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
