import Formalizations.UniversalNull.DisjointKeys
import Formalizations.UniversalNull.LabelAction

/-! The subgroup supported on a set of keys and fixing the image of a section pointwise. This works also for actions with a kernel. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}

variable (M : Structure.{u}) in
set_predicate SupportedKeys_d / supportedKeys_m (w P K f) in M :=
  ⟪∀ i ∈ w, ¬ i ∈ K → ∀ x ∈ P, Prefix.point_sat_l(f,i,x,i,x)⟫

variable (M : Structure.{u}) in
set_predicate FixesImage_d / fixesImage_m (Γ Δ f) in M :=
  ⟪∀ g, entry_sat_l(f,g,Γ) → ∀ a y, entry_sat_l(a,y,Δ) → entry_sat_l(y,y,g)⟫

variable {F₀ e : M.Domain} (grp : AutGroup_d M X R F₀) (rep : LabelAction_d pairs F₀ Y T G Γ)
include grp rep in
theoremₛ label_unit (he : M.mem e F₀) (id : ∀ r, M.mem r X → ent r r e)
    (eg : ent e g Γ) (hy : M.mem y Y) : ent y y g := by
  have ag := label_aut Z rep eg
  obtain_dep ⟨x,xy⟩ := ag.onto _ hy
  obtain_dep ⟨v,yv⟩ := ag.total _ hy
  have xv := rep.2.2.2 _ _ _ _ _ _ eg eg eg (compose_unit grp he id he) _ _ _ xy yv
  exact ag.functional _ _ _ xv xy ▸ yv

include cart grp rep in
theoremₛ section_stabilizer (K : M.Domain) (ff : fn Δ B I) (subI : M.MemberSubset I Y) :
    ∃ H, AutGroup_d M X R H ∧
      ∀ f, M.mem f H ↔ M.mem f F₀ ∧ SupportedKeys_d M w P K f ∧ FixesImage_d M Γ Δ f := by
  obtainₛ H,cut := ⟪f ∈ F₀ | supportedKeys_sat_l(w,P,K,f) ∧ fixesImage_sat_l(Γ,Δ,f)⟫
  obtain_dep ⟨e,he,id⟩ := grp.2.1
  have fixed h (eh : ent e h Γ) a y (ay : ent a y Δ) :=
    label_unit Z grp rep he id eh (subI _ (ff.output_mem_of_pairMember ay))
  refine ⟨H,⟨fun f hf => grp.1 _ ((cut _).mp hf).1,?_,?_,?_⟩,cut⟩
  · refine ⟨e,(cut _).mpr ⟨he,?_,fixed⟩,id⟩
    intro k hk _ x hx
    obtain_dep ⟨r,rx⟩ := (pairs).total k x
    exact (point_entry Z rx rx).mpr (id r ((cart _).mpr ⟨k,hk,x,hx,rx⟩))
  · intro f hf
    obtain ⟨mf,lf,af⟩ := (cut _).mp hf
    obtain_dep ⟨g,mg,rev⟩ := grp.2.2.1 _ mf
    refine ⟨g,(cut _).mpr ⟨mg,?_,?_⟩,rev⟩
    · intro k hk ne x hx
      obtain_dep ⟨r,rx⟩ := (pairs).total k x
      exact (point_entry Z rx rx).mpr ((rev _ _).mpr ((point_entry Z rx rx).mp (lf k hk ne x hx)))
    have fg : Composite_d M f g e := by
      intro x y
      constructor
      · intro xy
        have hx := ((grp.1 _ he).domain _ _ xy).1
        obtain_dep ⟨v,xv⟩ := (grp.1 _ mf).total _ hx
        exact ⟨v,xv,(grp.1 _ he).functional _ _ _ (id _ hx) xy ▸ (rev _ _).mpr xv⟩
      rintro ⟨v,xv,vy⟩
      exact (grp.1 _ mf).injective _ _ _ xv ((rev _ _).mp vy) ▸ id x ((grp.1 _ mf).domain _ _ xv).1
    intro β gb a y ay
    obtain_dep ⟨α,_,fa⟩ := rep.1.2.2 _ mf
    obtain_dep ⟨γ,_,ec⟩ := rep.1.2.2 _ he
    obtain_dep ⟨v,yv,vy⟩ := (label_composite Z rep fa gb ec fg _ _).mp (fixed _ ec _ _ ay)
    exact (label_aut Z rep fa).functional _ _ _ yv (af _ fa _ _ ay) ▸ vy
  intro f hf g hg
  obtain ⟨mf,lf,af⟩ := (cut _).mp hf
  obtain ⟨mg,lg,ag⟩ := (cut _).mp hg
  obtain_dep ⟨h,mh,comp⟩ := grp.2.2.2 _ mf _ mg
  refine ⟨h,(cut _).mpr ⟨mh,?_,?_⟩,comp⟩
  · intro k hk ne x hx
    exact (point_composite Z cart (aut_bij_l Z.1 (KP.exists_pair kp) (grp.1 _ mf)).1.1
      comp k x k x).mpr ⟨k,x,lf k hk ne x hx,lg k hk ne x hx⟩
  intro γ hc a y ay
  obtain_dep ⟨α,_,fa⟩ := rep.1.2.2 _ mf
  obtain_dep ⟨β,_,gb⟩ := rep.1.2.2 _ mg
  exact rep.2.2.2 _ _ _ _ _ _ fa gb hc comp _ _ _ (af _ fa _ _ ay) (ag _ gb _ _ ay)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
