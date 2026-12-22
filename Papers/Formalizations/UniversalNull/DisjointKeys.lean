import Formalizations.UniversalNull.LabelAction
import Formalizations.UniversalNull.FocusedMoves

/-! The subgroup supported on one key preserves every key fibre and commutes with the other one-key subgroups. -/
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

variable (grp : AutGroup_d M X R F)
include cart grp in
theoremₛ local_labels (i : M.Domain) :
    ∃ H, AutGroup_d M X R H ∧ ∀ f, M.mem f H ↔ M.mem f F ∧ LocalOnly_d M w P i f := by
  obtainₛ H,cut := ⟪f ∈ F | localOnly_sat_l(w,P,i,f)⟫
  refine ⟨H,⟨fun f hf => grp.1 f ((cut _).mp hf).1,?_,?_,?_⟩,cut⟩
  · obtain_dep ⟨e,he,id⟩ := grp.2.1
    refine ⟨e,(cut _).mpr ⟨he,?_⟩,id⟩
    intro k hk _ x hx
    obtain_dep ⟨r,rx⟩ := (pairs).total k x
    exact (point_entry Z rx rx).mpr (id r ((cart _).mpr ⟨k,hk,x,hx,rx⟩))
  · intro f hf
    obtain ⟨mem,loc⟩ := (cut _).mp hf
    obtain_dep ⟨g,hg,rev⟩ := grp.2.2.1 _ mem
    refine ⟨g,(cut _).mpr ⟨hg,?_⟩,rev⟩
    intro k hk ne x hx
    obtain_dep ⟨r,rx⟩ := (pairs).total k x
    exact (point_entry Z rx rx).mpr ((rev _ _).mpr ((point_entry Z rx rx).mp (loc k hk ne x hx)))
  intro f hf g hg
  obtain ⟨mf,lf⟩ := (cut _).mp hf
  obtain ⟨mg,lg⟩ := (cut _).mp hg
  obtain_dep ⟨h,hh,comp⟩ := grp.2.2.2 _ mf _ mg
  refine ⟨h,(cut _).mpr ⟨hh,?_⟩,comp⟩
  intro k hk ne x hx
  exact (point_composite Z cart (aut_bij_l Z.1 (KP.exists_pair kp) (grp.1 _ mf)).1.1
    comp k x k x).mpr ⟨k,x,lf k hk ne x hx,lg k hk ne x hx⟩

include cart in
theoremₛ local_fibre (fp : Pieces_d pairs w P X n f) (lf : LocalOnly_d M w P i f)
    (xy : Point_d M f k x l y) : k = l := by
  obtain ⟨hk,hx,hl,hy⟩ := point_domain Z cart fp xy
  by_cases h : k = i
  · apply Classical.byContradiction
    intro ne
    obtain_dep ⟨g,gp,rev⟩ := reverse_pieces Z fp
    exact ne (Prefix.point_unique Z gp ((rev _ _ _ _).mpr xy)
      ((rev _ _ _ _).mpr (lf l hl (fun eq => ne (h.trans eq.symm)) y hy))).1
  exact (Prefix.point_unique Z fp (lf k hk h x hx) xy).1

include cart in
theoremₛ swap_disjoint (fp : Pieces_d pairs w P X n f) (gp : Pieces_d pairs w P X m g)
    (ne : i ≠ j) (lf : LocalOnly_d M w P i f) (lg : LocalOnly_d M w P j g)
    (xy : ent x y f) (yu : ent y u g) : ∃ v, ent x v g ∧ ent v u f := by
  obtain_dep ⟨k,hk,a,ha,xa⟩ := (cart _).mp (fp.1.1.1.input_mem_of_pairMember xy)
  obtain_dep ⟨l,hl,b,hb,yb⟩ := (cart _).mp (fp.1.1.1.output_mem_of_pairMember xy)
  obtain_dep ⟨t,ht,c,hc,uc⟩ := (cart _).mp (gp.1.1.1.output_mem_of_pairMember yu)
  have kl := local_fibre Z cart fp lf ((point_entry Z xa yb).mpr xy)
  have lt := local_fibre Z cart gp lg ((point_entry Z yb uc).mpr yu)
  subst t
  subst l
  by_cases eq : k = i
  · have kj : k ≠ j := fun h => ne (eq.symm.trans h)
    have xx := (point_entry Z xa xa).mp (lg _ hk kj _ ha)
    have yy := (point_entry Z yb yb).mp (lg _ hl kj _ hb)
    exact ⟨x,xx,gp.1.1.1.1.2 _ _ _ yy yu ▸ xy⟩
  have xx := (point_entry Z xa xa).mp (lf _ hk eq _ ha)
  have uu := (point_entry Z uc uc).mp (lf _ ht eq _ hc)
  exact ⟨u,(fp.1.1.1.1.2 _ _ _ xy xx) ▸ yu,uu⟩

include cart fam in
theoremₛ disjoint_composite (hf : M.mem f F) (hg : M.mem g F) (ne : i ≠ j)
    (lf : LocalOnly_d M w P i f) (lg : LocalOnly_d M w P j g)
    (comp : Composite_d M f g h) : Composite_d M g f h := by
  obtain_dep ⟨n,_,fp⟩ := (fam f).mp hf
  obtain_dep ⟨m,_,gp⟩ := (fam g).mp hg
  intro x u
  exact (comp _ _).trans ⟨fun ⟨_,xy,yu⟩ => swap_disjoint Z cart fp gp ne lf lg xy yu,
    fun ⟨_,xy,yu⟩ => swap_disjoint Z cart gp fp ne.symm lg lf xy yu⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
