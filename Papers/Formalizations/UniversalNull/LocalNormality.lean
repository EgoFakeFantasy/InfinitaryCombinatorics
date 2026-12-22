import Formalizations.UniversalNull.KeyBook
import Formalizations.UniversalNull.LabelAction

/-! A move preserving the key fibres normalizes each one-key subgroup. Its image therefore preserves the corresponding fixed algebra in both directions. -/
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
variable {F₀ B₀ R₀ I₀ J₀ Φ₀ Ψ₀ Γ₀ G₀ : M.Domain}
variable (grp : AutGroup_d M X R F₀) (sub : M.MemberSubset F₀ F)
    (rep : LabelAction_d pairs F₀ Y T G Γ) (alg : BooleanZF.Cba_d pairs Y T o)
open RandomInput
variable (hi : M.mem i w) (hn : M.mem n w) (fp : Pieces_d pairs w P X n f)
variable (fix : ∀ f, M.mem f F₀ → FixesKeys_d M f)
    (cut : ∀ f, M.mem f H ↔ M.mem f F₀ ∧ LocalOnly_d M w P j f)
    (res : ∀ f h, ent f h Γ₁ ↔ M.mem f H ∧ ent f h Γ)
    (small : LabelAction_d pairs H Y T G₁ Γ₁) (act : Action_d pairs Y T G₁ Q)

include cart grp fix cut in
theoremₛ conjugate_local (hf : M.mem f F₀) (hg : M.mem g H) :
    ∃ d h, M.mem d F₀ ∧ M.mem h H ∧ Composite_d M f g d ∧ Composite_d M h f d := by
  obtain ⟨mg,loc⟩ := (cut _).mp hg
  obtain_dep ⟨l,hl,inv⟩ := grp.2.2.1 _ hf
  obtain_dep ⟨d,hd,fg⟩ := grp.2.2.2 _ hf _ mg
  obtain_dep ⟨h,hh,dl⟩ := grp.2.2.2 _ hd _ hl
  refine ⟨d,h,hd,(cut _).mpr ⟨hh,?_⟩,fg,?_⟩
  · intro i hi ne x hx
    obtain_dep ⟨r,rx⟩ := (pairs).total i x
    obtain_dep ⟨s,rs⟩ := (grp.1 _ hf).total r ((cart r).mpr ⟨i,hi,x,hx,rx⟩)
    obtain_dep ⟨k,_,y,hy,sy⟩ := (cart s).mp ((grp.1 _ hf).domain _ _ rs).2
    have eq := fix f hf i x k y ((point_entry Z rx sy).mpr rs)
    subst k
    have ss := (point_entry Z sy sy).mp (loc i hi ne y hy)
    exact (point_entry Z rx rx).mpr ((dl _ _).mpr
      ⟨s,(fg _ _).mpr ⟨s,rs,ss⟩,(inv _ _).mpr rs⟩)
  intro x y
  constructor
  · intro xy
    obtain_dep ⟨t,ty⟩ := (grp.1 _ hf).onto y ((grp.1 _ hd).domain _ _ xy).2
    exact ⟨t,(dl _ _).mpr ⟨y,xy,(inv _ _).mpr ty⟩,ty⟩
  rintro ⟨t,xt,ty⟩
  obtain_dep ⟨u,xu,ut⟩ := (dl _ _).mp xt
  exact (grp.1 _ hf).functional _ _ _ ((inv _ _).mp ut) ty ▸ xu

include cart grp rep fix cut res small act in
theoremₛ preserves_local_fixed (fa : ent f a Γ) (xy : ent x y a) (hx : M.mem x Q) :
    M.mem y Q := by
  have hf := rep.1.input_mem_of_pairMember fa
  refine (act.2.2.2.2 _).mpr ⟨((label_aut Z rep fa).domain _ _ xy).2,?_⟩
  intro b hb
  obtain_dep ⟨g,gb'⟩ := (small.2.1 b).mp hb
  obtain ⟨hg,gb⟩ := (res _ _).mp gb'
  obtain_dep ⟨d,h,hd,hh,fg,hf'⟩ := conjugate_local Z cart grp fix cut hf hg
  obtain_dep ⟨c,_,dc⟩ := rep.1.2.2 _ hd
  obtain_dep ⟨t,ht,ht'⟩ := small.1.2.2 _ hh
  have xx := ((act.2.2.2.2 _).mp hx).2 _ ht
  have xc := rep.2.2.2 _ _ _ _ _ _ ((res _ _).mp ht').2 fa dc hf' _ _ _ xx xy
  obtain_dep ⟨u,xu,uy⟩ := (label_composite Z rep fa gb dc fg x y).mp xc
  exact (label_aut Z rep fa).functional _ _ _ xu xy ▸ uy

include cart grp rep fix cut res small act in
theoremₛ normal_fixed (ha : M.mem a G) (xy : ent x y a) : M.mem x Q ↔ M.mem y Q := by
  obtain_dep ⟨f,fa⟩ := (rep.2.1 _).mp ha
  obtain_dep ⟨b,hb,rev⟩ := (label_group Z grp rep).2.2.1 _ ha
  obtain_dep ⟨g,gb⟩ := (rep.2.1 _).mp hb
  exact ⟨preserves_local_fixed Z cart grp rep fix cut res small act fa xy,
    preserves_local_fixed Z cart grp rep fix cut res small act gb ((rev _ _).mpr xy)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
