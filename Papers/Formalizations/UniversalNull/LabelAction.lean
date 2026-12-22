import Formalizations.UniversalNull.SpatialGroup
import Formalizations.UniversalNull.PrefixGroup

/-! An internal homomorphism from a label group, retaining the labels even when the action has a kernel. -/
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

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate LabelAction_d / labelAction_m (F D V G Γ) in M using Λ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(Γ,F,G) ∧ (∀ h, h ∈ G ↔ ∃ f, entry_sat_l(f,h,Γ)) ∧
    (∀ h ∈ G, aut_sat_l(D,V,D,h)) ∧
    ∀ f g k a b c, entry_sat_l(f,a,Γ) → entry_sat_l(g,b,Γ) → entry_sat_l(k,c,Γ) →
      composite_sat_l(f,g,k) → ∀ x y u, entry_sat_l(x,y,a) → entry_sat_l(y,u,b) → entry_sat_l(x,u,c)⟫

variable (grp : AutGroup_d M X R F) (rep : LabelAction_d pairs F D V G Γ)

include rep in
theoremₛ label_aut (fh : ent f h Γ) : Aut_d M D V D h :=
  rep.2.2.1 h (rep.1.output_mem_of_pairMember fh)

include grp rep in
theoremₛ label_group : AutGroup_d M D V G :=
  push_group Z grp (moved := fun f h => ent f h Γ)
    (fun {_ _} _ fh => label_aut Z rep fh)
    (fun {_ _ _ _ _ _} _ _ _ a b c t {_ _ _} => rep.2.2.2 _ _ _ _ _ _ a b c t _ _ _)
    rep.1 rep.2.1 (fun _ _ fh => fh)

include grp rep in
theoremₛ label_fixed : ∃ Q, Action_d pairs D V G Q := by
  obtainₛ Q,cut := ⟪x ∈ D | ∀ h ∈ G, entry_sat_l(x,x,h)⟫
  exact ⟨Q,action_of_group Z (label_group Z grp rep) cut⟩

include rep in
theoremₛ label_composite (fa : ent f a Γ) (gb : ent g b Γ) (hc : ent h c Γ)
    (comp : Composite_d M f g h) : Composite_d M a b c := by
  intro x y
  have go := rep.2.2.2 _ _ _ _ _ _ fa gb hc comp
  constructor
  · intro xy
    obtain_dep ⟨u,xu⟩ := (label_aut Z rep fa).total x ((label_aut Z rep hc).domain _ _ xy).1
    obtain_dep ⟨v,uv⟩ := (label_aut Z rep gb).total u ((label_aut Z rep fa).domain _ _ xu).2
    exact ⟨u,xu,(label_aut Z rep hc).functional x v y (go _ _ _ xu uv) xy ▸ uv⟩
  exact fun ⟨u,xu,uy⟩ => go _ _ _ xu uy

include rep in
theoremₛ sub_labels (sub : M.MemberSubset H F) :
    ∃ K Ψ, LabelAction_d pairs H D V K Ψ ∧
      ∀ f h, ent f h Ψ ↔ M.mem f H ∧ ent f h Γ := by
  obtainₛ Ψ,ff,read := ⟪f ∈ H ↦ h ∈ G | entry_sat_l(f,h,Γ)⟫ using pairs
  case total =>
    intro f hf
    obtain_dep ⟨h,_,fh⟩ := rep.1.2.2 _ (sub _ hf)
    exact ⟨h,fh⟩
  case unique => exact fun f _ h k fh fk => rep.1.1.2 _ _ _ fh fk
  case bound => exact fun _ _ _ fh => rep.1.output_mem_of_pairMember fh
  obtainₛ K,ran := ⟪ranₛ(Ψ)⟫
  refine ⟨K,Ψ,⟨⟨ff.1,ff.2.1,?_⟩,ran,?_,?_⟩,read⟩
  · intro f hf
    obtain_dep ⟨h,_,fh⟩ := ff.2.2 _ hf
    exact ⟨h,(ran h).mpr ⟨f,fh⟩,fh⟩
  · intro h hh
    obtain_dep ⟨f,fh⟩ := (ran h).mp hh
    exact label_aut Z rep ((read _ _).mp fh).2
  exact fun _ _ _ _ _ _ fa gb hc =>
    rep.2.2.2 _ _ _ _ _ _ ((read _ _).mp fa).2 ((read _ _).mp gb).2 ((read _ _).mp hc).2

include hw py fam in
theoremₛ forest_labels (sys : Forest.System_d pairs w P X T R b D V)
    (reg : Forest.Regular_d M D V A S z) (act : Acts_d pairs w P D V A S F G Γ) :
    LabelAction_d pairs F A S G Γ := by
  obtain_dep ⟨U,laws⟩ := group_action Z hw py sys reg fam act
  refine ⟨act.1,act.2.1,?_,?_⟩
  · intro h hh
    obtain ⟨bij,ord⟩ := laws.1 h hh
    exact aut_of_bij_l Z.1 (KP.exists_pair kp) bij ord fun x y xy =>
      iff_of_false (proper Z (bij.1.1.input_mem_of_pairMember xy))
        (proper Z (bij.1.1.output_mem_of_pairMember xy))
  intro f g h a b c fa gb hc comp x y u xy yu
  obtain ⟨hf,one⟩ := (act.2.2 _ _).mp fa
  obtain ⟨hg,two⟩ := (act.2.2 _ _).mp gb
  obtain_dep ⟨n,_,fp⟩ := (fam f).mp hf
  obtain_dep ⟨m,_,gp⟩ := (fam g).mp hg
  exact Prefix.image_comp Z sys reg gp one two ((act.2.2 _ _).mp hc).2
    (point_composite Z sys.1 fp.1.1.1 comp) xy yu

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
