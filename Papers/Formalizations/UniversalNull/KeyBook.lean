import Formalizations.UniversalNull.KeyChart

/-! All local subgroups lie in one common subgroup preserving the key fibres. The action on any specified fibre gives a spatial book. -/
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

include cart fam grp sub in
theoremₛ fibre_group :
    ∃ H, AutGroup_d M X R H ∧ (∀ f, M.mem f H ↔ M.mem f F₀ ∧ FixesKeys_d M f) ∧
      ∀ f, M.mem f F₀ → ∀ i, LocalOnly_d M w P i f → M.mem f H := by
  obtainₛ H,cut := ⟪f ∈ F₀ | fixesKeys_sat_l(f)⟫
  refine ⟨H,⟨fun f hf => grp.1 _ ((cut f).mp hf).1,?_,?_,?_⟩,cut,?_⟩
  · obtain_dep ⟨e,he,id⟩ := grp.2.1
    refine ⟨e,(cut _).mpr ⟨he,?_⟩,id⟩
    rintro i x j y ⟨r,s,rx,sy,rs⟩
    have eq := (grp.1 _ he).functional _ _ _ (id _ ((grp.1 _ he).domain _ _ rs).1) rs
    subst s
    exact (kpair_injective_l M rx sy).1
  · intro f hf
    obtain ⟨mf,fix⟩ := (cut f).mp hf
    obtain_dep ⟨g,hg,rev⟩ := grp.2.2.1 _ mf
    refine ⟨g,(cut _).mpr ⟨hg,?_⟩,rev⟩
    rintro i x j y ⟨r,s,rx,sy,rs⟩
    exact (fix j y i x ⟨s,r,sy,rx,(rev r s).mp rs⟩).symm
  · intro f hf g hg
    obtain ⟨mf,ff⟩ := (cut f).mp hf
    obtain ⟨mg,fg⟩ := (cut g).mp hg
    obtain_dep ⟨h,hh,comp⟩ := grp.2.2.2 _ mf _ mg
    refine ⟨h,(cut _).mpr ⟨hh,?_⟩,comp⟩
    intro i x j y xy
    obtain_dep ⟨k,u,xu,uy⟩ := (point_composite Z cart
      (aut_bij_l Z.1 (KP.exists_pair kp) (grp.1 _ mf)).1.1 comp i x j y).mp xy
    exact (ff i x k u xu).trans (fg k u j y uy)
  intro f hf i lf
  obtain_dep ⟨n,_,fp⟩ := (fam f).mp (sub _ hf)
  exact (cut f).mpr ⟨hf,fun _ _ _ _ xy => local_fibre Z cart fp lf xy⟩

include hw py cart fam sub hi in
theoremₛ key_book (fix : ∀ f, M.mem f F₀ → FixesKeys_d M f) :
    ∃ π, SpatialBook_d pairs w P F₀ π ∧ ∀ f h, ent f h π → KeyChart_d M i f h := by
  obtainₛ A,space := ⟪P ⟶ P⟫ using pairs
  obtainₛ B,un := ⟪F₀ ∪ A⟫
  obtainₛ π,_rel,law := ⟪f,h ∈ B | f ∈ F₀ ∧ Formula.satisfies_isFunctionFromTo_iff(h,P,P) ∧
    keyChart_sat_l(i,f,h)⟫ using pairs
  have use f h (fh : ent f h π) := ((law f h).mp fh).2.2
  refine ⟨π,⟨?_,?_,?_⟩,fun f h fh => (use f h fh).2.2⟩
  · intro f hf
    obtain_dep ⟨n,_,fp⟩ := (fam f).mp (sub _ hf)
    obtain_dep ⟨h,ff,chart⟩ := key_chart Z cart hi fp (fix f hf)
    exact ⟨h,(law f h).mpr ⟨(un f).mpr (.inl hf),(un h).mpr (.inr ((space h).mpr ff)),hf,ff,chart⟩⟩
  · intro f h fh
    obtain ⟨hf,ff,read⟩ := use f h fh
    obtain_dep ⟨n,hn,fp⟩ := (fam f).mp (sub _ hf)
    exact ⟨hf,key_admissible Z hw py cart hi hn fp (fix _ hf) ff read⟩
  intro f g j h k v fh gk jv comp x y z xy yz
  exact ((use _ _ jv).2.2 x z).mpr ((comp i x i z).mpr
    ⟨i,y,((use _ _ fh).2.2 x y).mp xy,((use _ _ gk).2.2 y z).mp yz⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
