import Formalizations.UniversalNull.StageRange
import Formalizations.UniversalNull.RangeFace
import Formalizations.UniversalNull.StageColumnsSection

/-! Use a stable random square over a cut as a map of actual subalgebras of the two ambient Boolean algebras. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ ι H' U' D' V' b' q' J' V₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (base : Cba_d pairs U L o) (old : Old_d pairs U L o Q)
    (src : OrderPair_d pairs L o Q U D V b E J c q)
    (one : RandomStage_d pairs w P D V b K B z A T t W C S y f H O G N k Ψ Φ)
    (two : RandomStage_d pairs w P E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (hom : Cbh_d pairs U L o H₁ O₁ z ι) (inj : ∀ i j y, ent i y ι → ent j y ι → i = j)
    (read : ∀ i y, ent i y Φ₁ ↔ M.mem i E ∧ ent i y ι)
    (lo : PositivePart_d M H O z a V₂)
    (hi : PositivePart_d M H₁ O₁ z a₁ J₂)
    (st : StableRandom_d pairs w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I)
    (img : ∀ x, M.mem x Y ↔ ∃ i, ent i x F)

include hw onto base old src one two hom inj read lo hi st img in
theoremₛ stage_path : PathMap_d pairs w L o Q U O₁ z Y H₁ ι := by
  intro D₀ V₀ b₀ E₀ J₀ c₀ q₀ D' V' b' a' J' u' q' src' dst
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := order_pair_unique Z base old (whole_old Z U L o) src src'
  have e : a₁ = a' := Z.1.eq_of_same_members _ _ fun x => (hi.1 _).trans (dst.2.1.1.1 _).symm
  subst a'
  obtain ⟨new,range,send,inc⟩ := stage_range Z src one two lo dst.2.1.1 st img dst
  obtain_dep ⟨δ,leg⟩ := stage_columns_section Z one ⟨Q,L,o,closed_algebra Z base old,src.1.1⟩ lo
  obtain_dep ⟨π,up⟩ := stage_columns_section Z two ⟨U,L,o,base,src.2.1.1⟩ dst.2.1.1
  obtain_dep ⟨ob,ht,roof,_,_,_,_,_,_,_,_,_,_,_,_,_,small,_⟩ := one
  obtain_dep ⟨oe,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,big,_⟩ := two
  obtain_dep ⟨od,hC,high,oc,_,_,h,_,pr,sec,_,first,corr,_⟩ := st
  obtain ⟨fl,rl,tb⟩ := regular_raw Z ob small lo leg ht roof hC high
  have keep i v (iv : ent i v ι) (iq : M.mem i Q) : M.mem v Y := by
    by_cases nz : i = o
    · subst i
      rw [hom.function.1.2 _ _ _ iv hom.zero]
      exact (img _).mpr ⟨z,h.zero⟩
    have hi := (src.1.1.1 _).mpr ⟨iq,nz⟩
    obtain_dep ⟨x,_,ix⟩ := fl.2.2 i hi
    exact ((dst.1.1.1 _).mp ((range _).mpr ⟨x,send _ _ _ ix
      ((read _ _).mpr ⟨inc _ hi,iv⟩)⟩)).1
  obtain_dep ⟨r,Λ,low,res⟩ := closed_section Z base big old new hom inj keep src.1.1 dst.1.1
  have bot : Composite_d M Φ I Λ := by
    obtain ⟨fi,_,_⟩ := image_section_map Z sec big new dst.1 range hC high
    refine compose_on_points Z fl fi low.2.1 ?_
    intro i x v ix xv
    have hi := fl.input_mem_of_pairMember ix
    obtain_dep ⟨y,_,iy⟩ := up.2.1.2.2 _ (inc _ hi)
    exact (res _ _).mpr ⟨hi,sec.1.1.2 _ _ _ (send _ _ _ ix iy) xv ▸ ((read _ _).mp iy).2⟩
  exact ⟨Λ,Φ₁,res,read,range_face Z hw od oc pr sec big new dst.1 dst.2.1 dst.2.2 range
    ob oe src.2.2.1 ht roof hC high fl rl tb first corr low up bot enum onto⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
