import Formalizations.UniversalNull.OpenInclusion
import Formalizations.UniversalNull.ProjectPanel

/-! Regular open inclusion preserves finite meets, even if the old algebra is incomplete in the larger model. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth
variable (ord : Cond_order_d M B R B) (base : Forest.Regular_d M B R K H z)
    (alg : BooleanZF.Cba_d pairs K H z) {K' H' : N₁.Domain}
    (base' : Forest.Regular_d N₁ (ι B) (ι R) K' H' (ι z)) (alg' : BooleanZF.Cba_d target K' H' (ι z))

include Z Z' inj full ord base alg base' alg' in
theoremₛ open_hom :
    ∃ h, BooleanZF.Bh_d target (ι K) (ι H) (ι z) K' H' (ι z) h ∧
      ∀ a, N₁.mem a (ι K) → Entry_d N₁ a a h := by
  obtain_dep ⟨h,inc,id,_⟩ := open_inclusion Z Z' ι inj full ord base alg base' alg'
  refine ⟨h,⟨inc.1.1,inc.2.1,?_,inc.2.2.2⟩,id⟩
  intro x y d a b c xa yb dc mt
  have fx := inc.1.1.input_mem_of_pairMember xa
  have fy := inc.1.1.input_mem_of_pairMember yb
  obtain rfl := inc.1.1.1.2 _ _ _ (id _ fx) xa
  obtain rfl := inc.1.1.1.2 _ _ _ (id _ fy) yb
  obtain rfl := inc.1.1.1.2 _ _ _ (id _ mt.1) dc
  obtain ⟨x,hx,rfl⟩ := (full _ _).mp fx
  obtain ⟨y,hy,rfl⟩ := (full _ _).mp fy
  obtain ⟨d,hd,rfl⟩ := (full _ _).mp mt.1
  have m := reflect_meet Z Z' ι inj full mt
  have first := ropen_meet_values_l zf base.1 base.2.2 alg.toBoolean_d hx hy m
  have ax := old_member Z Z' ι inj full base base' hx
  have ay := old_member Z Z' ι inj full base base' hy
  obtain_dep ⟨d',md⟩ := alg'.meet _ _ ax ay
  have second := ropen_meet_values_l (ZFC.models_zf_l Z') base'.1 base'.2.2 alg'.toBoolean_d ax ay md
  suffices d' = ι d from this ▸ md
  apply Z'.1.eq_of_same_members
  intro p
  rw [second]
  constructor
  · rintro ⟨px,py⟩
    obtain ⟨p,hp,rfl⟩ := (full _ _).mp px
    exact (im).mpr ((first _).mpr ⟨hp,(im).mp py⟩)
  intro pd
  obtain ⟨p,hp,rfl⟩ := (full _ _).mp pd
  exact ⟨(im).mpr ((first _).mp hp).1,(im).mpr ((first _).mp hp).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
