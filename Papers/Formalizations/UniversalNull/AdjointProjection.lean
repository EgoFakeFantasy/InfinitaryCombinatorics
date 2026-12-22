import Formalizations.UniversalNull.RestrictedAdjoint
import Formalizations.UniversalNull.Rectangles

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
open Support Insertion Compression
variable {Φ Ψ Λ : M.Domain} (src : BooleanZF.Cba_d pairs B T o) (dst : BooleanZF.Cba_d pairs A R z)
    (hom : BooleanZF.Cbh_d pairs B T o A R z F) (inj : ∀ x y t, ent x t F → ent y t F → x = y)
    (base : ∀ x, M.mem x d ↔ M.mem x B ∧ x ≠ o)
    (top : ∀ x, M.mem x f ↔ M.mem x A ∧ x ≠ z)

include src dst hom inj base top in
theoremₛ positive_projection :
    ∃ P, Projection_d pairs f R d T P ∧
      ∀ p x, ent p x P ↔ M.mem p f ∧ BooleanZF.Badj_d pairs B T A R F p x := by
  obtain_dep ⟨J,ff,adj⟩ := hom.adjoint_l pairs zf src dst.toBoolean_d
  obtainₛ P,fp,rule := ⟪p ∈ f ↦ x ∈ d | entry_sat_l(p,x,J)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨x,_,px⟩ := ff.2.2 _ ((top _).mp hp).1
    exact ⟨x,px⟩
  case unique => exact fun _ _ _ _ h g => ff.1.2 _ _ _ h g
  case bound =>
    intro p x hp px
    have a := (adj _ _).mp px
    exact (base _).mpr ⟨a.2.1,a.positive_l pairs src.toBoolean_d dst.toBoolean_d hom.zero
      ((top _).mp hp).2⟩
  have law p x : ent p x P ↔ M.mem p f ∧ BooleanZF.Badj_d pairs B T A R F p x :=
    (rule p x).trans (and_congr_right fun _ => adj p x)
  refine ⟨P,⟨fp,?_,?_,?_⟩,law⟩
  · intro x hx
    obtain ⟨xb,nx⟩ := (base _).mp hx
    obtain_dep ⟨X,hX,xX⟩ := hom.function.2.2 _ xb
    have hf := (top X).mpr ⟨hX,fun eq => nx (inj _ _ _ xX (eq.symm ▸ hom.zero))⟩
    exact ⟨X,hf,(law _ _).mpr ⟨hf,adjoint_image Z src dst hom inj xX⟩⟩
  · intro p q x y px qy pq
    have a := ((law _ _).mp px).2
    have b := ((law _ _).mp qy).2
    obtain_dep ⟨Y,hY,yY⟩ := hom.function.2.2 _ b.2.1
    exact (a.2.2 _ _ yY).mp (dst.order.trans _ _ _ a.1 b.1 hY pq
      ((b.2.2 _ _ yY).mpr (src.order.refl _ b.2.1)))
  intro p a pa x hx xa
  have ad := ((law _ _).mp pa).2
  obtain ⟨xb,nx⟩ := (base _).mp hx
  obtain_dep ⟨X,hX,xX⟩ := hom.function.2.2 _ xb
  obtain_dep ⟨m,meet⟩ := dst.meet p X ad.1 hX
  have b := adjoint_cut Z src dst hom ad xa xb xX meet
  have nz : m ≠ z := by
    intro eq
    have xo := (b.2.2 _ _ hom.zero).mp (eq.symm ▸ dst.order.refl _ dst.bot_mem : ent m z R)
    exact nx (src.order.antisymm _ _ xb src.bot_mem xo (src.bot_le _ xb))
  have hm := (top _).mpr ⟨meet.1,nz⟩
  exact ⟨m,hm,(BooleanZF.meet_bounds_d pairs dst.order meet).1,(law _ _).mpr ⟨hm,b⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
