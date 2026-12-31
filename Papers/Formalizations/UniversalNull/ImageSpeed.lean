import Formalizations.UniversalNull.FastDensity
import Formalizations.UniversalNull.ReadAcross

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
    (part : ∀ y, M.mem y E ↔ M.mem y Q ∧ y ≠ z)
    (im : ∀ y, M.mem y Q ↔ ∃ x, ent x y F)

include src dst hom inj in
theoremₛ embedding_le (px : ent p x F) (qy : ent q y F) : ent p q T ↔ ent x y R := by
  refine ⟨hom.toBh_d.mono_l pairs src.toBoolean_d dst.toBoolean_d px qy,?_⟩
  intro xy
  have hp := hom.function.input_mem_of_pairMember px
  have hq := hom.function.input_mem_of_pairMember qy
  have hx := hom.function.output_mem_of_pairMember px
  obtain_dep ⟨m,cut⟩ := src.meet p q hp hq
  obtain_dep ⟨t,ht,mt⟩ := hom.function.2.2 _ cut.1
  have edge := hom.meet _ _ _ _ _ _ px qy mt cut
  have tx := (BooleanZF.meet_bounds_d pairs dst.order edge).1
  have xt := (edge.2 x hx).mpr ⟨dst.order.refl _ hx,xy⟩
  have eq := dst.order.antisymm _ _ ht hx tx xt
  have pm := inj _ _ _ px (eq ▸ mt)
  exact pm.symm ▸ (BooleanZF.meet_bounds_d pairs src.order cut).2

include hom inj base part im in
theoremₛ inverse_on_positives :
    ∃ Ψ, M.IsSetBijectionFromTo pairs Ψ E d ∧
      ∀ y x, ent y x Ψ ↔ M.mem y E ∧ ent x y F := by
  obtainₛ Ψ,fn',rule := ⟪y ∈ E ↦ x ∈ d | entry_sat_l(x,y,F)⟫ using pairs
  case total => exact fun y hy => (im y).mp ((part y).mp hy).1
  case bound =>
    intro y x hy xy
    refine (base _).mpr ⟨hom.function.input_mem_of_pairMember xy,?_⟩
    rintro rfl
    exact ((part y).mp hy).2 (hom.function.1.2 _ _ _ xy hom.zero)
  refine ⟨Ψ,⟨⟨fn',?_⟩,?_⟩,rule⟩
  · intro p q x px qx
    exact hom.function.1.2 x p q ((rule _ _).mp px).2 ((rule _ _).mp qx).2
  intro x hx
  obtain ⟨xb,nx⟩ := (base _).mp hx
  obtain_dep ⟨y,_,xy⟩ := hom.function.2.2 _ xb
  have hy := (part y).mpr ⟨(im _).mpr ⟨x,xy⟩,fun eq => nx (inj _ _ _ xy (eq.symm ▸ hom.zero))⟩
  exact ⟨y,hy,(rule _ _).mpr ⟨hy,xy⟩⟩

include src dst hom inj base part im in
theoremₛ image_speed (sub : M.MemberSubset X E)
    (back : ∀ x y, ent x y F → M.mem y X → M.mem x W) :
    KeepsFast_d M w d T W E R X F := by
  obtain_dep ⟨Ψ,iso,rev⟩ := inverse_on_positives Z hom inj base part im
  have read p q x y (px : ent p x Ψ) (qy : ent q y Ψ) : ent p q R ↔ ent x y T :=
    (embedding_le Z src dst hom inj ((rev _ _).mp px).2 ((rev _ _).mp qy).2).symm
  intro C K sent fast
  apply fast_across Z (Φ := Ψ) (by
    intro p hp
    obtain_dep ⟨x,_,px⟩ := iso.1.1.2.2 _ (sub _ hp)
    exact ⟨x,back _ _ ((rev _ _).mp px).2 hp,fun _ _ _ qy => read _ _ _ _ qy px⟩) iso read fast
  rintro n i p x px ⟨y,hy,xy,ans⟩
  obtain_dep ⟨q,hq,qy⟩ := iso.2 _ hy
  exact ⟨q,hq,(read _ _ _ _ px qy).mpr xy,
    (sent _ hq _ _).mpr ⟨y,hy,((rev _ _).mp qy).2,ans⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
