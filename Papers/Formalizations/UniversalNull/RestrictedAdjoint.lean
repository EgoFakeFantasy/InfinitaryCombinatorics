import Formalizations.UniversalNull.ImageSpeed
import YesMetaZFC.Model.Forcing.Boolean.QuotientProjection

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

    (adj : BooleanZF.Badj_d pairs B T A R F p a)

include src dst hom adj in
theoremₛ adjoint_cut (xa : ent x a T) (hx : M.mem x B) (xX : ent x X F)
    (meet : BooleanZF.Meet_d pairs A R p X m) : BooleanZF.Badj_d pairs B T A R F m x := by
  have hX := hom.function.output_mem_of_pairMember xX
  refine ⟨meet.1,hx,?_⟩
  intro y Y yY
  have hy := hom.function.input_mem_of_pairMember yY
  have hY := hom.function.output_mem_of_pairMember yY
  refine ⟨?_,fun xy => dst.order.trans _ _ _ meet.1 hX hY
    (BooleanZF.meet_bounds_d pairs dst.order meet).2
    (hom.toBh_d.mono_l pairs src.toBoolean_d dst.toBoolean_d xX yY xy)⟩
  intro my
  obtain_dep ⟨n,neg⟩ := src.imp y o hy src.bot_mem
  obtain_dep ⟨r,cut⟩ := src.meet x n hx neg.1
  apply (src.toBoolean_d.neg_test_l pairs hx hy neg cut).mpr
  apply Classical.byContradiction
  intro nr
  obtain ⟨rx,rn⟩ := BooleanZF.meet_bounds_d pairs src.order cut
  have ra := src.order.trans _ _ _ cut.1 hx adj.2.1 rx xa
  obtain_dep ⟨U,hU,ru⟩ := hom.function.2.2 _ cut.1
  obtain_dep ⟨N,hN,nN⟩ := hom.function.2.2 _ neg.1
  obtain_dep ⟨s,⟨hs,ns,sp⟩,su⟩ := (badj_cmp_l zf src.toBoolean_d dst.toBoolean_d
    hom.toBh_d adj ru).mpr ⟨r,⟨cut.1,nr,ra⟩,src.order.refl _ cut.1⟩
  have inside := BooleanZF.meet_bounds_d pairs dst.order (hom.meet _ _ _ _ _ _ xX nN ru cut)
  have sx := dst.order.trans _ _ _ hs hU hX su inside.1
  have sn := dst.order.trans _ _ _ hs hU hN su inside.2
  have sy := dst.order.trans _ _ _ hs meet.1 hY ((meet.2 _ hs).mpr ⟨sp,sx⟩) my
  exact ns (dst.toBoolean_d.disjoint_l pairs hY hs (hom.neg _ _ _ _ yY nN neg) sy sn)

include src dst hom inj in
theoremₛ adjoint_image (xX : ent x X F) : BooleanZF.Badj_d pairs B T A R F X x :=
  ⟨hom.function.output_mem_of_pairMember xX,hom.function.input_mem_of_pairMember xX,
    fun _ _ yY => (embedding_le Z src dst hom inj xX yY).symm⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
