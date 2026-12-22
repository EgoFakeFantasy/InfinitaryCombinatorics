import Formalizations.UniversalNull.ConeExtension
import Formalizations.UniversalNull.GenericBoolean
import Formalizations.UniversalNull.IntervalKernel

/-! The generic obtained through the injective interval sees precisely the preimage of the target generic, including events outside the interval. -/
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
open Forest Insertion BooleanZF Birth
variable (alg : Cba_d pairs B S z) (pos : PositivePart_d M B S z D R)
    (ba : Cba_d pairs A V z) (part : PositivePart_d M A V z E T)
    (hom : Cbh_d pairs B S z A V z h)
    (cut : ∀ x, M.mem x K ↔ M.mem x B ∧ ent x u S)
    (restrict : M.IsRestrictionOf pairs G h K)
    (sur : ∀ x y, ent x y h → ∃ d, ent d y G)
    (small : PositivePart_d M K S z C L)
    {Ω Γ : M.Domain → Prop} (gen : Generic_d M E T E Γ)
    (go : Generic_d M C L C Ω)
    (trace : ∀ p q, M.mem p C → ent p q G → (Ω p ↔ Γ q))
variable (hu : M.mem u B)

include hu alg pos ba part hom cut restrict sur small gen go trace in
theoremₛ kernel_trace (xy : ent x y h) : ConeUp M D R Ω x ↔ Γ y := by
  have hx := hom.function.input_mem_of_pairMember xy
  have hy := hom.function.output_mem_of_pairMember xy
  constructor
  · rintro ⟨_,p,gp,px⟩
    have pc := (go.proper _ gp).1
    have pk := ((small.1 _).mp pc).1
    obtain_dep ⟨q,_,pq⟩ := hom.function.2.2 _ ((cut _).mp pk).1
    have gq := (trace _ _ pc ((restrict.2 _ _).mpr ⟨pk,pq⟩)).mp gp
    exact lift_hit Z ba part gen gq hy
      (hom.toBh_d.mono_l pairs alg.toBoolean_d ba.toBoolean_d pq xy ((pos.2 _ _).mp px).2.2)
  intro gy
  have nz := (old_hit part gen gy).2
  have live : ∀ p, ent p y h → p ≠ z := fun p py e =>
    nz (hom.function.1.2 _ _ _ py (e.symm ▸ hom.zero))
  obtain_dep ⟨d,dy⟩ := sur _ _ xy
  obtain ⟨dk,dy'⟩ := (restrict.2 _ _).mp dy
  obtain ⟨db,du⟩ := (cut _).mp dk
  obtain_dep ⟨p,m⟩ := alg.meet _ _ hx db
  obtain_dep ⟨l,_,pl⟩ := hom.function.2.2 _ m.1
  have eq := (hom.meet _ _ _ _ _ _ xy dy' pl m).unique_l pairs ba.order
    (meet_of_le_l pairs ba.order hy hy (ba.order.refl _ hy))
  have py : ent p y h := eq ▸ pl
  obtain ⟨px,pd⟩ := meet_bounds_d pairs alg.order m
  have pk := (cut _).mpr ⟨m.1,alg.order.trans _ _ _ m.1 db hu pd du⟩
  have pc := (small.1 _).mpr ⟨pk,live _ py⟩
  have xd := (pos.1 _).mpr ⟨hx,live _ xy⟩
  exact ⟨xd,p,(trace _ _ pc ((restrict.2 _ _).mpr ⟨pk,py⟩)).mpr gy,
    (pos.2 _ _).mpr ⟨(pos.1 _).mpr ⟨m.1,live _ py⟩,xd,px⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
