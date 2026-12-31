import Formalizations.UniversalNull.AdjointSection
import Formalizations.UniversalNull.PositiveRectangle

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
open Forest Insertion Samples

open RandomInput
variable (alg : BooleanZF.Cba_d pairs B T z) (big : BooleanZF.Cba_d pairs A R z)
    (pos : ∀ i, M.mem i U ↔ M.mem i B ∧ i ≠ z)
    (raw : ∀ i, M.mem i C ↔ M.mem i A ∧ i ≠ z)
    (hb : M.mem b U) (top : ∀ i, M.mem i U → ent i b T)
    (rect : PositiveRect_d pairs A R z F L)
    (pg : Projection_d pairs C R U T g) (sec : Section_d pairs C R U T g I)
    (col : ∀ i a, ent i a I ↔ M.mem i U ∧ ent i a L)

include alg big pos raw hb top rect pg sec col in
theoremₛ rectangle_projection (xy : ent x y F) (nx : x ≠ z) (hy : M.mem y C) :
    ent y b g := by
  obtain_dep ⟨i,hi,yi⟩ := pg.1.2.2 _ hy
  have ib := ((pos _).mp hi).1
  have bb := ((pos _).mp hb).1
  obtain_dep ⟨n,neg⟩ := alg.imp i z ib alg.bot_mem
  obtain_dep ⟨m,meet⟩ := alg.meet b n bb neg.1
  suffices mb : m = z by
    exact alg.order.antisymm _ _ ib bb (top _ hi)
      ((alg.toBoolean_d.neg_test_l pairs bb ib neg meet).mpr mb) ▸ yi
  apply Classical.byContradiction
  intro nz
  have hm := (pos _).mpr ⟨meet.1,nz⟩
  obtain_dep ⟨v,hv,mv⟩ := sec.1.2.2 _ hm
  obtain_dep ⟨r,mr⟩ := big.meet v y ((raw _).mp hv).1 ((raw _).mp hy).1
  have nr : r ≠ z := fun eq => rect _ _ _ _ ((col _ _).mp mv).2 xy nz nx (eq ▸ mr)
  obtain_dep ⟨j,hj,rj⟩ := pg.1.2.2 _ ((raw _).mpr ⟨mr.1,nr⟩)
  have bd := BooleanZF.meet_bounds_d pairs big.order mr
  have jm := (sec.2.2 _ _ _ _ rj mv).mp bd.1
  have ji := pg.2.2.1 _ _ _ _ rj yi bd.2
  obtain ⟨jb,nj⟩ := (pos _).mp hj
  exact nj (alg.toBoolean_d.disjoint_l pairs ib jb neg ji (alg.order.trans _ _ _ jb meet.1 neg.1 jm
    (BooleanZF.meet_bounds_d pairs alg.order meet).2))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
