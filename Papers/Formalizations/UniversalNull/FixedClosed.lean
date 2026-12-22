import Formalizations.UniversalNull.FastProjection
import YesMetaZFC.SetTheory.Boolean.OrderIsomorphism

/-! A group of order automorphisms has a complete fixed subalgebra. All joins are computed in the ambient algebra. -/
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
open Support Compression

variable (alg : BooleanZF.Cba_d pairs D V z) (fixed : Action_d pairs D V F Q)

include alg fixed in
theoremₛ action_hom (hf : M.mem f F) : BooleanZF.Cbh_d pairs D V z D V z f := by
  obtain ⟨bij,law⟩ := fixed.1 f hf
  exact alg.order_iso_l pairs alg.toBoolean_d bij (fun _ _ _ _ ax by' => (law _ _ _ _ ax by').symm)

include alg fixed in
theoremₛ fixed_closed : Old_d pairs D V z Q := by
  have sub : M.MemberSubset Q D := fun x h => ((fixed.2.2.2.2 _).mp h).1
  have stable x (h : M.mem x Q) := ((fixed.2.2.2.2 _).mp h).2
  refine ⟨sub,?_,fun _ hx _ hy _ => fixed_meet Z alg fixed hx hy,?_⟩
  · intro I iq x sup
    refine (fixed.2.2.2.2 _).mpr ⟨sup.1,?_⟩
    intro f hf
    have hom := action_hom Z alg fixed hf
    obtain_dep ⟨y,hy,xy⟩ := hom.function.2.2 x sup.1
    obtain ⟨upper,least⟩ := hom.sup I x y (fun i h => sub _ (iq i h)) sup xy
    have xle := sup.2.2 y hy (fun i h => upper i i h (stable _ (iq _ h) f hf))
    have yle := least x sup.1 (fun i j h ij =>
      (hom.function.1.2 i i j (stable _ (iq _ h) f hf) ij) ▸ sup.2.1 i h)
    exact (alg.order.antisymm y x hy sup.1 yle xle) ▸ xy
  intro x hx n neg
  refine (fixed.2.2.2.2 _).mpr ⟨neg.1,?_⟩
  intro f hf
  have hom := action_hom Z alg fixed hf
  obtain_dep ⟨y,_,ny⟩ := hom.function.2.2 _ neg.1
  have same := (hom.neg x n x y (stable _ hx f hf) ny neg).unique_l pairs alg.order neg
  exact same ▸ ny

theoremₛ old_intersection (a : Old_d pairs D V z N) (b : Old_d pairs D V z Q)
    (cut : ∀ x, M.mem x I ↔ M.mem x N ∧ M.mem x Q) : Old_d pairs D V z I := by
  refine ⟨fun x h => a.1 x ((cut x).mp h).1,?_,?_,?_⟩
  · intro J ji x sup
    exact (cut _).mpr ⟨a.2.1 J (fun j h => ((cut _).mp (ji _ h)).1) x sup,
      b.2.1 J (fun j h => ((cut _).mp (ji _ h)).2) x sup⟩
  · intro x hx y hy d meet
    obtain ⟨xa,xb⟩ := (cut _).mp hx
    obtain ⟨ya,yb⟩ := (cut _).mp hy
    exact (cut _).mpr ⟨a.2.2.1 x xa y ya d meet,b.2.2.1 x xb y yb d meet⟩
  intro x hx n neg
  obtain ⟨xa,xb⟩ := (cut _).mp hx
  exact (cut _).mpr ⟨a.2.2.2 x xa n neg,b.2.2.2 x xb n neg⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
