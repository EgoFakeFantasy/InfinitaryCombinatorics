import Formalizations.UniversalNull.FastArrival
import Formalizations.UniversalNull.RandomMark
import Formalizations.UniversalNull.FastOrder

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable {z₀ : M.Domain}
    (part : PositivePart_d M K L z₀ B R)
    (rd : TopReading_d pairs B R C D V z I J Φ)
    (inj : M.IsSetInjective pairs Φ) (same : ∀ p, M.mem p B → ∀ X, ent p X j ↔ ent p X Φ)
    (pos : ∀ x, M.mem x E ↔ M.mem x D ∧ x ≠ z)
    (lower : M.MemberSubset X B)
    (cut : ∀ u, M.mem u U ↔ M.mem u I ∧ ∃ Y, M.mem Y Q ∧ ent u Y Φ)
    (fixed : ∀ y, M.mem y Y ↔ M.mem y E ∧ M.mem y Q)

include part rd inj same pos lower cut fixed in
theoremₛ random_speed
    (transport : ∀ N, Fast_d M w B B X R N → Fast_d M w I B U J N) :
    KeepsFast_d M w B L X E V Y j := by
  intro N H sent speed
  have onB p (hp : M.mem p B) q (hq : M.mem q B) : ent p q L ↔ ent p q R :=
    ⟨fun h => (part.2 _ _).mpr ⟨hp,hq,h⟩,fun h => ((part.2 _ _).mp h).2.2⟩
  have fast := transport N (fast_order onB (fun _ h => h) lower speed)
  have tag : TaggedTop_d pairs I J D V z Φ :=
    ⟨⟨rd.2.1,inj⟩,rd.2.2.1,rd.2.2.2.1,rd.2.2.2.2.1⟩
  have iso := tagged_positives Z tag pos
  obtainₛ Ψ,inv,rev := ⟪invₛ(Φ)⟫ via iso
  have read p q x y (px : ent p x Ψ) (qy : ent q y Ψ) : ent p q V ↔ ent x y J :=
    (tag.2.2.2 _ _ _ _ ((rev _ _).mp px) ((rev _ _).mp qy)).symm
  have represents y (hy : M.mem y Y) : ∃ u, M.mem u U ∧
      ∀ p P, M.mem p E → ent p P Ψ → (ent p y V ↔ ent P u J) := by
    obtain ⟨he,hq⟩ := (fixed _).mp hy
    obtain_dep ⟨u,hu,uy⟩ := iso.2 _ he
    exact ⟨u,(cut _).mpr ⟨hu,y,hq,uy⟩,fun p P _ pp' =>
      read _ _ _ _ pp' ((rev _ _).mpr uy)⟩
  apply fast_across Z represents inv read fast
  rintro n i p P pp' ⟨q,hq,pq,ans⟩
  obtain_dep ⟨x,hx,qx⟩ := iso.1.1.2.2 _ (rd.1 _ hq)
  exact ⟨x,hx,(read _ _ _ _ pp' ((rev _ _).mpr qx)).mpr pq,
    (sent _ hx _ _).mpr ⟨q,hq,(same _ hq _).mpr qx,ans⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
