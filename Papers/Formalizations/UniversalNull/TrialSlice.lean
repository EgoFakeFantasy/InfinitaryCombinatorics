import Formalizations.UniversalNull.QuotientExtension

/-! Integer comparisons of conditional frequencies. All cardinalities,
including the denominator of a conditional frequency, are internal. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

section
variable (M : Structure.{u})
set_predicate Slice_d / slice_m (F x D X) in M :=
  ⟪∀ j, j ∈ X ↔ j ∈ D ∧ vote_sat_l(F,x,j)⟫
end

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Ratio_d / ratio_m (F n x y D) in M using K₀ :=
  ⟪∀ Y, slice_sat_l(F,y,D,Y) → enough_sat_l(F,n,x,Y)⟫

set_predicate Often_d / often_m (H F n x y) in M using K₀ :=
  ⟪∃ W ∈ H, ∀ D ∈ W, Ratio_d(F,n,x,y,D)⟫
end

include Z in
theoremₛ slice_exists (F x D : M.Domain) : ∃ X, Slice_d M F x D X := by
  obtainₛ X,cut := ⟪j ∈ D | vote_sat_l(F,x,j)⟫
  exact ⟨X,cut⟩

include Z in
theoremₛ slice_unique (a : Slice_d M F x D X) (b : Slice_d M F x D Y) : X = Y :=
  Z.1.eq_of_same_members X Y fun j => (a j).trans (b j).symm

theoremₛ slice_sub (a : Slice_d M F x D X) : M.MemberSubset X D :=
  fun j h => ((a j).mp h).1

theoremₛ slice_fin (fd : fin D) (a : Slice_d M F x D X) : fin X :=
  ZF.finite_subset_l pairs zf fd (slice_sub a)

variable {hw : M.IsOmega w}

def votes (Z : M.Models ZFC) (hw : M.IsOmega w) (F x : M.Domain) (fd : fin D) : Mesh Z hw :=
  size Z hw (slice_fin Z fd (slice_exists Z F x D).choose_spec)

theoremₛ votes_eq (hw : M.IsOmega w) (fd : fin D) (sx : Slice_d M F x D X) :
    votes Z hw F x fd = size Z hw (slice_fin Z fd sx) := by
  have e := slice_unique Z sx (slice_exists Z F x D).choose_spec
  subst X
  rfl

theoremₛ votes_le (hw : M.IsOmega w) (fd : fin D) (F x : M.Domain) :
    votes Z hw F x fd ≤ size Z hw fd := by
  obtain ⟨X,h⟩ := slice_exists Z F x D
  rw [votes_eq Z hw fd h]
  exact (size_le _ _).mpr (inc Z (slice_sub h))

theoremₛ rate_iff (n : Mesh Z hw) (fd : fin D) :
    Enough_d pairs F n.val x D ↔ size Z hw fd ≤ n * votes Z hw F x fd := by
  obtain ⟨X,h⟩ := slice_exists Z F x D
  have fx := slice_fin Z fd h
  rw [votes_eq Z hw fd h]
  have read {Y} (p : prod Y n.val X) : card D Y ↔ size Z hw fd ≤ n * size Z hw fx := by
    have fy := ZF.finite_product_l pairs zf hw n.small fx p
    rw [← size_le (Z := Z) (hw := hw) fd fy,size_mul n.small fx p fy,size_self]
  constructor
  · intro ok
    obtain ⟨Y,p,v⟩ := ok X h
    exact (read p).mp v
  intro le U h'
  have e := slice_unique Z h' h
  subst U
  let N := n.val
  obtainₛ Y,p := ⟪N × X⟫ using pairs
  exact ⟨Y,p,(read p).mpr le⟩

theoremₛ against (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (no : ¬ Often_d pairs H F n x y) :
    ∃ W, M.mem W H ∧ ∀ D, M.mem D W → ¬ Ratio_d pairs F n x y D := by
  obtainₛ P,pow := ⟪𝒫(I)⟫
  obtainₛ U,cut := ⟪D ∈ I | ratio_sat_l(F,n,x,y,D)⟫ using pairs
  obtainₛ W,comp := ⟪D ∈ I | D ∉ U⟫
  have ui : M.MemberSubset U I := fun d h => ((cut d).mp h).1
  have wh := (FilterZF.maximal_decides_d kp pow ultra ui comp).resolve_left
    (fun h => no ⟨U,h,fun D hd => ((cut D).mp hd).2⟩)
  exact ⟨W,wh,fun D h r => ((comp D).mp h).2 ((cut D).mpr ⟨((comp D).mp h).1,r⟩)⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
