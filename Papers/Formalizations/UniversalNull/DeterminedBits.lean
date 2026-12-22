import Formalizations.UniversalNull.CheckedTape

/-! A clopen relation determining k bits from the remaining ones
has mass at most 2⁻ᵏ. Use the library's free resetting count on the
complementary words. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}

theoremₛ determined_tiny (hw : M.IsOmega w) (py : pow P w) (hm : M.mem m w)
    (dm : M.MemberSubset D m) (size : card k D) (dec : Decided_d M P X m)
    (recoverBits : ∀ x y, M.mem x X → M.mem y X →
      (∀ i, ¬ M.mem i D → (M.mem i x ↔ M.mem i y)) → Agree_d M D x y) :
    Tiny_d pairs w k X := by
  obtainₛ E,pe := ⟪𝒫(k)⟫
  obtainₛ F,pf := ⟪𝒫(D)⟫
  obtainₛ U,pu := ⟪𝒫(m)⟫
  obtainₛ H,off := ⟪i ∈ m | i ∉ D⟫
  obtainₛ B,pb := ⟪𝒫(H)⟫
  obtainₛ W,prod' := ⟪F × B⟫ using pairs
  have cap : Upper_d pairs F B U := by
    refine ⟨W,prod',reset_bits Z prod' (fun t ht => (pf t).mp ht) ?_ ?_⟩
    · intro x y hx hy i hi
      exact iff_of_false (fun h => ((off i).mp ((pb x).mp hx i h)).2 hi)
        (fun h => ((off i).mp ((pb y).mp hy i h)).2 hi)
    intro t x z ht hx p
    exact (pu z).mpr (patch_sub p (fun i h => dm i ((pf t).mp ht i h))
      (fun i h => ((off i).mp ((pb x).mp hx i h)).1))
  obtain_dep ⟨A,wa⟩ := words Z m X
  obtainₛ f,ff,read := ⟪x ∈ A ↦ y ∈ B | ∀ i, i ∈ y ↔ i ∈ x ∧ i ∉ D⟫ using pairs
  case total =>
    intro x _
    obtainₛ y,cut := ⟪i ∈ x | i ∉ D⟫
    exact ⟨y,cut⟩
  case unique => exact fun _ _ y z a b => Z.1.eq_of_same_members y z (fun i => (a i).trans (b i).symm)
  case bound =>
    intro x y hx row
    apply (pb y).mpr
    intro i h
    obtain ⟨ix,di⟩ := (row i).mp h
    exact (off i).mpr ⟨((wa x).mp hx).2 i ix,di⟩
  obtain_dep ⟨g,hg⟩ := size
  refine ⟨E,pe,start Z hw py hm dec pu wa (weaker Z cap (ZF.power_injection_l pairs zf pe pf hg)
    ⟨f,ff,?_⟩)⟩
  intro x y v xv yv
  obtain ⟨hx,xr⟩ := (read x v).mp xv
  obtain ⟨hy,yr⟩ := (read y v).mp yv
  have same (i) (no : ¬ M.mem i D) : M.mem i x ↔ M.mem i y :=
    ⟨fun h => ((yr i).mp ((xr i).mpr ⟨h,no⟩)).1,
      fun h => ((xr i).mp ((yr i).mpr ⟨h,no⟩)).1⟩
  have inside := recoverBits x y ((wa x).mp hx).1 ((wa y).mp hy).1 same
  exact Z.1.eq_of_same_members x y (fun i => Classical.byCases (inside i) (same i))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
