import Formalizations.UniversalNull.CutClass

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)

variable (hu : Hull_d pairs w P C D) (cc : Cuts_d M w P C)
include hw hu cc

theoremₛ hull_diff (ad : M.mem A D) (bd : M.mem B D) (cut : Minus_d M A B X) :
    M.mem X D := by
  obtainₛ U,cap := ⟪x ∈ A | x ∈ B⟫
  refine (hull_closed Z hu).2.2.1 A ad U (hull_cap Z hw hu cc ad bd cap)
    (fun x h => ((cap x).mp h).1) X ?_
  intro x
  rw [cut x,cap x]
  exact ⟨fun h => ⟨h.1,fun g => h.2 g.2⟩,fun h => ⟨h.1,fun e => h.2 ⟨h.1,e⟩⟩⟩

theoremₛ hull_union (ad : M.mem A D) (bd : M.mem B D)
    (un : ∀ x, M.mem x X ↔ M.mem x A ∨ M.mem x B) : M.mem X D := by
  have d := hull_closed Z hu
  obtainₛ U,u := ⟪x ∈ P | x ∉ A⟫
  obtainₛ V,v := ⟪x ∈ U | x ∉ B⟫
  have vd := hull_diff Z hw hu cc (hull_diff Z hw hu cc d.1 ad u) bd v
  refine hull_diff Z hw hu cc d.1 vd ?_
  intro x
  rw [un x,v x,u x]
  constructor
  · rintro (ha|hb)
    · exact ⟨d.2.1 _ ad _ ha,fun h => h.1.2 ha⟩
    exact ⟨d.2.1 _ bd _ hb,fun h => h.2 hb⟩
  rintro ⟨xp,no⟩
  by_cases xa : M.mem x A
  · exact .inl xa
  exact .inr (Classical.byContradiction fun xb => no ⟨⟨xp,xa⟩,xb⟩)

theoremₛ hull_finite (sub : M.MemberSubset F D) (fin : Finite_d pairs w F)
    (un : M.IsUnionOf X F) : M.mem X D := by
  have d := hull_closed Z hu
  obtainₛ T,power := ⟪𝒫(F)⟫
  obtainₛ H,cut := ⟪G ∈ T | ∀ V, Formula.satisfies_isUnion_iff(V,G) → V ∈ D⟫
  apply Forest.finite_requirements Z hw fin power
    (good := fun G => ∀ V, M.IsUnionOf V G → M.mem V D) cut _ _ X un
  · intro G e V r
    refine d.2.2.1 P d.1 P d.1 (fun _ h => h) V ?_
    intro x
    exact ⟨fun h => False.elim (by obtain ⟨Y,hy,_⟩ := (r x).mp h; exact e _ hy),
      fun h => (h.2 h.1).elim⟩
  intro G A L _ af ih ins V v
  obtainₛ U,u := ⟪⋃G⟫
  apply hull_union Z hw hu cc (ih _ u) (sub _ af)
  intro x
  rw [v x,u x]
  constructor
  · rintro ⟨T,ht,xt⟩
    rcases (ins T).mp ht with tg|rfl
    · exact .inl ⟨T,tg,xt⟩
    exact .inr xt
  rintro (⟨T,tg,xt⟩|xa)
  · exact ⟨T,(ins _).mpr (.inl tg),xt⟩
  exact ⟨A,(ins _).mpr (.inr rfl),xa⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
