import Formalizations.UniversalNull.DenseFilterMap

/-! A basic clopen event with an arbitrary union of rectangles removed. All joins and sets of rectangles are internal to the ground. -/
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
open Insertion
open Birth
variable {Φ Ψ Λ Θ Γ Δ Φ₀ Ψ₀ : M.Domain}
    (alg : BooleanZF.Cba_d pairs A R o) (pos : PositivePart_d M A R o C S)
    (big : BooleanZF.Cba_d pairs D V z) (part : PositivePart_d M D V z E T)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {α₀ β₀ : M.Domain → Prop} (ga : Generic_d M C S C α₀) (gb : Generic_d M E T E β₀)
    (cols : ∀ p a, ent p a Φ → M.mem a A) (cells : ∀ U a, ent U a Ψ → M.mem a A)

section
variable (Λ₀ : kpair_convention_l.Interpretation M)

set_predicate CellPiece_d / cellPiece_m (A R Φ Ψ p U d) in M using Λ₀ :=
  ⟪∃ a b, entry_sat_l(p,a,Φ) ∧ entry_sat_l(U,b,Ψ) ∧ BooleanZF.meet_sat_d(A,R,a,b,d)⟫

set_predicate CellNormal_d / cellNormal_m (A R o Φ Ψ U I x) in M using Λ₀ :=
  ⟪(∀ d ∈ I, ∃ p L, cellPiece_sat_l(A,R,Φ,Ψ,p,L,d)) ∧
    ∃ a u n, entry_sat_l(U,a,Ψ) ∧ BooleanZF.bsup_sat_l(A,R,I,u) ∧
      BooleanZF.imp_sat_l(A,R,u,o,n) ∧ BooleanZF.meet_sat_d(A,R,a,n,x)⟫

set_predicate DenseNormals_d / denseNormals_m (A R o Φ Ψ) in M using Λ₀ :=
  ⟪∀ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,o) →
    ∃ d U I, cellNormal_sat_l(A,R,o,Φ,Ψ,U,I,d) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(d,o) ∧
      entry_sat_l(d,x,R)⟫

set_predicate CorrespondingPieces_d / correspondingPieces_m (A R Φ Ψ I D V Φ₀ Ψ₀ J) in M using Λ₀ :=
  ⟪∀ y, y ∈ J ↔ y ∈ D ∧ ∃ x ∈ I, ∃ p U,
    cellPiece_sat_l(A,R,Φ,Ψ,p,U,x) ∧ cellPiece_sat_l(D,V,Φ₀,Ψ₀,p,U,y)⟫

set_predicate MatchingCells_d / matchingCells_m (A R o Φ Ψ D V z Φ₀ Ψ₀ x y) in M using Λ₀ :=
  ⟪∃ U I J, cellNormal_sat_l(A,R,o,Φ,Ψ,U,I,x) ∧
    correspondingPieces_sat_l(A,R,Φ,Ψ,I,D,V,Φ₀,Ψ₀,J) ∧ cellNormal_sat_l(D,V,z,Φ₀,Ψ₀,U,J,y)⟫
end

theoremₛ normal_mem (normal : CellNormal_d pairs A R o Φ Ψ U I x) : M.mem x A := by
  obtain_dep ⟨_,_,_,_,_,_,_,m⟩ := normal
  exact m.1

include big in
theoremₛ copy_normal (normal : CellNormal_d pairs A R o Φ Ψ U I x)
    (copy : ∀ u a, ent u a Ψ → ∃ b, M.mem b D ∧ ent u b Ψ₀) (Φ₀ : M.Domain) :
    ∃ y, M.mem y D ∧ MatchingCells_d pairs A R o Φ Ψ D V z Φ₀ Ψ₀ x y := by
  obtainₛ J,cut := ⟪y ∈ D | ∃ i ∈ I, ∃ p L,
    cellPiece_sat_l(A,R,Φ,Ψ,p,L,i) ∧ cellPiece_sat_l(D,V,Φ₀,Ψ₀,p,L,y)⟫ using pairs
  obtain_dep ⟨a,_,_,ua,_⟩ := normal.2
  obtain_dep ⟨b,hb,ub⟩ := copy _ _ ua
  obtain_dep ⟨u,sup⟩ := big.sup J (fun _ h => ((cut _).mp h).1)
  obtain_dep ⟨n,neg⟩ := big.imp _ _ sup.1 big.bot_mem
  obtain_dep ⟨y,m⟩ := big.meet _ _ hb neg.1
  refine ⟨y,m.1,U,I,J,normal,cut,?_,b,u,n,ub,sup,neg,m⟩
  intro i h
  obtain_dep ⟨_,_,_,p,L,_,piece⟩ := (cut _).mp h
  exact ⟨p,L,piece⟩

include alg pos ga cells in
theoremₛ normal_read
    (normal : CellNormal_d pairs A R o Φ Ψ U I x) :
    ∃ a, ent U a Ψ ∧ (α₀ x ↔ α₀ a ∧ ¬ ∃ d, M.mem d I ∧ α₀ d) := by
  obtain_dep ⟨pieces,a,u,n,ua,sup,neg,m⟩ := normal
  have sub : M.MemberSubset I A := by
    intro d dh
    obtain_dep ⟨_,_,_,_,_,_,md⟩ := pieces d dh
    exact md.1
  refine ⟨a,ua,?_⟩
  rw [hit_meet Z alg pos ga (cells _ _ ua) neg.1 m,hit_neg Z alg pos ga sup.1 neg,
    hit_join Z alg pos ga sub sup]
  exact and_congr Iff.rfl
    (not_congr ⟨fun ⟨d,h,k⟩ => ⟨d,k,h⟩,fun ⟨d,k,h⟩ => ⟨d,h,k⟩⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
