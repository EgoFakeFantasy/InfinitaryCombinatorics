import Formalizations.UniversalNull.StandardWorld

/-! Every finite list of row constraints on an internal product
relation can be imposed inside the model. In particular a test of
recursion at a standard integer only needs a finite initial graph. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

variable {M : Structure.{u}}

theoremₛ full_rows (Z : M.Models ZFC) (A D : M.Domain) :
    ∃ R, ∀ i, M.mem i A → ∀ y, M.mem y D → EdgeRel_d M R i y := by
  obtainₛ R,p := ⟪A ×ₖ D⟫
  refine ⟨R,fun i hi y hy => ?_⟩
  obtain ⟨b,k⟩ := (kpair_interpretation_l M Z.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))).total i y
  exact ⟨b,(p b).mpr ⟨i,hi,y,hy,k⟩,k⟩

theoremₛ restrict_row (Z : M.Models ZFC) (R a b : M.Domain) :
    ∃ S, ∀ i y, EdgeRel_d M S i y ↔ EdgeRel_d M R i y ∧ (i = a → y = b) := by
  obtainₛ S,e := ⟪p ∈ R | ∃ x v, kpair_sat_l(p,x,v) ∧ (x = a → v = b)⟫
  refine ⟨S,fun i y => ?_⟩
  constructor
  · rintro ⟨p,m,k⟩
    obtain ⟨h,x,v,l,f⟩ := (e p).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ k l
    exact ⟨⟨p,h,k⟩,f⟩
  rintro ⟨⟨p,h,k⟩,f⟩
  exact ⟨p,(e p).mpr ⟨h,i,y,k,f⟩,k⟩

variable (U : StandardWorld.{u})

theorem StandardWorld.finite_rows (D : U.model.Domain) (f : ℕ → U.model.Domain) (n : ℕ) :
    ∃ R, ∀ i : ℕ, ∀ y, U.model.mem y D →
      (EdgeRel_d U.model R (U.nat i) y ↔ (i < n → y = f i)) := by
  induction n with
  | zero =>
    obtain ⟨R,k⟩ := full_rows U.zfc U.w D
    exact ⟨R,fun i y h => ⟨fun _ l => (Nat.not_lt_zero _ l).elim,
      fun _ => k _ (U.check_mem _) _ h⟩⟩
  | succ n ih =>
    obtain ⟨R,k⟩ := ih
    obtain ⟨S,e⟩ := restrict_row U.zfc R (U.nat n) (f n)
    refine ⟨S,fun i y h => ?_⟩
    rw [e,k i y h,U.check_injective.eq_iff]
    constructor
    · rintro ⟨a,b⟩ l
      rcases (Nat.lt_succ_iff.mp l).eq_or_lt with rfl|t
      · exact b rfl
      exact a t
    intro g
    exact ⟨fun l => g (by omega),by rintro rfl; exact g (Nat.lt_succ_self _)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
