import DenseCone

/-! The groupwise density number on the internal natural numbers. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Groupwise
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q U V N d γ α β T v x y u c e r h l μ δ C : M.Domain}

section
variable (M : Structure.{u})

/-- X is the set of endpoints of an interval partition. We may
take a longer interval of X, since it contains a whole adjacent block. -/
set_predicate ContainsBlocks_d / containsBlocks_m (w X Y) in M :=
  ⟪∀ n ∈ w, ∃ a ∈ X, ∃ b ∈ X, n ∈ a ∧ a ∈ b ∧ ∀ t ∈ b, t ∉ a → t ∈ Y⟫

end

section
variable (I : kpair_convention_l.Interpretation M)

/-- Downward closure modulo finite sets lets us replace a superset
of infinitely many blocks by their exact union. -/
set_predicate Dense_d / dense_m (w D) in M using I :=
  ⟪(∀ X ∈ D, sp_inf_sat_l(w,X)) ∧
    (∀ X ∈ D, ∀ Y, sp_inf_sat_l(w,Y) → fe_subset_sat_l(w,Y,X) → Y ∈ D) ∧
    ∀ X, sp_inf_sat_l(w,X) → ∃ Y ∈ D, containsBlocks_sat_l(w,X,Y)⟫

set_predicate Witness_d / witness_m (w F) in M using I :=
  ⟪(∀ D ∈ F, dense_sat_l(w,D)) ∧ ¬ ∃ X, sp_inf_sat_l(w,X) ∧ ∀ D ∈ F, X ∈ D⟫

set_predicate GAt_d / gAt_m (w g) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(g) ∧
    (∃ F, Formula.satisfies_cardinalLessOrEqual_iff(F,g) ∧ witness_sat_l(w,F)) ∧
    ∀ μ ∈ g, ∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,μ) → ¬ witness_sat_l(w,F)⟫

end

theoremₛ downward (hw : M.IsOmega w) (big : Sp_inf_d pairs w X) (sub : M.MemberSubset X Y) :
    Fe_subset_d pairs w X Y := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  exact (fe_subset_tail_l pairs zf hw big.1).mpr ⟨o,ho,fun x hx _ => sub x hx⟩

/-- The left endpoints belonging to a member of D are unbounded. -/
theoremₛ dense_open (hw : M.IsOmega w) (dense : Dense_d pairs w D) : Sp_dense_d pairs w D := by
  refine ⟨dense.1,?_,dense.2.1⟩
  intro X big
  obtain_dep ⟨Y,hy,blocks⟩ := dense.2.2 X big
  obtainₛ A,mem := ⟪a ∈ X | a ∈ Y⟫
  have hi : Sp_inf_d pairs w A := by
    apply (Cone.infinite Z hw).mpr
    refine ⟨fun a ha => big.1 a ((mem a).mp ha).1,fun n hn => ?_⟩
    obtain_dep ⟨a,ha,b,_,na,ab,hit⟩ := blocks n hn
    exact ⟨a,(mem a).mpr ⟨ha,hit a ab (KP.mem_irrefl_d kp a)⟩,na⟩
  exact ⟨A,dense.2.1 Y hy A hi (downward Z hw hi fun a ha => ((mem a).mp ha).2),
    downward Z hw hi fun a ha => ((mem a).mp ha).1⟩

theoremₛ h_le_g (hw : M.IsOmega w) (ha : HAt_d pairs w h) (ga : GAt_d pairs w g) :
    h = g ∨ M.mem h g := by
  rcases KP.ordinal_trichotomy_l kp ha.1.1 ga.1.1 with e | lt | lt
  · exact .inl e
  · exact .inr lt
  obtain_dep ⟨F,cap,dense,no⟩ := ga.2.1
  exact (ha.2.2 g lt F cap (missed Z hw ⟨fun D hd => dense_open Z hw (dense D hd),no⟩)).elim

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport
