import Formalizations.UniversalNull.SmallDigit
import Formalizations.UniversalNull.FiniteRequirements
import YesMetaZFC.Model.Forcing.Stage.AntichainDense

/-! A finite union of pieces of a Boolean antichain is available
in any family closed under disjoint binary joins. The pieces are
specified by forcing conditions, not by externally enumerated indices. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Packed_d / packed_m (B S z I X) in M using K₀ :=
  ⟪∀ U, state_sat_l(B,S,z,U) → X ∈ U → ∃ a ∈ I, a ∈ U ∧ entry_sat_l(a,X,S)⟫

variable (hw : M.IsOmega w) (reg : Forest.Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z)
    (eb : M.MemberSubset E B)
    (closed : ∀ X, M.mem X E → ∀ Y, M.mem Y E → BooleanZF.Meet_d pairs B S X Y z →
      ∀ T, BooleanZF.Join_d pairs B S X Y T → M.mem T E)
    (ant : YesMetaZFC.Model.Forcing.Internal.Antichain_d M B S z I)
    (ie : M.MemberSubset I E)

include alg in
theoremₛ binary_join (hx : M.mem X B) (hy : M.mem Y B) :
    ∃ T, BooleanZF.Join_d pairs B S X Y T := by
  obtainₛ A,cut := ⟪a ∈ B | a = X ∨ a = Y⟫
  obtain ⟨T,sup⟩ := alg.sup A (fun a ha => ((cut a).mp ha).1)
  have x := sup.2.1 X ((cut _).mpr ⟨hx,.inl rfl⟩)
  have y := sup.2.1 Y ((cut _).mpr ⟨hy,.inr rfl⟩)
  refine ⟨T,sup.1,?_⟩
  intro a ha
  refine ⟨fun ta => ⟨alg.order.trans _ _ _ hx sup.1 ha x ta,
    alg.order.trans _ _ _ hy sup.1 ha y ta⟩,fun h => sup.2.2 _ ha ?_⟩
  intro b hb
  exact ((cut _).mp hb).2.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)

include hw alg ant in
theoremₛ outside_packed (hx : M.mem X B) (ok : Packed_d pairs B S z I X)
    (ai : M.mem a I) (miss : ¬ ent a X S) : BooleanZF.Meet_d pairs B S X a z := by
  have ha := (ant.1 a ai).1
  obtain ⟨b,m⟩ := alg.meet X a hx ha
  suffices b = z from this ▸ m
  apply Classical.byContradiction
  intro nz
  obtain ⟨U,st,bu⟩ := state_through Z hw (Forest.finitary Z alg) m.1 nz
  obtain ⟨xu,au⟩ := (st.2.2.1 _ hx _ ha _ m).mp bu
  obtain ⟨c,ci,cu,cx⟩ := ok U st xu
  obtain ⟨d,du,da,dc⟩ := st.1.2.2.2 _ au _ cu
  have eq := ant.2 a c ai ci ⟨d,⟨st.1.1 _ du,fun e => st.1.2.1 (e ▸ du),da⟩,dc⟩
  exact miss (eq.symm ▸ cx)

include hw alg eb closed ant ie in
theoremₛ pack_add (xe : M.mem X E) (ok : Packed_d pairs B S z I X) (ai : M.mem a I) :
    ∃ Y, M.mem Y E ∧ Packed_d pairs B S z I Y ∧ ent X Y S ∧ ent a Y S := by
  have hx := eb X xe
  have ha := (ant.1 a ai).1
  by_cases ax : ent a X S
  · exact ⟨X,xe,ok,alg.order.refl _ hx,ax⟩
  obtain ⟨Y,join⟩ := binary_join Z alg hx ha
  obtain ⟨xy,ay⟩ := (join.2 Y join.1).mp (alg.order.refl _ join.1)
  refine ⟨Y,closed _ xe _ (ie _ ai) (outside_packed Z hw alg ant hx ok ai ax) _ join,?_,xy,ay⟩
  intro U st yu
  rcases (state_join Z (Forest.finitary Z alg) st hx ha join).mp yu with xu|au
  · obtain ⟨c,ci,cu,cx⟩ := ok U st xu
    exact ⟨c,ci,cu,alg.order.trans _ _ _ (ant.1 _ ci).1 hx join.1 cx xy⟩
  exact ⟨a,ai,au,ay⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
