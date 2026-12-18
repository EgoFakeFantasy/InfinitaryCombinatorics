import DenseSpectrum
import DenseBounding

/-! Strict towers in the object language. Taking first occurrences modulo finite
turns a decreasing sequence into a strict tower if it has no pseudointersection. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F

section
variable (I : kpair_convention_l.Interpretation M)

/-- A strict tower. The well order is presented on a subset of an ordinal.
We minimize the cardinality of the range, independently of the presentation. -/
set_predicate Tower_d / tower_m (w S) in M using I :=
  ⟪(∀ A ∈ S, sp_inf_sat_l(w,A)) ∧ (¬ ∃ X, sp_pseudo_sat_l(w,S,X)) ∧
    ∃ α D F, Formula.satisfies_isOrdinal_iff(α) ∧ D ⊆ α ∧
      Formula.satisfies_isFunctionFromTo_iff(F,D,S) ∧ (∀ A ∈ S, ∃ i ∈ D, entry_sat_l(i,A,F)) ∧
      ∀ i j A B, i ∈ j → entry_sat_l(i,A,F) → entry_sat_l(j,B,F) →
        fe_subset_sat_l(w,B,A) ∧ ¬ fe_subset_sat_l(w,A,B)⟫

set_predicate TAt_d / tAt_m (w p) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(p) ∧
    (∃ S, Formula.satisfies_cardinalLessOrEqual_iff(S,p) ∧ Tower_d(w,S)) ∧
    ∀ μ ∈ p, ∀ S, Formula.satisfies_cardinalLessOrEqual_iff(S,μ) → ¬ Tower_d(w,S)⟫

private set_predicate Drop_d / drop_m (w F i) in M using I :=
  ⟪∀ j ∈ i, ∀ A B, entry_sat_l(j,A,F) → entry_sat_l(i,B,F) → ¬ fe_subset_sat_l(w,A,B)⟫
end

theoremₛ below (hw : M.IsOmega w) (sub : M.MemberSubset A B) : fe A B := by
  obtain_dep ⟨o,emp,_⟩ := hw.1.1
  exact ⟨o,ZF.finite_empty_l pairs zf hw emp,fun x hx => .inl (sub x hx)⟩

theoremₛ reflexive (hw : M.IsOmega w) (A : M.Domain) : fe A A := below Z hw (fun _ => id)

theoremₛ centered (hw : M.IsOmega w) (tower : Tower_d pairs w S) :
    Sp_p_witness_d pairs w S := by
  obtain_dep ⟨sets,no,α,D,F,wo,sub,fn,onto,strict⟩ := tower
  have chain A (aS : M.mem A S) B (bS : M.mem B S) : fe A B ∨ fe B A := by
    obtain_dep ⟨i,hi,ia⟩ := onto A aS
    obtain_dep ⟨j,hj,jb⟩ := onto B bS
    rcases wo.compare_eq_l Z.1 (sub i hi) (sub j hj) with rfl | lt | gt
    · exact .inl (fn.1.2 _ A B ia jb ▸ reflexive Z hw A)
    · exact .inr (strict i j A B lt ia jb).1
    exact .inl (strict j i B A gt jb ia).1
  obtain_dep ⟨U,uf,_,su,free,_⟩ := fi_almost_chain_filter_l pairs zf hw sets chain
  exact ⟨sets,fun E ⟨V,vs,vf,ve⟩ =>
    free E (fi_filter_finite_meet_l pairs zf hw uf vf (fun x hx => su x (vs x hx)) ve),no⟩

/-- The closure property used in the argument by contradiction. -/
def Closed (I : kpair_convention_l.Interpretation M) (w p : M.Domain) : Prop :=
  ∀ S, M.CardinalLessOrEqual I S p → ¬ Tower_d I w S

theoremₛ lower (hw : M.IsOmega w) (po : ord p) (closed : Closed pairs w p)
    (ao : ord α) (size : card α p) (sq : seq F α)
    (sets : ∀ i A, ent i A F → inf A)
    (down : ∀ i j A B, M.mem i j → ent i A F → ent j B F → fe B A) :
    ∃ X, inf X ∧ ∀ i A, ent i A F → fe X A := by
  obtainₛ D,read := ⟪i ∈ α | Drop_d(w,F,i)⟫ using pairs
  have sub : M.MemberSubset D α := fun i hi => ((read i).mp hi).1
  obtainₛ G,cut := ⟪F ↾ D⟫ using pairs
  have fn := cut.isSetFunction sq.1
  have dom := cut.isDomainOf sq.2 sub
  obtain_dep ⟨S,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn dom
  have fs : func G D S := ⟨fn,dom,fun i hi =>
    ((dom i).mp hi).imp fun A ia => ⟨(ran A).mpr ⟨i,ia⟩,ia⟩⟩
  have onto A (ha : M.mem A S) := ((ran A).mp ha).imp fun i ia =>
    And.intro (fs.input_mem_of_pairMember ia) ia
  have cap : card S p := by
    obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zf pairs sub
    obtain_dep ⟨g,hg⟩ := size
    exact ZF.ordinal_image_bound_l pairs zf po (ZF.exists_compositionInjection zf pairs hf hg) fs onto
  have existsX : ∃ X, Sp_pseudo_d pairs w S X := by
    apply Classical.byContradiction
    intro no
    apply closed S cap
    refine ⟨?_,no,α,D,G,ao,sub,fs,onto,?_⟩
    · intro A ha
      obtain_dep ⟨i,_,ia⟩ := onto A ha
      exact sets i A ((cut.2 i A).mp ia).2
    intro i j A B lt ia jb
    have a := ((cut.2 i A).mp ia).2
    obtain ⟨jd,b⟩ := (cut.2 j B).mp jb
    exact ⟨down i j A B lt a b,((read j).mp jd).2 i lt A B a b⟩
  obtain_dep ⟨X,hx,low⟩ := existsX
  refine ⟨X,hx,?_⟩
  intro i A ia
  obtainₛ U,hit := ⟪j ∈ α | ∃ B, entry_sat_l(j,B,F) ∧ fe_subset_sat_l(w,B,A)⟫ using pairs
  have ui := (hit i).mpr ⟨(sq.2 i).mpr ⟨A,ia⟩,A,ia,reflexive Z hw A⟩
  obtain_dep ⟨j,hj,min⟩ := KP.mem_minimal_exists_d kp ⟨i,ui⟩
  obtain_dep ⟨ja,B,jb,ba⟩ := (hit j).mp hj
  have jd : M.mem j D := by
    apply (read j).mpr
    refine ⟨ja,?_⟩
    intro k kj C E kc je ce
    have eq := sq.1.2 j E B je jb
    subst E
    exact min k ((hit k).mpr ⟨ao.transitive j ja k kj,C,kc,fe_subset_trans_l pairs zf hw ce ba⟩) kj
  exact fe_subset_trans_l pairs zf hw (low B ((ran B).mpr ⟨j,(cut.2 j B).mpr ⟨jd,jb⟩⟩)) ba

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
