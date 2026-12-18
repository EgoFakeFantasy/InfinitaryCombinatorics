import PPointSchedule

/-! Diagonalize the schedule of all earlier choices, without external enumerations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace PPoint
open RowQuotient
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}

include Z in
/-- At arbitrarily late cutoffs one base member has its entire
remaining tail inside all the possible continuation sets of that batch. -/
theoremₛ batch_diagonal (hw : M.IsOmega w) (base : PBase_d pairs w D)
    (fn : M.IsSetFunctionFromTo pairs G Q D) (plan : Schedule pairs w Q V H G p F) :
    ∃ Y, M.mem Y D ∧ ∀ i, M.mem i w → ∃ n, M.mem n w ∧ M.mem i n ∧
      ∀ E q X, Entry_d M n E F → M.mem q E → Entry_d M q X G →
        ∀ x, M.mem x Y → ¬ M.mem x n → M.mem x X := by
  obtainₛ W,un := ⟪w ∪ D⟫
  obtainₛ J,graph,rel := ⟪n,X ∈ W | ∃ E q, entry_sat_l(n,E,F) ∧ q ∈ E ∧ entry_sat_l(q,X,G)⟫
    using pairs
  have levels : Levels M w D J := by
    apply finite_levels Z hw base
    intro n hn
    obtain_dep ⟨E,ne⟩ := plan.row n hn
    obtain ⟨eq,fin⟩ := plan.finite n E ne
    obtain_dep ⟨f,rest⟩ := ZF.exists_restriction zf pairs G E
    have fe := rest.isSetFunctionFromTo fn eq
    obtain_dep ⟨L,ran⟩ := ZF.exists_range_of_setFunction zf pairs fe.1 fe.2.1
    have map : M.IsSetFunctionFromTo pairs f E L := by
      refine ⟨fe.1,fe.2.1,fun a ha => ?_⟩
      obtain_dep ⟨b,_,ab⟩ := fe.2.2 a ha
      exact ⟨b,(ran b).mpr ⟨a,ab⟩,ab⟩
    refine ⟨L,ZF.finite_image_l pairs zf hw fin map ?_,?_,?_⟩
    · intro b hb
      obtain_dep ⟨a,ab⟩ := (ran b).mp hb
      exact ⟨a,fe.input_mem_of_pairMember ab,ab⟩
    · intro b hb
      obtain_dep ⟨a,ab⟩ := (ran b).mp hb
      exact fe.output_mem_of_pairMember ab
    intro X _ nx
    obtain_dep ⟨_,_,A,q,na,qa,qx⟩ := (rel n X).mp nx
    have same := plan.unique n A E na ne
    subst A
    exact (ran X).mpr ⟨q,(rest.2 q X).mpr ⟨qa,qx⟩⟩
  obtain_dep ⟨Y,yd,diag⟩ := level_diagonal Z hw base levels
  refine ⟨Y,yd,fun i hi => ?_⟩
  obtain_dep ⟨n,hn,lt,tail⟩ := diag i hi
  refine ⟨n,hn,lt,fun E q X ne qe qx => ?_⟩
  have xd := fn.output_mem_of_pairMember qx
  exact tail X xd ((rel n X).mpr
    ⟨(un n).mpr (.inl hn),(un X).mpr (.inr xd),E,q,ne,qe,qx⟩)

end PPoint
end InfinitaryCombinatorics.CountableSupport
