import RandomPositive

/-! Single-step preservation of positive outer measure in the forcing language. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomPreservation
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

variable (I : kpair_convention_l.Interpretation M) (L : BinarySchema 1) in
set_predicate Step_d / step_m () bound in M using I, L :=
  ⟪∀ w X A T b u y, Formula.satisfies_isOmega_iff(w) → positive_sat_l(w,X) →
    (Miller.poset_sat_l(w,A,T,b) ∨ TreeFactor.treeOrder_sat_l(w,A,T,b)) →
    check_sat_l(b,w,u) → check_sat_l(b,X,y) →
    force_all_anchor_sat_l[⟨positive_m (.bound 1) .newest,positive_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[y,u],A,T,A)⟫

noncomputable def step : Sentence := ⟨step_m Laver.test,step_m_freeClosed Laver.test⟩

theoremₛ tree_order (hw : M.IsOmega w)
    (kind : Miller.Poset_d pairs w A T b ∨ TreeFactor.TreeOrder_d (M := M) Laver.test w A T b) :
    Cond_order_d M A T A ∧ Top_d (M := M) A T b := by
  rcases kind with m | l
  · obtain ⟨pre,base⟩ := Miller.order_top Z hw m
    exact ⟨⟨pre.1,pre.2,fun a _ h => (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) A
      ((m.2.2.2 a A).mp h).2.1).elim⟩,base⟩
  let ρ := (((Definable.nilEnv w).push T).push A).push b
  have sat := (TreeFactor.formula_iff Z Laver.test ρ).mpr ⟨w,hw,l⟩
  obtain ⟨pre,base⟩ := Laver.ordered.valid M Z ρ sat
  exact ⟨⟨pre.1,pre.2,fun a _ h => (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) A
    ((l.2.2.2 a A).mp h).2.1).elim⟩,base⟩

/-- Every old positive set remains positive after one Miller or Laver
step. Both the power set of ω and the null ideal are recomputed. -/
theoremₛ derives_step : Derives ZFC step := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (step_sat_l (pairing C) Laver.test C.1 η).mpr
  intro w X A T b u y hw pos kind cw cx p hp nz
  have criterion := realizes_treeLaw C w A T b hw kind
  obtain ⟨O,top⟩ := tree_order C hw kind
  have z := ZFC.models_zf_l C
  have nw := check_name_l N (check_range_l N z) top.1 cw
  have nx := check_name_l N (check_range_l N z) top.1 cx
  apply forces_countable_l O z enum onto schema.code.erase schema.code.closed
    (⟨Surface.sp_cons y (Surface.sp_cons u Fin.elim0),fun _ => A⟩ : Env N 2)
    (Fin.cases nx (Fin.cases nw (fun i => Fin.elim0 i))) hp nz
  intro G gen gp ξ val
  have gb := gen.upward p b gp top.1 (top.2 p hp)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l O z gen gb
  have ez := preserves_zfc_l O C gen
  have ew : ξ.bound 1 = e w := qval_unique_l (val 1) (chk w u cw)
  have ex : ξ.bound 0 = e X := qval_unique_l (val 0) (chk X y cx)
  apply (read _ ez ξ).mpr
  rw [ew,ex]
  exact preserves C hw criterion pos O gen gb ez e chk all inj

end RandomPreservation
end InfinitaryCombinatorics.CountableSupport
