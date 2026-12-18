import RandomPositiveStep
import SplitReaders

/-! Recognizing preservation of a random point by an internal forcing formula. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω

/-- Randomness over the actual lifted hull, with the very same real,
alphabet, and partition at every level. -/
def Lift (w b B R N E J x : M.Domain) (Ω : M.Domain → Prop)
    (z : (extension_l M zf B R B Ω).Models ZFC) : Prop :=
  let L := extension_l M zf B R B Ω
  ∀ e : M.Domain → L.Domain, (∀ a t, Check_d M b a t → Qval_d M B R B Ω t (e a)) →
    ∀ Y, (∀ y, L.mem y Y ↔ Ng_mem_d M B R B Ω N y) →
      Passes_d (pairing z) (e w) (e E) (e J) Y (e x)

def Master (w b B R N E J x m : M.Domain) : Prop :=
  ∀ Ω, Generic_d M B R B Ω → Ω m → ∀ z, Lift Z w b B R N E J x Ω z

noncomputable def test : Formula 1 5 :=
  passes_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

theorem test_closed : test.FreeClosed := passes_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl

/-- This internal predicate is used for induction over the model's
own ordinals, including those with nonstandard predecessors. -/
theoremₛ master_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (hm : M.mem m B)
    (cw : Check_d M b w u) (ce : Check_d M b E v)
    (cj : Check_d M b J j) (cx : Check_d M b x y) :
    Master Z w b B R N E J x m ↔ ∃ μ, Ng_name_d M B N μ ∧
      Forces_d M B R B test ((((((Definable.nilEnv b).push u).push v).push j).push μ).push y) m := by
  constructor
  · intro good
    obtain_dep ⟨μ,nh⟩ := ng_name_exists_l M zf B N
    refine ⟨μ,nh,?_⟩
    have nw := check_name_l M (check_range_l M zf) row.base cw
    have ne := check_name_l M (check_range_l M zf) row.base ce
    have nj := check_name_l M (check_range_l M zf) row.base cj
    have nx := check_name_l M (check_range_l M zf) row.base cx
    apply forces_countable_l row.order zf enum onto test test_closed _
      (Fin.cases nx (Fin.cases nh.1 (Fin.cases nj (Fin.cases ne (Fin.cases nw
        (fun i => Fin.elim0 i)))))) hm (fun h => KP.mem_irrefl_d kp B (h ▸ hm))
    intro U gen gm η val
    obtain_dep ⟨e,chk,_,_⟩ := check_map_l row.order zf gen (gen.upward m b gm row.base (row.top m hm))
    have ez := preserves_zfc_l row.order Z gen
    have ew : η.bound 4 = e w := qval_unique_l (val 4) (chk w u cw)
    have ee : η.bound 3 = e E := qval_unique_l (val 3) (chk E v ce)
    have ej : η.bound 2 = e J := qval_unique_l (val 2) (chk J j cj)
    have ex : η.bound 0 = e x := qval_unique_l (val 0) (chk x y cx)
    apply (passes_sat_l (pairing ez) ez.1 η (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest).mpr
    change Passes_d (pairing ez) (η.bound 4) (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0)
    rw [ew,ee,ej,ex]
    exact good U gen gm ez e chk _ (ng_value_l row.order zf gen nh (val 1))
  rintro ⟨μ,nh,forced⟩ U gen gm ez
  intro e chk Y ng
  obtain_dep ⟨Y',vy⟩ := name_value_l (R := R) (z := B) (U := U) nh.1
  have eq : Y' = Y := ez.1.eq_of_same_members _ _
    (fun a => (ng_value_l row.order zf gen nh vy a).trans (ng a).symm)
  subst Y'
  let η := (((((Definable.nilEnv Y).push (e w)).push (e E)).push (e J)).push Y).push (e x)
  have sat := (forcing_closed_truth_l zf row.order gen test test_closed
    ((((((Definable.nilEnv b).push u).push v).push j).push μ).push y) η
    (Fin.cases (chk x y cx) (Fin.cases vy (Fin.cases (chk J j cj)
      (Fin.cases (chk E v ce) (Fin.cases (chk w u cw) (fun i => Fin.elim0 i))))))).mp
      ⟨m,gm,forced⟩
  exact (passes_sat_l (pairing ez) ez.1 η (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest).mp sat

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
