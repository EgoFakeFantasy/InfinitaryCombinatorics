import InfinitaryCombinatorics.InnerModel.Guessing.CCC.LocalTruth
import InfinitaryCombinatorics.InnerModel.Guessing.CCC.JointTargets

/-! # Forcing the negative principles at the original ordinals

The forcing criterion uses an internal counterexample argument.
The resulting closed sentence has no generic predicate, countability
hypothesis on the universe, or external well-foundedness requirement.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

private def names : Fin 5 → Term 14 :=
  fun i => Term.bound ([9,10,11,12,13].get i)

private theoremₛ named_closed : ∀ i, (names i).freeSupport = [] := fun _ => rfl

/-- A negative G target yields both negative targets in the extension.
Only the implication from Pr to G is needed here. -/
private theoremₛ target_of_not_g (C : M.Models ZFC) (pr : Bool) {w χ μ ν d : M.Domain}
    (h : Target (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) false w χ μ ν d) :
    Target (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) pr w χ μ ν d := by
  cases pr
  · exact h
  obtain ⟨hw,wc,cc,next,_,_⟩ := h.1
  have ci := subset_le C (cc.1.transitive w wc)
  have reg := ZFC.hartogs_regular_l _ C hw ⟨cc,ci⟩ next
  have wm := (next.2 w (hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l C)))).mpr ci
  exact ⟨h.1,fun p => h.2 (g_of_pr C hw wm reg p)⟩

private theoremₛ local_read (pr : Bool) (Z : M.Models ZF) (C : M.Models ZFC)
    (η : Env M 14) (O : Cond_order_d M (η.bound 5) (η.bound 6) (η.bound 7))
    (data : Formula.satisfies η (input_m false))
    {U : M.Domain → Prop} (g : Generic_d M (η.bound 5) (η.bound 6) (η.bound 7) U)
    (hp : U (η.bound 8))
    (ξ : Env (extension_l M Z (η.bound 5) (η.bound 6) (η.bound 7) U) 5)
    (values : ∀ i, Qval_d M (η.bound 5) (η.bound 6) (η.bound 7) U
      ((names i).eval η) (ξ.bound i)) :
    Formula.satisfies ξ (target_m pr) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨params,hc,ck,bad⟩ := (input_sat_l I false Z.1 η).mp data
  obtain_dep ⟨j,check,_⟩ := check_ground O C g hp
  let E := extension_l M Z (η.bound 5) (η.bound 6) (η.bound 7) U
  let ζ : Env E 5 := ⟨fun i => j.val (η.bound ([0,1,2,3,4].get i)),fun _ => j.val (η.bound 8)⟩
  have equal : ζ.bound = ξ.bound := by
    apply funext
    exact Fin.cases (qval_unique_l (check _ _ ck.1) (values 0))
      (Fin.cases (qval_unique_l (check _ _ ck.2.1) (values 1))
        (Fin.cases (qval_unique_l (check _ _ ck.2.2.1) (values 2))
          (Fin.cases (qval_unique_l (check _ _ ck.2.2.2.1) (values 3))
            (Fin.cases (qval_unique_l (check _ _ ck.2.2.2.2) (values 4)) (fun i => Fin.elim0 i)))))
  apply (Formula.closed_env_l _ (target_m_freeClosed pr) equal).mp
  have D := preserves_zfc_l O C g
  exact (target_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l D))) pr D.1 ζ).mpr
    (target_of_not_g D pr (local_target O C g false params hc hp j check bad))

theoremₛ forcesLocal_iff (Z : M.Models ZF) (pr : Bool) :
    M.SatisfiesSentence (forcesLocal pr) ↔ ForcesLocal (kp_pair_l (ZF.modelsKP Z)) pr := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed (forcesLocal pr) f).symm.trans
    (forcesLocal_sat_l (kp_pair_l (ZF.modelsKP Z)) pr Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ forcesPrAt_iff (Z : M.Models ZF) :
    M.SatisfiesSentence forcesPrAt ↔ ForcesPrAt (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed forcesPrAt f).symm.trans
    (forcesPrAt_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Starting with failure of G avoids any ground meeting hypothesis.
The five check names are the same for both choices of target. -/
theoremₛ forces_both_of_not_g {w χ μ ν d : M.Domain}
    (params : Parameters I w χ μ ν d) (bad : ¬ ObjectG I w ν μ) :
    ForcesBothAt I w χ μ ν d := by
  intro B R z O hc p pb ne
  obtain_dep ⟨a,ha,na,_⟩ := zf_check_l M Z pb w
  obtain_dep ⟨c,hc',nc,_⟩ := zf_check_l M Z pb χ
  obtain_dep ⟨m,hm,nm,_⟩ := zf_check_l M Z pb μ
  obtain_dep ⟨n,hn,nn,_⟩ := zf_check_l M Z pb ν
  obtain_dep ⟨e,he,ne',_⟩ := zf_check_l M Z pb d
  refine ⟨a,c,m,n,e,⟨ha,hc',hm,hn,he⟩,?_⟩
  let ρ : Env M 14 := ⟨fun i => [w,χ,μ,ν,d,B,R,z,p,a,c,m,n,e].get i,fun _ => B⟩
  have raw : Formula.satisfies ρ (input_m false) :=
    (input_sat_l I false Z.1 ρ).mpr ⟨params,hc,⟨ha,hc',hm,hn,he⟩,bad⟩
  have named : ∀ i, Name_d M B ((names i).eval ρ) :=
    Fin.cases na (Fin.cases nc (Fin.cases nm (Fin.cases nn (Fin.cases ne' (fun i => Fin.elim0 i)))))
  apply (checked_both_iff Z B R z p a c m n e).mpr
  intro pr
  have force := forces_of_countable_generics_l (Γ := ZFC)
    (target_m pr) (target_m_freeClosed pr) (input_m false) (input_m_freeClosed false)
    names (.bound 5) (.bound 6) (.bound 7) (.bound 8) named_closed rfl rfl rfl rfl
    (fun N Z' h' _ η O' _ _ _ data _ g hp ξ values =>
      local_read pr Z' h' η O' data g hp ξ values)
    Z C ρ O named pb ne raw
  apply (forces_env_l Z.1 (target_m pr) (target_m_freeClosed pr) _ _ ?_ p).mp force
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (fun i => Fin.elim0 i)))))

theoremₛ forces_local_of_not_g (pr : Bool) {w χ μ ν d : M.Domain}
    (params : Parameters I w χ μ ν d) (bad : ¬ ObjectG I w ν μ) :
    ForcesAt I pr w χ μ ν d :=
  (forces_both_of_not_g C params bad).single pr

theoremₛ forces_local_at (pr : Bool) {w χ μ ν d : M.Domain}
    (params : Parameters I w χ μ ν d)
    (bad : if pr then HasMeeting I w ν χ ∧ ¬ LocalPr I w μ ν else ¬ ObjectG I w ν μ) :
    ForcesAt I pr w χ μ ν d := by
  apply forces_local_of_not_g C pr params
  cases pr
  · exact bad
  obtain ⟨hw,wc,cc,next,one,_⟩ := params
  exact fun g => bad.2 (pr_of_g C hw wc cc next one bad.1 g)

theoremₛ forces_local (pr : Bool) (law : pr = true → MeetingLaw I) : ForcesLocal I pr := by
  intro w χ μ ν d params bad
  apply forces_local_at C pr params
  cases pr
  · exact bad
  exact ⟨law rfl w ν χ params.1 params.2.2.2.2.1 ⟨params.2.2.1,params.2.1⟩,bad⟩

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
