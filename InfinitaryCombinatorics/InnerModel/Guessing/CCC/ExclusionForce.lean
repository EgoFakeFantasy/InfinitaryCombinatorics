import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Exclusions

/-!
# Every positive condition forces one joint exclusion formula

Use the original input with the local meeting family, obtained from
the countable cover law. The same law is preserved in the extension,
where it applies to new candidates for W, lists and ladders.
-/
noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.Jensen.Width InfinitaryCombinatorics.Jensen.Square
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

attribute [local simp] exclusions_m_freeClosed in
set_predicate ForcesExclusionsAt / forcesExclusionsAt_m (w χ μ ν d) in M
    using I, (5 : Nat), exclusions_m, exclusions_m_freeClosed :=
  ⟪∀ B R z, cond_order_sat_l(B,R,z) → ccc_sat_l(w,B,R,z) →
    ∀ p ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) →
    ∃ a c m n e, Checks(p,w,χ,μ,ν,d,a,c,m,n,e) ∧
      force_at_anchor_sat_l(rowₛ[a,c,m,n,e] ,B,R,z,p,B)⟫

set_predicate ForcesExclusions / forcesExclusions_m () in M using I :=
  ⟪∀ w χ μ ν d, Parameters(w,χ,μ,ν,d) → ¬ LocalPr(w,μ,ν) →
    ForcesExclusionsAt(w,χ,μ,ν,d)⟫

end

def forcesExclusions : Sentence := ⟨forcesExclusions_m,forcesExclusions_m_freeClosed⟩

theoremₛ forcesExclusions_iff (Z : M.Models ZF) :
    M.SatisfiesSentence forcesExclusions ↔ ForcesExclusions (pairs Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed forcesExclusions f).symm.trans
    (forcesExclusions_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

private def checkRow : Fin 5 → Term 14 :=
  fun i => Term.bound ([9,10,11,12,13].get i)

private theoremₛ read_exclusions (Z : M.Models ZF) (C : M.Models ZFC)
    (law : CountableLaw (pairs Z))
    (η : Env M 14) (O : Cond_order_d M (η.bound 5) (η.bound 6) (η.bound 7))
    (data : Formula.satisfies η (input_m true))
    {U : M.Domain → Prop} (g : Generic_d M (η.bound 5) (η.bound 6) (η.bound 7) U)
    (hp : U (η.bound 8))
    (ξ : Env (extension_l M Z (η.bound 5) (η.bound 6) (η.bound 7) U) 5)
    (values : ∀ i, Qval_d M (η.bound 5) (η.bound 6) (η.bound 7) U
      ((checkRow i).eval η) (ξ.bound i)) :
    Formula.satisfies ξ exclusions_m := by
  obtain ⟨params,hc,ck,bad⟩ := (input_sat_l (pairs Z) true Z.1 η).mp data
  obtain_dep ⟨j,check,_⟩ := check_ground O C g hp
  have D := preserves_zfc_l O C g
  have preserved := preserve_countable O C g params.1 hc hp law
  have target := local_target O C g true params hc hp j check bad
  apply (exclusions_sat_l (ZFC.models_zf_l D) ξ).mpr
  rw [qval_unique_l (values 0) (check _ _ ck.1),
    qval_unique_l (values 1) (check _ _ ck.2.1),
    qval_unique_l (values 2) (check _ _ ck.2.2.1),
    qval_unique_l (values 3) (check _ _ ck.2.2.2.1),
    qval_unique_l (values 4) (check _ _ ck.2.2.2.2)]
  exact exclusions_of_countable D preserved target.1 target.2

theoremₛ force_exclusions (C : M.Models ZFC) (law : CountableLaw (pairs (ZFC.models_zf_l C))) :
    ForcesExclusions (pairs (ZFC.models_zf_l C)) := by
  let Z := ZFC.models_zf_l C
  let Γ := SetTheory.Theory.insert countableFormula ZFC
  have models : M.Models Γ := by
    refine ⟨Z.1,?_⟩
    rintro s (rfl | h)
    · exact (countable_iff Z).mpr law
    exact C.2 s h
  intro w χ μ ν d params bad B R z O hc p pb ne
  have meet := meeting_of_countable C law w ν χ params.1 params.2.2.2.2.1
    ⟨params.2.2.1,params.2.1⟩
  obtain_dep ⟨a,ha,na,_⟩ := zf_check_l M Z pb w
  obtain_dep ⟨c,hc',nc,_⟩ := zf_check_l M Z pb χ
  obtain_dep ⟨m,hm,nm,_⟩ := zf_check_l M Z pb μ
  obtain_dep ⟨n,hn,nn,_⟩ := zf_check_l M Z pb ν
  obtain_dep ⟨e,he,ne',_⟩ := zf_check_l M Z pb d
  refine ⟨a,c,m,n,e,⟨ha,hc',hm,hn,he⟩,?_⟩
  let ρ : Env M 14 := ⟨fun i => [w,χ,μ,ν,d,B,R,z,p,a,c,m,n,e].get i,fun _ => B⟩
  have raw : Formula.satisfies ρ (input_m true) :=
    (input_sat_l (pairs Z) true Z.1 ρ).mpr ⟨params,hc,⟨ha,hc',hm,hn,he⟩,meet,bad⟩
  have named : ∀ i, Name_d M B ((checkRow i).eval ρ) :=
    Fin.cases na (Fin.cases nc (Fin.cases nm (Fin.cases nn (Fin.cases ne' (fun i => Fin.elim0 i)))))
  have force := forces_of_countable_generics_l (Γ := Γ)
    exclusions_m exclusions_m_freeClosed (input_m true) (input_m_freeClosed true)
    checkRow (.bound 5) (.bound 6) (.bound 7) (.bound 8) (fun _ => rfl) rfl rfl rfl rfl
    (fun _ Z' h _ η O' _ _ _ data _ g hp ξ values =>
      read_exclusions Z' ⟨h.1,fun s hs => h.2 s (.inr hs)⟩
        ((countable_iff Z').mp (h.2 _ (.inl rfl))) η O' data g hp ξ values)
    Z models ρ O named pb ne raw
  apply (forces_env_l Z.1 exclusions_m exclusions_m_freeClosed _ _ ?_ p).mp force
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (fun i => Fin.elim0 i)))))

theoremₛ countable_exclusions_derives :
    Derives ZFC (implication countableFormula forcesExclusions) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff,countable_iff Z,forcesExclusions_iff Z]
  exact force_exclusions C

theoremₛ inclusion_exclusions_derives :
    Derives ZFC (implication inclusion forcesExclusions) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff]
  exact fun law => (implication_iff _ _).mp
    (FirstOrderSemantics.sound_l C countable_exclusions_derives)
    ((implication_iff _ _).mp (FirstOrderSemantics.sound_l C inclusion_countable_derives) law)

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
