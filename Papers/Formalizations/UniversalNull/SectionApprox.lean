import Formalizations.UniversalNull.Simultaneous
import CantorAlgebra

/-! Finite approximation in the avoidance argument. Choose the precision
before any sections or clopen lists. Two successive dyadic losses allow
the same list to be tested on different sections. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {A B S z F G I U E W K u v : M.Domain}

open CantorMass
variable {H Y C Q L : M.Domain}
section
variable (M : Structure.{u})
set_predicate Slice_d / slice_m (F i x) in M :=
  ⟪∃ X, entry_sat_l(i,X,F) ∧ x ∈ X⟫

set_predicate SectionMeet_d / sectionMeet_m (I F W X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ W ∧ ∀ i ∈ I, Slice_d(F,i,x)⟫
end

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Fits_d / fits_m (w P j I F G) in M using J :=
  ⟪∀ i ∈ I, ∃ U, CantorMass.error_sat_l(w,P,j,U) ∧
    ∀ x, x ∉ U → (slice_sat_l(F,i,x) ↔ slice_sat_l(G,i,x))⟫

set_predicate Precision_d / precision_m (w P I) in M using J :=
  ⟪∀ k ∈ w, ∃ j ∈ w, k ⊆ j ∧ ∀ F G, Fits_d(w,P,j,I,F,G) →
    ∃ U, CantorMass.error_sat_l(w,P,k,U) ∧ ∀ x, x ∉ U → ∀ i ∈ I,
      slice_sat_l(F,i,x) ↔ slice_sat_l(G,i,x)⟫

set_predicate Approx_d / approx_m (w P j F i H) in M using J :=
  ⟪CantorMass.clopen_sat_l(w,P,H) ∧ ∃ U, CantorMass.error_sat_l(w,P,j,U) ∧
    ∀ x, x ∉ U → (slice_sat_l(F,i,x) ↔ x ∈ H)⟫
end

theoremₛ finite_precision (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (fi : Finite_d pairs w I) : Precision_d pairs w P I := by
  let η := ((Definable.nilEnv w).push w).push P
  let φ : UnarySchema 2 := { code := closedₛ precision_m (.bound 2) (.bound 1) .newest }
  have read Y : φ.denote η Y ↔ Precision_d pairs w P Y :=
    readₛ precision_sat_l pairs Z.1 (η.push Y) (.bound 2) (.bound 1) .newest
  apply (read I).mp
  refine ZF.finite_ind_l pairs zf hw φ η ?_ ?_ I fi
  · intro Y empty
    apply (read Y).mpr
    intro k hk
    obtain_dep ⟨U,e,_⟩ := empty_error Z hw P k
    exact ⟨k,hk,fun _ h => h,fun _ _ _ => ⟨U,e,fun _ _ i hi => (empty i hi).elim⟩⟩
  intro Y i L _ ih ins
  apply (read L).mpr
  intro k hk
  obtain_dep ⟨l,s,hl⟩ := hw.1.2 _ hk
  obtain_dep ⟨j,hj,lj,step⟩ := (read Y).mp ih l hl
  have kl := ((hw.isOrdinal kp).mem hl).transitive.memberSubset s.predecessor_mem
  refine ⟨j,hj,fun x h => lj x (kl x h),?_⟩
  intro F G fit
  obtain_dep ⟨U,eu,first⟩ := step F G (fun t ht => fit t ((ins t).mpr (.inl ht)))
  obtain_dep ⟨V,ev,last⟩ := fit i ((ins i).mpr (.inr rfl))
  obtain_dep ⟨B,eb,un⟩ := error_add Z hw py hl s.predecessor_mem eu (error_weaken Z ev lj)
  refine ⟨B,eb,?_⟩
  intro x hx t ht
  rcases (ins t).mp ht with old | rfl
  · exact first x (fun h => hx ((un x).mpr (.inl h))) t old
  exact last x (fun h => hx ((un x).mpr (.inr h)))

theoremₛ clopen_list (hj : M.mem j w) (pow : M.IsPowerSetOf Q P)
    (ff : M.IsSetFunctionFromTo pairs F I Q)
    (meas : ∀ i X, ent i X F → Meas_d pairs w P X) :
    ∃ G, M.IsSetFunctionFromTo pairs G I Q ∧
      (∀ i H, ent i H G → Clopen_d M w P H) ∧ Fits_d pairs w P j I F G := by
  let η := ((((Definable.nilEnv w).push w).push P).push j).push F
  let φ : BinarySchema 4 := {
    code := closedₛ approx_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i H : φ.denote η i H ↔ Approx_d pairs w P j F i H :=
    readₛ approx_sat_l pairs Z.1 ((η.push i).push H)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := I) (Y := Q) (by
    intro i hi
    obtain_dep ⟨X,_,ix⟩ := ff.2.2 i hi
    obtain_dep ⟨U,H,eu,cl,away⟩ := (meas i X ix).2 j hj
    refine ⟨H,(pow H).mpr cl.1,(read i H).mpr ⟨cl,U,eu,?_⟩⟩
    intro x hx
    apply Iff.trans _ (away x hx)
    exact ⟨fun ⟨Y,iy,hy⟩ => (ff.1.2 i Y X iy ix) ▸ hy,fun h => ⟨X,ix,h⟩⟩)
  refine ⟨G,fg,fun i H e => ((read i H).mp (law i H e)).1,?_⟩
  intro i hi
  obtain_dep ⟨H,_,ih⟩ := fg.2.2 i hi
  obtain_dep ⟨U,eu,away⟩ := ((read i H).mp (law i H ih)).2
  refine ⟨U,eu,fun x hx => (away x hx).trans ?_⟩
  exact ⟨fun h => ⟨H,ih,h⟩,fun ⟨Y,iy,hy⟩ => (fg.1.2 i Y H iy ih) ▸ hy⟩

theoremₛ transfer_bound (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (hl : M.mem l w) (kl : M.mem k l) (eu : Error_d pairs w P l U)
    (away : ∀ x, ¬ M.mem x U → M.mem x X → M.mem x Y)
    (small : Bound_d pairs w P l Y) : Bound_d pairs w P k X := by
  intro i hi
  obtain_dep ⟨V,H,ev,eh,cover⟩ := small i hi
  obtain_dep ⟨B,eb,un⟩ := error_add Z hw py hl kl eu eh
  refine ⟨V,B,ev,eb,fun x hx xv => (un x).mpr ?_⟩
  by_cases xu : M.mem x U
  · exact .inl xu
  exact .inr (cover x (away x xu hx) xv)

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Thresholds_d / thresholds_m (w P Q I k l m j) in M using J :=
  ⟪(∀ F, Formula.satisfies_isFunctionFromTo_iff(F,I,Q) →
      (∀ i X, entry_sat_l(i,X,F) → CantorMass.meas_sat_l(w,P,X)) →
      ∃ G, Formula.satisfies_isFunctionFromTo_iff(G,I,Q) ∧
        (∀ i H, entry_sat_l(i,H,G) → CantorMass.clopen_sat_l(w,P,H)) ∧
        Fits_d(w,P,j,I,F,G)) ∧
    ∀ F G W X Y, Fits_d(w,P,j,I,F,G) → sectionMeet_sat_l(I,F,W,X) →
      sectionMeet_sat_l(I,G,W,Y) →
      (¬ CantorMass.bound_sat_l(w,P,k,X) → ¬ CantorMass.bound_sat_l(w,P,l,Y)) ∧
      (¬ CantorMass.bound_sat_l(w,P,l,Y) →
        ¬ CantorMass.bound_sat_l(w,P,m,X) ∧ ¬ CantorMass.null_sat_l(w,P,X))⟫

set_predicate SectionApprox_d / sectionApprox_m () bound in M using J :=
  ⟪∀ w P Q I, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isPowerSet_iff(Q,P) → finite_sat_l(w,I) →
    ∀ k ∈ w, ∃ l ∈ w, ∃ m ∈ w, ∃ j ∈ w, k ∈ l ∧ l ∈ m ∧ m ⊆ j ∧
      Thresholds_d(w,P,Q,I,k,l,m,j)⟫
end

/-- The event in the middle depends only on the clopen list and W.
Its lower bound survives replacing the input family by any other one
which fits the same list, even when W varies with the base point. -/
theoremₛ section_approx_in_model : SectionApprox_d pairs := by
  intro w P Q I hw py pow fi k hk
  obtain_dep ⟨l,sl,hl⟩ := hw.1.2 k hk
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 l hl
  obtain_dep ⟨j,hj,mj,control⟩ := finite_precision Z hw py fi m hm
  have lm := ((hw.isOrdinal kp).mem hm).transitive.memberSubset sm.predecessor_mem
  refine ⟨l,hl,m,hm,j,hj,sl.predecessor_mem,sm.predecessor_mem,mj,
    fun _ ff meas => clopen_list Z hj pow ff meas,?_⟩
  intro F G W X Y fit orig approx
  obtain_dep ⟨U,eu,agree⟩ := control F G fit
  have away x (hx : ¬ M.mem x U) : M.mem x X ↔ M.mem x Y := by
    rw [orig,approx]
    exact and_congr Iff.rfl (forall_congr' fun i => imp_congr_right fun hi => agree x hx i hi)
  refine ⟨fun big small => big (transfer_bound Z hw py hl sl.predecessor_mem
    (error_weaken Z eu lm) (fun x h => (away x h).mp) small),?_⟩
  intro big
  have large : ¬ Bound_d pairs w P m X := fun small =>
    big (transfer_bound Z hw py hm sm.predecessor_mem eu (fun x h => (away x h).mpr) small)
  exact ⟨large,fun nul => large ((null_iff_bound Z hw py nul.1).mp nul m hm)⟩

def sectionApprox : Sentence := ⟨sectionApprox_m,sectionApprox_m_freeClosed⟩

theoremₛ derives_sectionApprox : Derives ZFC sectionApprox := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (sectionApprox_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (section_approx_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
