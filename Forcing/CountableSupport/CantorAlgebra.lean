import CantorSupremum

/-! The internal completed fair-coin algebra has arbitrary suprema and satisfies ccc. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Algebra_d / algebra_m (w P B) in M using J :=
  ⟪∀ X, X ∈ B ↔ meas_sat_l(w,P,X)⟫

set_predicate Antichain_d / antichain_m (w P I) in M using J :=
  ⟪(∀ X ∈ I, ¬ null_sat_l(w,P,X)) ∧
    ∀ X ∈ I, ∀ Y ∈ I, X ≠ Y → ∀ U, (∀ x, x ∈ U ↔ x ∈ X ∧ x ∈ Y) → null_sat_l(w,P,U)⟫
end

theoremₛ algebra (w P : M.Domain) : ∃ B, Algebra_d pairs w P B := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ B,cut := ⟪X ∈ Q | meas_sat_l(w,P,X)⟫ using pairs
  exact ⟨B,fun X => (cut X).trans ⟨And.right,fun h => ⟨(pq X).mpr h.1,h⟩⟩⟩

theoremₛ ccc (hw : M.IsOmega w) (py : pow P w)
    (meas : ∀ X, M.mem X I → Meas_d pairs w P X)
    (ant : Antichain_d pairs w P I) : card I w := by
  obtain_dep ⟨L,count,li,cover⟩ := samples Z hw py meas
  obtainₛ A,un := ⟪⋃L⟫
  refine trans Z (inc Z ?_) count
  intro X hx
  apply Classical.byContradiction
  intro no
  obtainₛ T,t := ⟪x ∈ P | x ∉ X⟫
  have le : Almost_d pairs w P A T := by
    apply almost_union Z hw py count (fun Y h => (meas Y (li Y h)).1) un
    intro Y hy
    obtainₛ U,meet := ⟪x ∈ Y | x ∈ X⟫
    have yy := (meas Y (li Y hy)).1
    apply (almost_null Z yy (A := U) ?_).mpr
    · exact ant.2 Y (li Y hy) X hx (fun eq => no (Z.1.eq_of_same_members Y X eq ▸ hy)) U meet
    intro x
    refine (meet x).trans (and_congr_right (fun xy => ?_))
    exact ⟨fun h u => ((t x).mp u).2 h,fun n =>
      Classical.byContradiction (fun e => n ((t x).mpr ⟨yy x xy,e⟩))⟩
  have disj := almost_trans Z hw py (cover A un X hx) le
  apply ant.1 X hx
  exact (almost_null Z (meas X hx).1 (A := X) (fun x =>
    ⟨fun h => ⟨h,fun e => ((t x).mp e).2 h⟩,And.left⟩)).mp disj

/-- Exact zero in the measure algebra can be detected using only
dyadic bounds. This also shows that the exceptional-set allowance in
the definition of Bound does not trivialize the test. -/
theoremₛ null_iff_bound (hw : M.IsOmega w) (py : pow P w) (sub : M.MemberSubset X P) :
    Null_d pairs w P X ↔ ∀ k, M.mem k w → Bound_d pairs w P k X := by
  constructor
  · intro h k hk i _
    obtain_dep ⟨V,op,light,le⟩ := h.2 k hk
    obtain_dep ⟨U,e,_⟩ := empty_error Z hw P i
    exact ⟨U,V,e,⟨op,light⟩,fun x h _ => le x h⟩
  intro h
  refine ⟨sub,?_⟩
  intro i hi
  obtain_dep ⟨j,s,hj⟩ := hw.1.2 _ hi
  obtain_dep ⟨U,V,u,v,f⟩ := h j hj j hj
  obtain_dep ⟨W,e,uv⟩ := error_add Z hw py hj s.predecessor_mem u v
  refine ⟨W,e.1,e.2,fun x hx => (uv x).mpr ?_⟩
  by_cases xu : M.mem x U
  · exact .inl xu
  exact .inr (f x hx xu)

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Complete_d / complete_m () bound in M using J :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    ∃ B, algebra_sat_l(w,P,B) ∧ P ∈ B ∧ (∀ X, open_sat_l(w,P,X) → X ∈ B) ∧
      (∀ X, null_sat_l(w,P,X) → X ∈ B) ∧
      (∀ X ∈ B, ∀ Y ∈ B, ∀ U, (∀ x, x ∈ U ↔ x ∈ X ∧ x ∉ Y) → U ∈ B) ∧
      (∀ I, I ⊆ B → Formula.satisfies_cardinalLessOrEqual_iff(I,w) →
        ∀ A, Formula.satisfies_isUnion_iff(A,I) → A ∈ B) ∧
      (∀ I, I ⊆ B → antichain_sat_l(w,P,I) → Formula.satisfies_cardinalLessOrEqual_iff(I,w)) ∧
      (∀ I, I ⊆ B → ∃ A, sup_sat_l(w,P,I,A) ∧
        (∀ Y, (∀ X ∈ I, almost_sat_l(w,P,X,Y)) → almost_sat_l(w,P,A,Y)) ∧
        ∀ k ∈ w, (∀ L, finite_sat_l(w,L) → L ⊆ I →
          ∀ U, Formula.satisfies_isUnion_iff(U,L) → bound_sat_l(w,P,k,U)) → bound_sat_l(w,P,k,A)) ∧
      ∀ X, X ⊆ P → (null_sat_l(w,P,X) ↔ ∀ k ∈ w, bound_sat_l(w,P,k,X))⟫

noncomputable def complete : Sentence := ⟨complete_m,complete_m_freeClosed⟩

theoremₛ realizes_complete : Complete_d pairs := by
  intro w P hw py
  obtain_dep ⟨B,book⟩ := algebra Z w P
  have op X (h : Open_d M w P X) := (book X).mpr (meas_open Z hw py h)
  have sel {I} (sub : M.MemberSubset I B) (X) (hx : M.mem X I) :=
    (book X).mp (sub X hx)
  refine ⟨B,book,op P (open_of_clopen (full hw P)),op,
    fun X h => (book X).mpr (meas_null Z hw h),
    fun X x Y y U h => (book U).mpr (meas_diff Z hw py ((book X).mp x) ((book Y).mp y) h),
    fun _ sub count A h => (book A).mpr (meas_union Z hw py count (sel sub) h),
    fun _ sub h => ccc Z hw py (sel sub) h,?_,fun _ sub => null_iff_bound Z hw py sub⟩
  intro I sub
  obtain_dep ⟨A,sup⟩ := supremum Z hw py (sel sub)
  exact ⟨A,sup,fun _ upper => sup_le Z hw py (fun X h => (sel sub X h).1) sup upper,
    fun _ _ b => sup_bound Z hw py (sel sub) sup b⟩

/-- Object ZFC proves completeness and the countable chain condition
on representatives modulo almost inclusion. -/
theoremₛ derives_complete : Derives ZFC complete := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (complete_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (realizes_complete z)

end CantorMass
end InfinitaryCombinatorics.CountableSupport
