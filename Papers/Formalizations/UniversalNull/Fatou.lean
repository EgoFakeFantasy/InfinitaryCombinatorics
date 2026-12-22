import CantorFatou

/-! The recurrence step for compression under a new random input.
The relation may list several moved sections at a level or none at all.
The levels, the range bound and every approximation are internal. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "card" => M.CardinalLessOrEqual pairs
variable {w P I F G A D k : M.Domain}

variable (M : Structure.{u}) in
set_predicate Recurs_d / recurs_m (w P F D) in M :=
  ⟪∀ x, x ∈ D ↔ x ∈ P ∧ ∀ n ∈ w, ∃ j ∈ w, n ∈ j ∧
    ∃ X, entry_sat_l(j,X,F) ∧ x ∈ X⟫

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Late_d / late_m (w P F k) in M using J :=
  ⟪∀ n ∈ w, ∃ j ∈ w, n ∈ j ∧ ∃ X, entry_sat_l(j,X,F) ∧ ¬ bound_sat_l(w,P,k,X)⟫

set_predicate Recurrence_d / recurrence_m () bound in M using J :=
  ⟪∀ w P I F k, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_cardinalLessOrEqual_iff(I,w) → (∀ X ∈ I, meas_sat_l(w,P,X)) →
    (∀ j ∈ w, ∀ X, entry_sat_l(j,X,F) → X ∈ I) → k ∈ w → Late_d(w,P,F,k) →
    ∃ D, recurs_sat_l(w,P,F,D) ∧ meas_sat_l(w,P,D) ∧ ¬ null_sat_l(w,P,D) ∧
      ∀ l ∈ w, k ∈ l → ¬ bound_sat_l(w,P,l,D)⟫
end

/-- Form the complement relation as one set. Keep the same index of
each occurrence, even for a family with repetitions. -/
theoremₛ complements (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (count : card I w) (meas : ∀ X, M.mem X I → Meas_d pairs w P X)
    (range : ∀ j, M.mem j w → ∀ X, Entry_d M j X F → M.mem X I) :
    ∃ J G, card J w ∧ (∀ Y, M.mem Y J → Meas_d pairs w P Y) ∧
      (∀ j Y, M.mem j w → Entry_d M j Y G → M.mem Y J) ∧
      (∀ j, M.mem j w → ∀ X, Entry_d M j X F → ∃ Y, Entry_d M j Y G ∧
        ∀ x, M.mem x Y ↔ M.mem x P ∧ ¬ M.mem x X) ∧
      ∀ j Y, M.mem j w → Entry_d M j Y G → ∃ X, Entry_d M j X F ∧
        ∀ x, M.mem x Y ↔ M.mem x P ∧ ¬ M.mem x X := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ f,fn,read := ⟪X ∈ I ↦ Y ∈ Q | ∀ x, x ∈ Y ↔ x ∈ P ∧ x ∉ X⟫ using pairs
  case total =>
    intro X _
    obtainₛ Y,cut := ⟪x ∈ P | x ∉ X⟫
    exact ⟨Y,cut⟩
  case unique => exact fun _ _ V W v u => Z.1.eq_of_same_members V W fun x => (v x).trans (u x).symm
  case bound => exact fun _ Y _ h => (pq Y).mpr fun x xy => ((h x).mp xy).1
  obtainₛ J,ran := ⟪ranₛ(f)⟫
  obtainₛ W,un := ⟪w ∪ J⟫
  obtainₛ G,graph,edge := ⟪j,Y ∈ W | ∃ X, entry_sat_l(j,X,F) ∧ entry_sat_l(X,Y,f)⟫ using pairs
  refine ⟨J,G,small_range Z (hw.isOrdinal kp) count fn.1 fn.2.1 ran,?_,?_,?_,?_⟩
  · intro Y hy
    obtain_dep ⟨X,xy⟩ := (ran Y).mp hy
    obtain ⟨hx,h⟩ := (read X Y).mp xy
    exact meas_diff Z hw py (meas_open Z hw py (open_of_clopen (full hw P))) (meas X hx) h
  · intro j Y _ jy
    obtain_dep ⟨_,_,X,_,xy⟩ := (edge j Y).mp jy
    exact (ran Y).mpr ⟨X,xy⟩
  · intro j hj X jx
    obtain_dep ⟨Y,_,xy⟩ := fn.2.2 X (range j hj X jx)
    exact ⟨Y,(edge j Y).mpr ⟨(un j).mpr (.inl hj),(un Y).mpr (.inr ((ran Y).mpr ⟨X,xy⟩)),
      X,jx,xy⟩,((read X Y).mp xy).2⟩
  intro j Y _ jy
  obtain_dep ⟨_,_,X,jx,xy⟩ := (edge j Y).mp jy
  exact ⟨X,jx,((read X Y).mp xy).2⟩

/-- Outside an error set of cost at most 2⁻ˡ, the liminf is contained
in every sufficiently late entry, uniformly in the choice of entry. -/
theoremₛ uniform_tail (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (count : card I w) (meas : ∀ Y, M.mem Y I → Meas_d pairs w P Y)
    (range : ∀ j Y, M.mem j w → Entry_d M j Y G → M.mem Y I)
    (lim : Liminf_d M w P G A) {l : M.Domain} (hl : M.mem l w) :
    ∃ W m, Error_d pairs w P l W ∧ M.mem m w ∧
      ∀ j, M.mem j w → M.mem m j → ∀ Y, Entry_d M j Y G →
        ∀ x, M.mem x A → ¬ M.mem x W → M.mem x Y := by
  obtain_dep ⟨K,small,un,cores⟩ := liminf_union Z hw lim
  have good C (hc : M.mem C K) : Meas_d pairs w P C := by
    obtain_dep ⟨_,_,h⟩ := cores C hc
    exact core_meas Z hw py count range meas h
  obtain_dep ⟨W,_,L,e,_,_,fl,li,hit⟩ := finite_approx Z hw py small good un hl
  let ρ := (((Definable.nilEnv w).push w).push P).push G
  let φ : BinarySchema 3 := {
    code := closedₛ core_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel C n : φ.denote ρ C n ↔ Core_d M w P G C n :=
    readₛ core_sat_l M Z.1 ((ρ.push C).push n)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨m,hm,cap⟩ := finite_threshold Z hw fl φ ρ (by
    intro C h
    obtain_dep ⟨n,hn,eq⟩ := cores C (li C h)
    exact ⟨n,hn,(rel C n).mpr eq⟩)
  refine ⟨W,m,e,hm,?_⟩
  intro j hj mj Y jy x hx nw
  obtain_dep ⟨C,hC,xc⟩ := hit x hx nw
  obtain_dep ⟨n,_,nm,c⟩ := cap C hC
  have nj := ((hw.isOrdinal kp).mem hj).transitive m mj n nm
  exact ((((rel C n).mp c) x).mp xc).2 j hj nj Y jy

theoremₛ recurrence_in_model : Recurrence_d pairs := by
  intro w P I F k hw py count meas range hk late
  obtain_dep ⟨J,G,size,good,inside,forward,back⟩ := complements Z hw py count meas range
  obtain_dep ⟨A,lim⟩ := liminf Z w P G
  obtainₛ D,d := ⟪x ∈ P | x ∉ A⟫
  have a := (liminf_meas Z hw py size inside good lim).1
  have lower (l) (hl : M.mem l w) (kl : M.mem k l) : ¬ Bound_d pairs w P l D := by
    intro upper
    obtain_dep ⟨W,m,e,hm,tail⟩ := uniform_tail Z hw py size good inside lim hl
    obtain_dep ⟨j,hj,mj,X,jx,no⟩ := late m hm
    obtain_dep ⟨Y,jy,comp⟩ := forward j hj X jx
    apply no
    intro i hi
    obtain_dep ⟨U,V,u,v,inc⟩ := upper i hi
    obtain_dep ⟨B,b,un⟩ := error_add Z hw py hl kl e v
    refine ⟨U,B,u,b,?_⟩
    intro x hx out
    apply (un x).mpr
    by_cases xw : M.mem x W
    · exact .inl xw
    have xp := (meas X (range j hj X jx)).1 x hx
    exact .inr (inc x ((d x).mpr ⟨xp,fun xa =>
      ((comp x).mp (tail j hj mj Y jy x xa xw)).2 hx⟩) out)
  refine ⟨D,?_,meas_diff Z hw py (meas_open Z hw py (open_of_clopen (full hw P))) a d,?_,lower⟩
  · intro x
    refine (d x).trans (and_congr_right fun xp => ?_)
    constructor
    · intro out n hn
      apply Classical.byContradiction
      intro none
      apply out
      refine (lim x).mpr ⟨xp,n,hn,?_⟩
      intro j hj nj Y jy
      obtain_dep ⟨X,jx,comp⟩ := back j Y hj jy
      exact (comp x).mpr ⟨xp,fun hx => none ⟨j,hj,nj,X,jx,hx⟩⟩
    intro hit xa
    obtain_dep ⟨_,n,hn,stable⟩ := (lim x).mp xa
    obtain_dep ⟨j,hj,nj,X,jx,hx⟩ := hit n hn
    obtain_dep ⟨Y,jy,comp⟩ := forward j hj X jx
    exact ((comp x).mp (stable j hj nj Y jy)).2 hx
  intro zero
  obtain_dep ⟨l,s,hl⟩ := hw.1.2 k hk
  exact lower l hl s.predecessor_mem
    ((null_iff_bound Z hw py (fun x hx => ((d x).mp hx).1)).mp zero l hl)

def recurrence : Sentence := ⟨recurrence_m,recurrence_m_freeClosed⟩

theoremₛ derives_recurrence : Derives ZFC recurrence := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (recurrence_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (recurrence_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
