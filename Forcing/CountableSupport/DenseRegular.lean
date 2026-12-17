import DenseSpectrum

/-! Regularity of the internal distributivity number. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics
open YesMetaZFC.SetTheory.Combinatorics
variable {w X Y P N F p h s k b d α γ : M.Domain}


/-- Cut an arbitrary family into rows of size strictly below γ.
Neither the family nor a row has to be an ordinal. -/
theoremₛ cuts {L} (seq : M.IsCofinalOrdinalSequence pairs L α γ)
    (cap : M.CardinalLessOrEqual pairs F γ) :
    ∃ Q C, M.IsSetFunctionFromTo pairs C α Q ∧
      (∀ i B, M.PairMember pairs i B C → M.MemberSubset B F ∧
        ∃ a, M.mem a γ ∧ M.CardinalLessOrEqual pairs B a) ∧
      ∀ A, M.mem A F → ∃ i B, M.PairMember pairs i B C ∧ M.mem A B := by
  obtain_dep ⟨f,hf⟩ := cap
  obtain_dep ⟨R,ran,un⟩ := seq.isLimit.2.2
  apply cf_cut_family_l pairs zf seq.isSetFunctionFromTo hf
  intro j hj
  obtain_dep ⟨x,hx,lt⟩ := (un j).mp hj
  obtain_dep ⟨i,hi⟩ := (ran x).mp hx
  exact ⟨i,x,hi,lt⟩

section
variable (I : kpair_convention_l.Interpretation M)
private set_predicate MeetSet_d / meetSet_m (w F X) in M using I :=
  ⟪sp_inf_sat_l(w,X) ∧ ∀ D ∈ F, X ∈ D⟫
private set_predicate MeetRow_d / meetRow_m (w C i E) in M using I :=
  ⟪∃ F, Formula.satisfies_orderedPairMem_iff(i,F,C) ∧ ∀ X, X ∈ E ↔ MeetSet_d(w,F,X)⟫
end

private theoremₛ row_dense {G E} (hn : HAt_d pairs w h)
    (dense : ∀ D, M.mem D G → Sp_dense_d pairs w D)
    (small : M.MemberSubset F G ∧ ∃ a, M.mem a h ∧ M.CardinalLessOrEqual pairs F a)
    (read : ∀ X, M.mem X E ↔ MeetSet_d pairs w F X) :
    Sp_dense_d pairs w E := by
  obtain_dep ⟨sub,a,lt,cap⟩ := small
  refine ⟨fun X hx => ((read X).mp hx).1,?_,?_⟩
  · intro B big
    apply Classical.byContradiction
    intro no
    refine hn.2.2 a lt F cap ⟨fun D hd => dense D (sub D hd),B,big,?_⟩
    rintro ⟨X,inf,below,all⟩
    exact no ⟨X,(read X).mpr ⟨inf,all⟩,below⟩
  intro X hx Y inf below
  exact (read Y).mpr ⟨inf,fun D hd =>
    (dense D (sub D hd)).2.2 X (((read X).mp hx).2 D hd) Y inf below⟩

/-- Along any putative short cofinal sequence, each row of the
cover still has dense open intersection. A common refinement below
the original obstruction therefore meets the entire family. -/
theoremₛ h_regular (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (hn : HAt_d pairs w h) : M.IsRegularCardinal pairs h := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf pairs hw (ZF.omega_cardinal_l pairs zf hw)
    ⟨hn.1,ZF.exists_inclusionInjection zf pairs
      (hn.1.1.transitive.memberSubset (h_large Z hw power hn))⟩
  refine ⟨hn.1,lim.hasCofinalOrdinalSequence_self zf pairs,?_⟩
  rintro a ⟨L,seq⟩
  have ao := seq.isIncreasing.1.1.1
  rcases KP.ordinal_trichotomy_l kp hn.1.1 ao with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  exfalso
  obtain_dep ⟨G,size,dense,B,big,no⟩ := hn.2.1
  obtain_dep ⟨Q,C,fn,small,cover⟩ := cuts Z seq size
  let ρ := ((Definable.nilEnv w).push w).push C
  let φ : BinarySchema 2 := {
    code := closedₛ meetRow_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i E : φ.denote ρ i E ↔ MeetRow_d pairs w C i E :=
    readₛ meetRow_sat_l pairs Z.1 ((ρ.push i).push E)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,A,af,law⟩ := ZFC.collect_choice_l pairs Z φ ρ a (by
    intro i hi
    obtain_dep ⟨F,_,entry⟩ := fn.2.2 i hi
    obtainₛ E, test := ⟪X ∈ P | MeetSet_d(w,F,X)⟫ using pairs
    exact ⟨E,(rel i E).mpr ⟨F,entry,fun X => (test X).trans
      ⟨fun hx => hx.2,fun hx => ⟨(power X).mpr hx.1.1,hx⟩⟩⟩⟩)
  obtainₛ U, ran := ⟪ranₛ(A)⟫
  have count := small_range Z ao (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
    af.1 af.2.1 ran
  have row i E (ie : M.PairMember pairs i E A) :=
    (rel i E).mp (law i E ie)
  refine hn.2.2 a gt U count ⟨?_,B,big,?_⟩
  · intro E he
    obtain_dep ⟨i,ie⟩ := (ran E).mp he
    obtain_dep ⟨F,entry,test⟩ := row i E ie
    exact row_dense Z hn dense (small i F entry) test
  rintro ⟨X,inf,below,all⟩
  refine no ⟨X,inf,below,?_⟩
  intro D hd
  obtain_dep ⟨i,F,entry,df⟩ := cover D hd
  obtain_dep ⟨E,_,ie⟩ := af.2.2 i (fn.input_mem_of_pairMember entry)
  obtain_dep ⟨T,it,test⟩ := row i E ie
  have eq := fn.1.2 i F T entry it
  subst T
  exact ((test X).mp (all E ((ran E).mpr ⟨i,ie⟩))).2 D df

end Characteristics

end InfinitaryCombinatorics.CountableSupport
