import GroupwiseMeet

/-! Regularity of the groupwise density number. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Groupwise
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q U V N d γ α β T v x y u c e r h l μ δ C : M.Domain}

theoremₛ g_large (hw : M.IsOmega w) (power : M.IsPowerSetOf P w) (ga : GAt_d pairs w g) :
    M.mem w g := by
  obtain_dep ⟨_,h,_,_,_,ha,_⟩ := Characteristics.existence Z hw power
  have wh := h_large Z hw power ha
  rcases h_le_g Z hw ha ga with e | lt
  · exact e ▸ wh
  exact ga.1.1.transitive h lt w wh

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate GroupRow_d / groupRow_m (w C i E) in M using I :=
  ⟪∃ F, entry_sat_l(i,F,C) ∧ ∀ X, X ∈ E ↔ meet_sat_l(w,F,X)⟫

/-- Use the same cut operation as for distributivity. Each
row still has groupwise dense intersection. A common member
of all rows would belong to the entire family. -/
theoremₛ g_regular (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (ga : GAt_d pairs w g) : M.IsRegularCardinal pairs g := by
  have lim := ZF.infiniteCardinal_isLimitOrdinal zf pairs hw (ZF.omega_cardinal_l pairs zf hw)
    ⟨ga.1,ZF.exists_inclusionInjection zf pairs
      (ga.1.1.transitive.memberSubset (g_large Z hw power ga))⟩
  refine ⟨ga.1,lim.hasCofinalOrdinalSequence_self zf pairs,?_⟩
  rintro a ⟨L,seq⟩
  have ao := seq.isIncreasing.1.1.1
  rcases KP.ordinal_trichotomy_l kp ga.1.1 ao with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  exfalso
  obtain_dep ⟨G,size,dense,no⟩ := ga.2.1
  obtain_dep ⟨Q,C,fn,small,cover⟩ := cuts Z seq size
  let ρ := ((Definable.nilEnv w).push w).push C
  let φ : BinarySchema 2 := {
    code := closedₛ groupRow_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i E : φ.denote ρ i E ↔ GroupRow_d pairs w C i E :=
    readₛ groupRow_sat_l pairs Z.1 ((ρ.push i).push E)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,A,af,law⟩ := ZFC.collect_choice_l pairs Z φ ρ a (by
    intro i hi
    obtain_dep ⟨F,_,entry⟩ := fn.2.2 i hi
    obtainₛ E, test := ⟪X ∈ P | Meet_d(w,F,X)⟫ using pairs
    exact ⟨E,(rel i E).mpr ⟨F,entry,fun X => (test X).trans
      ⟨fun hx => hx.2,fun hx => ⟨(power X).mpr hx.1.1,hx⟩⟩⟩⟩)
  obtainₛ U, ran := ⟪ranₛ(A)⟫
  have count := small_range Z ao (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
    af.1 af.2.1 ran
  have row i E (ie : M.PairMember pairs i E A) :=
    (rel i E).mp (law i E ie)
  refine ga.2.2 a gt U count ⟨?_,?_⟩
  · intro E he
    obtain_dep ⟨i,ie⟩ := (ran E).mp he
    obtain_dep ⟨F,entry,test⟩ := row i E ie
    obtain_dep ⟨sub,μ,lt',le⟩ := small i F entry
    exact intersection Z hw power ga lt' le (fun D hd => dense D (sub D hd)) test
  rintro ⟨X,inf,all⟩
  refine no ⟨X,inf,?_⟩
  intro D hd
  obtain_dep ⟨i,F,entry,df⟩ := cover D hd
  obtain_dep ⟨E,_,ie⟩ := af.2.2 i (fn.input_mem_of_pairMember entry)
  obtain_dep ⟨T,it,test⟩ := row i E ie
  have eq := fn.1.2 i F T entry it
  subst T
  exact ((test X).mp (all E ((ran E).mpr ⟨i,ie⟩))).2 D df

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport
