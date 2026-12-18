import RandomAbsolute
import StemAgreement
import DenseCone

/-! Interleave tests along the infinite fibres used by the stem forcing library. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomCode
open CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Partition_d / partition_m (w J) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(J,w,w) ∧
    ∀ j ∈ w, ∀ k ∈ w, ∃ i ∈ w, k ∈ i ∧ entry_sat_l(i,j,J)⟫

/-- One test per colour, interleaved into a single function. -/
set_predicate Often_d / often_m (w E J g j x) in M using I :=
  ⟪∀ k ∈ w, ∃ i ∈ w, i ∉ k ∧ entry_sat_l(i,j,J) ∧
    ∃ v, entry_sat_l(i,v,g) ∧ lit_sat_l(E,i,v,x)⟫

set_predicate Covers_d / covers_m (w E J X j g) in M using I :=
  ⟪∀ x ∈ X, Often_d(w,E,J,g,j,x)⟫

set_predicate Recurs_d / recurs_m (w E J g x) in M using I :=
  ⟪∀ j ∈ w, Often_d(w,E,J,g,j,x)⟫

set_predicate Translate_d / translate_m (P E a F i v) in M using I :=
  ⟪∀ m Y, entry_sat_l(m,i,a) → entry_sat_l(m,Y,F) → letter_sat_l(P,E,i,v,Y)⟫

end

theoremₛ partition (hw : M.IsOmega w) : ∃ J, Partition_d pairs w J := by
  obtain_dep ⟨J,fn,fibers⟩ := Stem.colors Z hw
  refine ⟨J,fn,?_⟩
  intro j hj k hk
  obtain_dep ⟨Y,big,sub⟩ := fibers j hj
  obtain_dep ⟨i,hi,ki⟩ := big.2 k hk
  exact ⟨i,big.1 i hi,ki,sub i hi⟩

theoremₛ prices (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs a w Y)
    (sub : M.MemberSubset Y w) : ∃ f, M.IsSetFunctionFromTo pairs f w w ∧
      ∀ m i l, ent m i a → ent m l f → M.SuccessorOf l i := by
  obtainₛ f,ff,read := ⟪m ∈ w ↦ l ∈ w | ∃ i, entry_sat_l(m,i,a) ∧
    Formula.satisfies_isSuccessor_iff(l,i)⟫ using pairs
  case total =>
    intro m hm
    obtain_dep ⟨i,hi,mi⟩ := fn.2.2 m hm
    obtain_dep ⟨l,s,_⟩ := hw.1.2 i (sub i hi)
    exact ⟨l,i,mi,s⟩
  case unique =>
    rintro m _ l k ⟨i,mi,s⟩ ⟨j,mj,t⟩
    have eq := fn.1.2 m i j mi mj
    subst j
    exact s.eq Z.1 t
  case bound =>
    rintro m l _ ⟨i,mi,s⟩
    obtain_dep ⟨j,t,hj⟩ := hw.1.2 i (sub i (fn.output_mem_of_pairMember mi))
    exact t.eq Z.1 s ▸ hj
  refine ⟨f,ff,?_⟩
  intro m i l mi ml
  obtain_dep ⟨_,j,mj,s⟩ := (read m l).mp ml
  exact fn.1.2 m j i mj mi ▸ s

theoremₛ column (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) (small : Null_d pairs w P X) (hj : M.mem j w) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Covers_d pairs w E J X j g := by
  obtainₛ Y,cut := ⟪i ∈ w | entry_sat_l(i,j,J)⟫
  have inf : InfiniteReal_d M w Y := by
    refine ⟨fun i h => ((cut i).mp h).1,?_⟩
    intro k hk
    obtain_dep ⟨i,hi,ki,ij⟩ := part.2 j hj k hk
    exact ⟨i,(cut i).mpr ⟨hi,ij⟩,ki⟩
  obtain_dep ⟨a,seq⟩ := Characteristics.Cone.listing Z hw
    ((Characteristics.Cone.infinite Z hw).mpr inf)
  have fn := seq.2.1.1.1
  obtain_dep ⟨f,ff,later⟩ := prices Z hw fn inf.1
  obtain_dep ⟨F,test,hit⟩ := tests Z hw py small ff
  obtain_dep ⟨_,_,fd⟩ := test.1
  let ρ := ((((Definable.nilEnv w).push P).push E).push a).push F
  let φ : BinarySchema 4 := {
    code := closedₛ translate_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i v : φ.denote ρ i v ↔ Translate_d pairs P E a F i v :=
    readₛ translate_sat_l pairs Z.1 ((ρ.push i).push v)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i _
    by_cases h : M.mem i Y
    · obtain_dep ⟨m,hm,mi⟩ := seq.2.1.2 i h
      obtain_dep ⟨l,_,ml⟩ := ff.2.2 m hm
      obtain_dep ⟨B,_,mb⟩ := fd.2.2 m hm
      obtain_dep ⟨v,hv,law⟩ := encode Z hw py alpha (later m i l mi ml)
        (test.2 m B mb).1 ((test.2 m B mb).2 l ml)
      refine ⟨v,hv,(rel i v).mpr ?_⟩
      intro n C ni nc
      have eq := seq.2.1.1.2 m n i mi ni
      subst n
      exact fd.1.2 m B C mb nc ▸ law
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    exact ⟨o,ho,(rel i o).mpr fun _ _ mi => (h (fn.output_mem_of_pairMember mi)).elim⟩)
  refine ⟨g,fg,?_⟩
  intro x hx k hk
  obtain_dep ⟨r,hr,kr⟩ := inf.2 k hk
  obtain_dep ⟨n,hn,nr⟩ := seq.2.1.2 r hr
  obtain_dep ⟨m,hm,nm,B,mb,xb⟩ := hit x hx n hn
  obtain_dep ⟨i,hi,mi⟩ := fn.2.2 m hm
  obtain ⟨iw,ij⟩ := (cut i).mp hi
  obtain_dep ⟨v,_,iv⟩ := fg.2.2 i iw
  refine ⟨i,iw,?_,ij,v,iv,((((rel i v).mp (pick i v iv)) m B mi mb x).mp xb).2⟩
  intro ik
  exact nm (Characteristics.Cone.before Z hw seq mi nr
    (((hw.isOrdinal kp).mem (inf.1 r hr)).transitive k kr i ik))

end RandomCode
end InfinitaryCombinatorics.CountableSupport
