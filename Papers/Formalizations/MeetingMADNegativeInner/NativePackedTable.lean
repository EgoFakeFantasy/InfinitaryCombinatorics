import SlalomCodes
import SlalomCandidates

/-! Actual bounded table of coded finite prefixes. The finite alphabet
of every packed coordinate is constructed inside the model. This is
the first half of the arbitrary-width Laver recoding. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PackedLetter_d / packedLetter_m (w a L E j y) in M using I :=
  ⟪∃ v u, entry_sat_l(j,v,L) ∧ Formula.satisfies_isFunctionFromTo_iff(u,v,w) ∧ entry_sat_l(u,y,E) ∧
    ∀ i ∈ v, ∀ x r, entry_sat_l(i,x,u) → entry_sat_l(i,r,a) → x ∈ r⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PackedBound_d / packedBound_m (w a L E j b) in M using I :=
  ⟪(∃ z, z ∈ b) ∧ ∀ y, packedLetter_sat_l(w,a,L,E,j,y) → y ∈ b⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PackedMark_d / packedMark_m (w H L E j y p) in M using I :=
  ⟪∃ v u, entry_sat_l(j,v,L) ∧ Formula.satisfies_isFunctionFromTo_iff(u,v,w) ∧ entry_sat_l(u,y,E) ∧
    ∀ i ∈ v, ∀ x, entry_sat_l(i,x,u) → Bounding.mark_sat_l(H,i,x,p)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PackedPairMark_d / packedPairMark_m (w H L E a p) in M using I :=
  ⟪∃ j y, kpair_sat_l(a,j,y) ∧ packedMark_sat_l(w,H,L,E,j,y,p)⟫

variable {w a L E H D V : M.Domain}

/-- Every packed coordinate has a genuine internally finite positive
alphabet, despite the original alphabet varying with i. -/
theorem packed_alphabet (hw : M.IsOmega w) (pos : Narrow.Positive_d pairs w a)
    (len : M.IsSetFunctionFromTo pairs L w w) (codes : WidthCoding.Codes pairs w E) :
    ∃ b, Narrow.Positive_d pairs w b ∧ ∀ j r, Entry_d M j r b → PackedBound_d pairs w a L E j r := by
  let ρ := ((((Definable.nilEnv w).push w).push a).push L).push E
  let φ : BinarySchema 4 := {code := closedₛ packedBound_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read j b : φ.denote ρ j b ↔ PackedBound_d pairs w a L E j b :=
    readₛ packedBound_sat_l pairs Z.1 ((ρ.push j).push b) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X:=w) (Y:=w) (by
    intro j jw
    obtain_dep ⟨v,vw,jv⟩ := len.2.2 j jw
    have vf : Finite_d pairs w v := ⟨v,vw,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
    let α : BinarySchema 1 := {code := closedₛ entry_m (.bound 1) .newest (.bound 2)}
    let η := (Definable.nilEnv a).push a
    have readA i m : α.denote η i m ↔ Entry_d M i m a :=
      readₛ entry_sat_l M Z.1 ((η.push i).push m) (.bound 1) .newest (.bound 2)
    obtain ⟨m,mw,bound⟩ := WidthCoding.finite_threshold Z hw vf α η (by
      intro i iv
      obtain ⟨r,rw,ir⟩ := pos.1.2.2 i ((hw.isOrdinal kp).transitive v vw i iv)
      exact ⟨r,rw,(readA i r).mpr ir⟩)
    obtainₛ X,space := ⟪v ⟶ m⟫ using pairs
    have fin := Narrow.finite_words Z hw vw mw space
    obtain ⟨F,fspace,coding⟩ := codes
    let β : BinarySchema 1 := {code := closedₛ entry_m (.bound 1) .newest (.bound 2)}
    let η' := (Definable.nilEnv E).push E
    have readE u y : β.denote η' u y ↔ Entry_d M u y E :=
      readₛ entry_sat_l M Z.1 ((η'.push u).push y) (.bound 1) .newest (.bound 2)
    obtain ⟨r,rw,cap⟩ := WidthCoding.finite_threshold Z hw fin β η' (by
      intro u ux
      obtain ⟨y,yw,uy⟩ := coding.1.2.2 u ((fspace u).mpr ⟨v,vw,Narrow.widen Z hw mw ((space u).mp ux)⟩)
      exact ⟨y,yw,(readE u y).mpr uy⟩)
    obtain_dep ⟨b,succ,bw⟩ := hw.1.2 r rw
    refine ⟨b,bw,(read j b).mpr ⟨⟨r,succ.predecessor_mem⟩,fun y h => ?_⟩⟩
    obtain ⟨v',u,jv',uf,uy,valid⟩ := h
    have eq := len.1.2 j v' v jv' jv
    subst v'
    have um : M.IsSetFunctionFromTo pairs u v m := by
      refine ⟨uf.1,uf.2.1,fun i iv => ?_⟩
      obtain ⟨x,xw,ix⟩ := uf.2.2 i iv
      obtain ⟨t,tm,it⟩ := bound i iv
      exact ⟨x,(hw.members_areOrdinals kp m mw).transitive t tm x (valid i iv x t ix ((readA i t).mp it)),ix⟩
    obtain ⟨y',yr,read'⟩ := cap u ((space u).mpr um)
    have eq := coding.1.1.2 u y' y ((readE u y').mp read') uy
    exact (succ y).mpr (.inl (eq ▸ yr)))
  have bound j r (jr : Entry_d M j r b) := (read j r).mp (law j r jr)
  exact ⟨b,⟨fn,fun j r jr => (bound j r jr).1⟩,bound⟩

/-- An actual packed name table. Totality uses the real INTERNAL
indexed choice yielding simultaneous finite-prefix answers; its
downward closure and finite-alphabet validity hold off generic too. -/
theorem pack_bounded_table (hw : M.IsOmega w) (pos : Narrow.Positive_d pairs w a)
    (len : M.IsSetFunctionFromTo pairs L w w) (codes : WidthCoding.Codes pairs w E)
    (table : Bounding.Table M w D V H) (valid : Narrow.Valid M a H) :
    ∃ b H', Narrow.Positive_d pairs w b ∧ Bounding.Table M w D V H' ∧ Narrow.Valid M b H' ∧
      (∀ p j y, Bounding.Mark_d M H' j y p → PackedMark_d pairs w H L E j y p) := by
  obtain ⟨b,bp,bound⟩ := packed_alphabet Z hw pos len codes
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  let ρ := ((((Definable.nilEnv w).push w).push H).push L).push E
  let φ : BinarySchema 4 := {code := closedₛ packedPairMark_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have rel a p : φ.denote ρ a p ↔ PackedPairMark_d pairs w H L E a p :=
    readₛ packedPairMark_sat_l pairs Z.1 ((ρ.push a).push p) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨H',_,graph⟩ := name_rows_l M kp (ZF.separates_l zf) φ ρ D P
  have law a p : Entry_d M a p H' ↔ M.mem a P ∧ M.mem p D ∧ PackedPairMark_d pairs w H L E a p :=
    (graph a p).trans (and_congr Iff.rfl (and_congr Iff.rfl (rel a p)))
  have read p j y (hit : Bounding.Mark_d M H' j y p) : PackedMark_d pairs w H L E j y p := by
    obtain ⟨c,jc,cp⟩ := hit
    obtain ⟨j',y',jc',mk⟩ := ((law c p).mp cp).2.2
    obtain ⟨ej,ey⟩ := kpair_injective_l M jc' jc
    subst j'
    subst y'
    exact mk
  refine ⟨b,H',bp,⟨table.refl,table.trans,?_,?_⟩,?_,read⟩
  · intro p q hp hq qp j y hit
    obtain ⟨c,jc,cp⟩ := hit
    obtain ⟨v,u,jv,uf,uy,mk⟩ := read p j y ⟨c,jc,cp⟩
    exact ⟨c,jc,(law c q).mpr ⟨((law c p).mp cp).1,hq,j,y,jc,v,u,jv,uf,uy,
      fun i iv x ix => table.down p q hp hq qp i x (mk i iv x ix)⟩⟩
  · intro p pd j jw
    obtain ⟨v,vw,jv⟩ := len.2.2 j jw
    obtain ⟨f,ff,decide⟩ := Bounding.choose_answers Z hw table pd
    obtain ⟨q,qd,qp,mk⟩ := decide v vw
    obtainₛ u,cut := ⟪f ↾ v⟫ using pairs
    have uf := cut.isSetFunctionFromTo ff ((hw.isOrdinal kp).transitive.memberSubset vw)
    obtain ⟨F,fspace,coding⟩ := codes
    obtain ⟨y,yw,uy⟩ := coding.1.2.2 u ((fspace u).mpr ⟨v,vw,uf⟩)
    obtain_dep ⟨c,jc⟩ := pairs.total j y
    exact ⟨q,qd,qp,y,yw,c,jc,(law c q).mpr ⟨(prod c).mpr ⟨j,jw,y,yw,jc⟩,qd,j,y,jc,v,u,jv,uf,uy,
      fun i iv x ix => mk i iv x ((cut.2 i x).mp ix).2⟩⟩
  · intro p j y hit r jr
    obtain ⟨v,u,jv,uf,uy,mk⟩ := read p j y hit
    exact (bound j r jr).2 y ⟨v,u,jv,uf,uy,fun i iv x a ix ia => valid p i x (mk i iv x ix) a ia⟩

end Formalizations.MeetingMADNegativeInner
