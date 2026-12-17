import WidthRows

/-! Flatten the row tests using a schedule and an infinite-fiber
coloring. Every address for (i,t) lies strictly above i. This lets a
single threshold for a real control all digits in all later rows. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open Miller
variable {w h E L J H s i t f A y j X k : M.Domain}

def Plan (I : kpair_convention_l.Interpretation M) (w J H : M.Domain) : Prop :=
  Schedule M w J ∧ Stem.Colors I w H

theoremₛ plan (hw : M.IsOmega w) : ∃ J H, Plan pairs w J H := by
  obtain_dep ⟨J,sch⟩ := schedule Z hw
  obtain_dep ⟨H,col⟩ := Stem.colors Z hw
  exact ⟨J,H,sch,col⟩

variable (M : Structure.{u}) in
set_predicate Address_d / address_m (J H i t j) in M :=
  ⟪i ∈ j ∧ ∃ v, entry_sat_l(j,v,H) ∧ index_sat_l(J,i,t,v)⟫

theoremₛ address (p : Plan pairs w J H) (hi : M.mem i w) (ht : M.mem t w) :
    ∃ j, M.mem j w ∧ Address_d M J H i t j := by
  obtain_dep ⟨v,hv,idx⟩ := p.1.1 i t hi ht
  obtain_dep ⟨Y,inf,row⟩ := p.2.2 v hv
  obtain_dep ⟨j,hj,ij⟩ := inf.2 i hi
  exact ⟨j,inf.1 j hj,ij,v,row j hj,idx⟩

theoremₛ decode_address (p : Plan pairs w J H) (a : Address_d M J H i t j) :
    M.mem i w ∧ M.mem t w ∧ ∀ l u, Address_d M J H l u j → i = l ∧ t = u := by
  obtain_dep ⟨_,v,jv,idx⟩ := a
  obtain ⟨hi,ht,law⟩ := p.1.2 i t v idx
  refine ⟨hi,ht,?_⟩
  rintro l u ⟨_,v',jv',idx'⟩
  exact law l u ((p.2.1.1.2 j v' v jv' jv) ▸ idx')

variable (M : Structure.{u}) in
set_predicate Copy_d / copy_m (J H R j a) in M :=
  ⟪∀ i t, address_sat_l(J,H,i,t,j) → ∀ r, entry_sat_l(i,r,R) → entry_sat_l(t,a,r)⟫

theoremₛ flatten (hw : M.IsOmega w) (p : Plan pairs w J H)
    (space : M.IsFunctionSpace pairs X w w) {R} (rows : M.IsSetFunctionFromTo pairs R w X) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ ∀ j a, Entry_d M j a f → Copy_d M J H R j a := by
  let ρ := (((Definable.nilEnv w).push J).push H).push R
  let φ : BinarySchema 3 := {
    code := closedₛ copy_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j a : φ.denote ρ j a ↔ Copy_d M J H R j a :=
    readₛ copy_sat_l M Z.1 ((ρ.push j).push a)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro j _
    by_cases used : ∃ i t, Address_d M J H i t j
    · obtain_dep ⟨i,t,key⟩ := used
      obtain ⟨hi,ht,unique⟩ := decode_address Z p key
      obtain_dep ⟨r,hr,ir⟩ := rows.2.2 i hi
      obtain_dep ⟨a,ha,ta⟩ := ((space r).mp hr).2.2 t ht
      refine ⟨a,ha,(rel j a).mpr ?_⟩
      intro l u lu b lb
      obtain ⟨rfl,rfl⟩ := unique l u lu
      exact rows.1.2 i r b ir lb ▸ ta
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    exact ⟨o,ho,(rel j o).mpr fun i t key => (used ⟨i,t,key⟩).elim⟩)
  exact ⟨f,fn,fun j a ja => (rel j a).mp (law j a ja)⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Encode_d / encode_m (w E J H h s f) in M using I :=
  ⟪∀ i ∈ w, ∀ k, entry_sat_l(i,k,h) → ∀ u, Formula.satisfies_isFunctionFromTo_iff(u,k,w) →
    ∀ x, entry_sat_l(u,x,E) → entry_sat_l(i,x,s) →
      ∃ t ∈ k, ∀ j ∈ w, address_sat_l(J,H,i,t,j) →
        ∀ a, entry_sat_l(t,a,u) → entry_sat_l(j,a,f)⟫

theoremₛ encode (hw : M.IsOmega w) (p : Plan pairs w J H) (code : Codes pairs w E)
    (width : M.IsSetFunctionFromTo pairs h w w) (sl : Bounded pairs w h s) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ Encode_d pairs w E J H h s f := by
  obtainₛ X,space := ⟪w ⟶ w⟫ using pairs
  let ρ := ((((Definable.nilEnv w).push w).push E).push h).push s
  let φ : BinarySchema 4 := {
    code := closedₛ test_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Test_d pairs w E h s i x :=
    readₛ test_sat_l pairs Z.1 ((ρ.push i).push x)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨R,rows,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := X) (by
    intro i hi
    obtain_dep ⟨r,fn,test⟩ := test_row Z hw code width sl hi
    exact ⟨r,(space r).mpr fn,(rel i r).mpr test⟩)
  obtain_dep ⟨f,fn,copy⟩ := flatten Z hw p space rows
  refine ⟨f,fn,?_⟩
  intro i hi k ik u fu x ux ix
  obtain_dep ⟨r,hr,ir⟩ := rows.2.2 i hi
  obtain_dep ⟨t,tk,a,ta,tr⟩ := (rel i r).mp (law i r ir) k ik u fu x ux ix
  refine ⟨t,tk,fun j hj key b tb => ?_⟩
  obtain_dep ⟨c,jc⟩ := (fn.2.1 j).mp hj
  have tc := copy j c jc i t key r ir
  have same := ((space r).mp hr).1.2 t c a tc tr
  exact (same.trans (fu.1.2 t a b ta tb)) ▸ jc

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
