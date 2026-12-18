import SlalomTests
import FiniteThreshold
import YesMetaZFC.SetTheory.CumulativeOmega

/-! Finite bounds on the codes of all possible lists over finite alphabets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

theoremₛ finite_words (hw : M.IsOmega w) (hk : M.mem k w) (hm : M.mem m w)
    (sp : M.IsFunctionSpace pairs X k m) : Finite_d pairs w X := by
  have fin {x} (hx : M.mem x w) : Finite_d pairs w x :=
    ⟨x,hx,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  obtainₛ P,prod := ⟪k × m⟫ using pairs
  obtainₛ Q,pow := ⟪𝒫(P)⟫
  have tiny := ZF.finite_product_l pairs zf hw (fin hk) (fin hm) prod
  apply ZF.finite_subset_l pairs zf (ZF.finite_power_l zf pairs hw tiny pow)
  intro t ht
  have fn := (sp t).mp ht
  apply (pow t).mpr
  intro p hp
  obtain_dep ⟨j,x,jx⟩ := fn.1.1 p hp
  have hit : Entry_d M j x t := ⟨p,jx,hp⟩
  exact (prod p).mpr ⟨j,fn.input_mem_of_pairMember hit,x,fn.output_mem_of_pairMember hit,jx⟩

theoremₛ widen (hw : M.IsOmega w) (hm : M.mem m w)
    (fn : M.IsSetFunctionFromTo pairs t k m) : M.IsSetFunctionFromTo pairs t k w := by
  refine ⟨fn.1,fn.2.1,fun i hi => ?_⟩
  obtain_dep ⟨x,hx,ix⟩ := fn.2.2 i hi
  exact ⟨x,(hw.isOrdinal kp).transitive m hm x hx,ix⟩

private theoremₛ finite_bound (hw : M.IsOmega w) (code : WidthCoding.Codes pairs w E)
    (hk : M.mem k w) (hm : M.mem m w) :
    ∃ d, M.mem d w ∧ (∃ z, M.mem z d) ∧ ∀ t, M.IsSetFunctionFromTo pairs t k m →
      ∃ y, M.mem y d ∧ Entry_d M t y E := by
  obtainₛ X,sp := ⟪k ⟶ m⟫ using pairs
  obtain_dep ⟨D,s,inj⟩ := code
  let ρ := (Definable.nilEnv w).push E
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have rel t y : φ.denote ρ t y ↔ Entry_d M t y E :=
    readₛ entry_sat_l M Z.1 ((ρ.push t).push y) (.bound 1) .newest (.bound 2)
  obtain_dep ⟨n,hn,bound⟩ := WidthCoding.finite_threshold Z hw (finite_words Z hw hk hm sp) φ ρ (by
    intro t ht
    obtain_dep ⟨y,hy,ty⟩ := inj.1.2.2 t ((s t).mpr ⟨k,hk,widen Z hw hm ((sp t).mp ht)⟩)
    exact ⟨y,hy,(rel t y).mpr ty⟩)
  obtain_dep ⟨d,sd,hd⟩ := hw.1.2 n hn
  refine ⟨d,hd,⟨n,sd.predecessor_mem⟩,fun t ft => ?_⟩
  obtain_dep ⟨y,hy,e⟩ := bound t ((sp t).mpr ft)
  exact ⟨y,(sd y).mpr (.inl hy),(rel t y).mp e⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Bound_d / bound_m (a u E i d) in M using I :=
  ⟪(∃ z, z ∈ d) ∧ ∀ k m, entry_sat_l(i,k,u) → entry_sat_l(i,m,a) →
    ∀ t, Formula.satisfies_isFunctionFromTo_iff(t,k,m) → ∃ y ∈ d, entry_sat_l(t,y,E)⟫

/-- The code of any admissible row is below the same old real b. -/
theoremₛ bounds (hw : M.IsOmega w) (code : WidthCoding.Codes pairs w E)
    (fa : Positive_d pairs w a) (fu : Positive_d pairs w u) :
    ∃ b, Positive_d pairs w b ∧ ∀ i d, Entry_d M i d b → Bound_d pairs a u E i d := by
  let ρ := (((Definable.nilEnv w).push a).push u).push E
  let φ : BinarySchema 3 := {
    code := closedₛ bound_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i d : φ.denote ρ i d ↔ Bound_d pairs a u E i d :=
    readₛ bound_sat_l pairs Z.1 ((ρ.push i).push d)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨k,hk,ik⟩ := fu.1.2.2 i hi
    obtain_dep ⟨m,hm,im⟩ := fa.1.2.2 i hi
    obtain_dep ⟨d,hd,pos,cap⟩ := finite_bound Z hw code hk hm
    exact ⟨d,hd,(rel i d).mpr ⟨pos,fun l n il in' =>
      fu.1.1.2 i k l ik il ▸ fa.1.1.2 i m n im in' ▸ cap⟩⟩)
  have cap i d (id : Entry_d M i d b) := (rel i d).mp (law i d id)
  exact ⟨b,⟨fn,fun i d id => (cap i d id).1⟩,cap⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
