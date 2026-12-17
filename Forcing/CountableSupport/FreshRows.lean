import DominatingRows
import PrefixContinuum

/-! A continuum lower bound for iterations that add reals without adding dominating functions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- If every strict prefix misses a Baire real, no family of size
less than the final cofinality can exhaust Baire space. The input
only needs countable supports and proper covering of the final row. -/
theoremₛ missing_of_fresh {cf} (hw : M.IsOmega ω)
    (sys : Row_system_d pairs δ F K b) (supp : Row_system_supp_d pairs true ω F)
    (pr : Proper_d pairs ω D V D)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (fresh : ∀ {α B R}, M.mem α γ → Entry_d M α B F → Entry_d M α R K →
      ∀ (ez : (later).Models ZFC) {j}, PrefixMap Z B R D V U j →
      ∀ {v : (later).Domain}, (later).IsOmega v →
        ∃ g, (later).IsSetFunctionFromTo (pairing ez) g v v ∧ ∀ y, j y ≠ g) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      ∀ ν μ X, (later).IsCofinality (pairing ez) ν (e γ) → μ ∈ ν →
        (later).CardinalLessOrEqual (pairing ez) X μ →
        ¬ (later).IsFunctionSpace (pairing ez) X (e ω) (e ω) := by
  obtain_dep ⟨_,seq⟩ := hc.hasCofinalSequence
  obtain_dep ⟨W,prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  have small := ZF.exists_inclusionInjection zf pairs (show M.MemberSubset ω ω from fun _ h => h)
  have count := ZF.countable_product_l pairs zf hw small small prod
  obtain_dep ⟨ez,e,chk,all,inj,nat,read⟩ :=
    read_with_cover Z hw count sys supp pr (bounded_limit_of_large Z hc large) hd hv gen
  have square := image_product_l (hEN := ez.1) (hPN := KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    e inj all prod
  refine ⟨ez,e,chk,all,inj,nat,?_⟩
  intro ν μ X cof lt size space
  obtain_dep ⟨α,B,R,ha,hb,hr,j,h,old⟩ :=
    common_prefix Z sys seq.isLimitOrdinal.1 hd hv gen ez e chk all inj (W := W) (by
      intro x hx
      obtain_dep ⟨a,P,L,r,aγ,ap,al,_,nr,val⟩ := read x hx
      exact ⟨a,P,L,r,aγ,ap,al,nr,val⟩) cof lt size
      (fun x hx => graph_sub ez square ((space x).mp hx))
  obtain_dep ⟨g,fn,notOld⟩ := fresh ha hb hr ez h nat
  obtain_dep ⟨y,eq⟩ := old g ((space g).mpr fn)
  exact notOld y eq

/-- Combine the lower bound on the Baire space with an independently
proved upper bound on the power set of ω. -/
theoremₛ continuum_of_missing {Q ν} (hw : M.IsOmega ω) (power : M.IsPowerSetOf Q ω)
    (card : M.IsCardinal pairs ν)
    (lower : ∀ μ X, M.mem μ ν → M.CardinalLessOrEqual pairs X μ →
      ¬ M.IsFunctionSpace pairs X ω ω)
    (upper : M.CardinalLessOrEqual pairs Q ν) : M.IsCardinalOf pairs ν Q := by
  refine ⟨card,?_⟩
  apply Structure.Equinumerous.symm zf pairs
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨μ,lt,h,hh⟩ := ZF.ordinal_small_bound_l pairs zf card.1
    (show M.CardinalLess pairs Q ν from ⟨upper,no⟩)
  obtain_dep ⟨X,space⟩ := ZF.exists_functionSpace zf pairs ω ω
  obtain_dep ⟨f,hf⟩ := function_space_bound Z hw power space
  exact lower μ X lt (ZF.exists_compositionInjection zf pairs hf hh) space

end InfinitaryCombinatorics.CountableSupport
