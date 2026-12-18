import TowerMarkers

/-! Deciding internal families of comparisons modulo finite on one infinite support. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w

private theoremₛ dense (hw : M.IsOmega w)
    (read : ∀ X, M.mem X D ↔ inf X ∧ ¬ Sp_split_d pairs w X A) : Sp_dense_d pairs w D := by
  refine ⟨fun X hx => ((read X).mp hx).1,?_,?_⟩
  · intro X hx
    obtainₛ U,one := ⟪{A}⟫
    obtainₛ O,emp := ⟪∅[M]⟫
    have fu : fin U := ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw emp)
      (fun x => (one x).trans ⟨Or.inr,fun h => h.elim (fun hx => (emp x hx).elim) id⟩)
    obtain_dep ⟨Y,sub,big,no⟩ := sp_finite_unsplit_on_l pairs zf hw fu X hx.2
    exact ⟨Y,(read Y).mpr ⟨⟨fun n hn => hx.1 n (sub n hn),big⟩,no A ((one A).mpr rfl)⟩,below Z hw sub⟩
  intro X hx Y hy le
  exact (read Y).mpr ⟨hy,sp_unsplit_mono_l pairs zf hw le ((read X).mp hx).2⟩

theoremₛ unsplit (hw : M.IsOmega w) (po : ord p) (closed : Closed pairs w p) (hs : inf s)
    (size : card U p) : ∃ t, inf t ∧ fe t s ∧ ∀ A, M.mem A U → ¬ Sp_split_d pairs w t A := by
  obtainₛ P,hp := ⟪𝒫(w)⟫
  obtainₛ V,hv := ⟪𝒫(P)⟫
  obtainₛ F,fn,read := ⟪A ∈ U ↦ D ∈ V | ∀ X, X ∈ D ↔
    sp_inf_sat_l(w,X) ∧ ¬ sp_split_sat_l(w,X,A)⟫ using pairs
  case total =>
    intro A _
    obtainₛ D,cut := ⟪X ∈ P | sp_inf_sat_l(w,X) ∧ ¬ sp_split_sat_l(w,X,A)⟫ using pairs
    exact ⟨D,fun X => (cut X).trans ⟨And.right,fun b => ⟨(hp X).mpr b.1.1,b⟩⟩⟩
  case unique =>
    exact fun _ _ B C b c => Z.1.eq_of_same_members B C fun x => (b x).trans (c x).symm
  case bound =>
    exact fun _ D _ d => (hv D).mpr (fun X hx => (hp X).mpr ((d X).mp hx).1.1)
  obtainₛ G,ran := ⟪ranₛ(F)⟫
  obtain_dep ⟨t,ht,ts,all⟩ := distribute Z hw po closed hs (small_range Z po size fn.1 fn.2.1 ran) (by
    intro D hd
    obtain_dep ⟨A,ad⟩ := (ran D).mp hd
    exact dense Z hw ((read A D).mp ad).2)
  refine ⟨t,ht,ts,?_⟩
  intro A ha
  obtain_dep ⟨D,_,ad⟩ := fn.2.2 A ha
  exact ((((read A D).mp ad).2 t).mp (all D ((ran D).mpr ⟨A,ad⟩))).2

/-- A single refinement decides each test. Cutoffs can depend on the
test, and no decision is made between two arbitrary external classes. -/
theoremₛ decide_tests (hw : M.IsOmega w) (po : ord p) (closed : Closed pairs w p) (hs : inf s)
    (size : card A p) {P : M.Domain → M.Domain → Prop} {k : Nat} (φ : BinarySchema k) (ρ : Env M k)
    (rel : ∀ i n, φ.denote ρ i n ↔ P i n) :
    ∃ t, inf t ∧ fe t s ∧ ∀ i, M.mem i A → along t (P i) ∨ along t (fun n => ¬ P i n) := by
  obtain_dep ⟨_,_,F,fn,read⟩ := ZF.fiber_function_l pairs zf φ ρ A w
  obtainₛ U,ran := ⟪ranₛ(F)⟫
  obtain_dep ⟨t,ht,ts,all⟩ := unsplit Z hw po closed hs (small_range Z po size fn.1 fn.2.1 ran)
  refine ⟨t,ht,ts,?_⟩
  intro i hi
  obtain_dep ⟨Y,_,iy⟩ := fn.2.2 i hi
  have test := ((read i Y).mp iy).2
  by_cases le : fe t Y
  · exact .inl (Along.mono Z ((subset_iff Z).mp le) fun n hn => (rel i n).mp ((test n).mp hn).2)
  have avoid : Fe_orth_d pairs w t Y :=
    Classical.byContradiction fun no => all Y ((ran Y).mpr ⟨i,iy⟩) ⟨no,le⟩
  obtain_dep ⟨E,ef,h⟩ := avoid
  exact .inr ⟨E,ef,fun n hn ne p => ne (h n hn ((test n).mpr ⟨ht.1 n hn,(rel i n).mpr p⟩))⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
