import NarrowSlots

/-! The finite liminf dichotomy for arbitrary widths. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open YesMetaZFC.SetTheory.Combinatorics
variable {w h k A J E L i j f g s B X Y v R P N m t F H c a b D : M.Domain}

section
variable (M : Structure.{u})
set_predicate Above_d / above_m (w h j) in M :=
  ⟪∃ t ∈ w, ∀ i ∈ w, i ∉ t → ∃ b ∈ w, entry_sat_l(i,b,h) ∧ j ∈ b⟫

set_predicate Liminf_d / liminf_m (w h m) in M :=
  ⟪m ∈ w ∧ ¬ Above_d(w,h,m) ∧ ∀ j ∈ m, Above_d(w,h,j)⟫
end

include Z in
/-- The first level that the widths do not eventually exceed.
This is the finite liminf, not a global width bound. -/
theoremₛ finite_liminf (hw : M.IsOmega w) (no : ¬ Diverges M w h) :
    ∃ m, Liminf_d M w h m := by
  have ex : ∃ k, M.mem k w ∧ ¬ Above_d M w h k :=
    Classical.byContradiction fun none => no fun j hj =>
      Classical.byContradiction fun bad => none ⟨j,hj,bad⟩
  obtain_dep ⟨k,hk,off⟩ := ex
  let ρ := ((Definable.nilEnv w).push w).push h
  let φ : UnarySchema 2 := {code := closedₛ .neg (above_m (.bound 2) (.bound 1) .newest)}
  have read j : φ.denote ρ j ↔ ¬ Above_d M w h j :=
    not_congr (readₛ above_sat_l M Z.1 (ρ.push j) (.bound 2) (.bound 1) .newest)
  have ord := hw.isOrdinal kp
  obtain_dep ⟨m,mo,fail,min⟩ := ZF.ordinal_min_l zf φ ρ (ord.mem hk) ((read k).mpr off)
  have mw : M.mem m w := by
    rcases KP.ordinal_trichotomy_l kp mo (ord.mem hk) with eq | lt | gt
    · exact eq.symm ▸ hk
    · exact ord.transitive k hk m lt
    exact (min k gt ((read k).mpr off)).elim
  exact ⟨m,mw,(read m).mp fail,fun j hj =>
    Classical.byContradiction fun bad => min j hj ((read j).mpr bad)⟩

theoremₛ narrow (hw : M.IsOmega w) (fh : M.IsSetFunctionFromTo pairs h w w)
    (lim : Liminf_d M w h m) : Narrow M w h m := by
  have ord := hw.isOrdinal kp
  intro t ht
  obtain_dep ⟨a,sa,ha⟩ := hw.1.2 t ht
  apply Classical.byContradiction
  intro no
  apply lim.2.1
  refine ⟨a,ha,?_⟩
  intro i hi late
  obtain_dep ⟨b,hb,ib⟩ := fh.2.2 i hi
  refine ⟨b,hb,ib,?_⟩
  have ti : M.mem t i := by
    rcases ord.wellOrder.linear.compare i hi t ht with eq | lt | gt
    · exact (late ((sa i).mpr (.inr eq))).elim
    · exact (late ((sa i).mpr (.inl lt))).elim
    exact gt
  rcases ord.compare_eq_l Z.1 lim.1 hb with eq | lt | gt
  · subst b
    exact (no ⟨i,hi,ti,fun d id => (fh.1.2 i m d ib id) ▸ fun _ h => h⟩).elim
  · exact lt
  exact (no ⟨i,hi,ti,fun d id => (fh.1.2 i b d ib id) ▸
    (ord.mem lim.1).transitive.memberSubset gt⟩).elim

theoremₛ capture_below (fh : M.IsSetFunctionFromTo pairs h w w)
    (lim : Liminf_d M w h m) (size : M.CardinalLessOrEqual pairs A m)
    (family : ∀ f, M.mem f A → M.IsSetFunctionFromTo pairs f w w) :
    ∃ s, M.IsSetRelationOn pairs s w ∧ Bounded pairs w h s ∧
      ∀ f, M.mem f A → Captures M w f s :=
  indexed_slots Z fh lim.2.2 size family

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
