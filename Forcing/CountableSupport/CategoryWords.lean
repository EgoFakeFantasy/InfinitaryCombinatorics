import CategoryCodes
import SplittingUpper

/-! Finite words, cylinders and extensions in an arbitrary ZFC model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

theoremₛ graph_le (fs : M.IsSetFunctionFromTo pairs s n w)
    (ht : ∀ i x, Entry_d M i x s → Entry_d M i x t) : M.MemberSubset s t := by
  intro v hv
  obtain_dep ⟨i,x,vx⟩ := fs.1.1 v hv
  obtain_dep ⟨u,ux,hu⟩ := ht i x ⟨v,vx,hv⟩
  exact kpair_unique_l M Z.1 ux vx ▸ hu

theorem entry_le (sub : M.MemberSubset s t) (h : Entry_d M i x s) : Entry_d M i x t :=
  h.elim fun z hz => ⟨z,hz.1,sub z hz.2⟩

theoremₛ longer (fs : M.IsSetFunctionFromTo pairs s n w)
    (ft : M.IsSetFunctionFromTo pairs t m w) (sub : M.MemberSubset s t) :
    M.MemberSubset n m := by
  intro i hi
  obtain_dep ⟨x,ix⟩ := (fs.2.1 i).mp hi
  exact ft.input_mem_of_pairMember (entry_le sub ix)

variable (M : Structure.{u}) in
set_predicate Pad_d / pad_m (s n a i x) in M :=
  ⟪entry_sat_l(i,x,s) ∨ (¬ i ∈ n ∧ Formula.satisfies_extensionalEq_iff_eq(x,a))⟫

/-- Extend any word by one constant, up to an arbitrary ordinal length. -/
theoremₛ pad (fs : M.IsSetFunctionFromTo pairs s n w)
    (sub : M.MemberSubset n m) (ha : M.mem a w) :
    ∃ t, M.IsSetFunctionFromTo pairs t m w ∧ M.MemberSubset s t ∧
      ∀ i, M.mem i m → ¬ M.mem i n → Entry_d M i a t := by
  let ρ := (((Definable.nilEnv w).push s).push n).push a
  let φ : BinarySchema 3 := {
    code := closedₛ pad_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Pad_d M s n a i x :=
    readₛ pad_sat_l M Z.1 ((ρ.push i).push x)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨t,ft,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := m) (Y := w) (by
    intro i _
    by_cases hi : M.mem i n
    · obtain_dep ⟨x,hx,ix⟩ := fs.2.2 i hi
      exact ⟨x,hx,(rel i x).mpr (.inl ix)⟩
    exact ⟨a,ha,(rel i a).mpr (.inr ⟨hi,rfl⟩)⟩)
  refine ⟨t,ft,graph_le Z fs ?_,?_⟩
  · intro i x ix
    have hi := fs.input_mem_of_pairMember ix
    obtain_dep ⟨y,iy⟩ := (ft.2.1 i).mp (sub i hi)
    exact fs.1.2 i y x (((rel i y).mp (law i y iy)).resolve_right fun h => h.1 hi) ix ▸ iy
  intro i hi new
  obtain_dep ⟨x,ix⟩ := (ft.2.1 i).mp hi
  have eq := (((rel i x).mp (law i x ix)).resolve_left
    fun h => new (fs.input_mem_of_pairMember h)).2
  exact eq ▸ ix

theoremₛ append_at (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (fs : M.IsSetFunctionFromTo pairs s n w) (hn : M.mem n w)
    (hi : M.mem i w) (ha : M.mem a w) :
    ∃ t, M.mem t S ∧ M.MemberSubset s t ∧
      ∃ j, M.mem j w ∧ M.mem i j ∧ Entry_d M j a t := by
  obtain_dep ⟨j,hj,nj,ij⟩ := above_two Z hw hn hi
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 j hj
  have sub : M.MemberSubset n m := fun k hk =>
    (sm k).mpr (.inl (((hw.isOrdinal kp).mem hj).transitive n nj k hk))
  obtain_dep ⟨t,ft,st,law⟩ := pad Z fs sub ha
  exact ⟨t,(space t).mpr ⟨m,hm,ft⟩,st,j,hj,ij,
    law j sm.predecessor_mem (fun h => KP.mem_irrefl_d kp j (((hw.isOrdinal kp).mem hj).transitive n nj j h))⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
