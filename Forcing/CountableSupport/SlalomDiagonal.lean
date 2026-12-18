import SlalomPacking

/-! Diagonal union for pointwise slaloms with a variable budget. -/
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

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Select_d / select_m (F i k m j t) in M using I :=
  ⟪∀ s, entry_sat_l(j,s,F) → lists_sat_l(i,s,k,m,t)⟫

variable (M : Structure.{u}) in
set_predicate Merge_d / merge_m (u F i x) in M :=
  ⟪∃ k j s, entry_sat_l(i,k,u) ∧ j ∈ k ∧ entry_sat_l(j,s,F) ∧ entry_sat_l(i,x,s)⟫

/-- At i use just the first u(i) slaloms. Each fixed slalom contributes
to all sufficiently late rows, at a total cost of at most u(i)². -/
theoremₛ diagonal (hw : M.IsOmega w) (pos : Positive_d pairs w a)
    (width : Budget_d pairs w u) (room : Room pairs u h)
    (seq : M.IsSetFunctionFromTo pairs F w W)
    (good : ∀ s, M.mem s W → Fits_d pairs w a u s) :
    ∃ z, Fits_d pairs w a h z ∧ ∀ j s, Entry_d M j s F → ∀ i k x,
      Entry_d M i k u → M.mem j k → Entry_d M i x s → Entry_d M i x z := by
  obtainₛ z,graph,edge := ⟪i,x ∈ w | merge_sat_l(u,F,i,x)⟫ using pairs
  refine ⟨z,⟨graph,?_⟩,?_⟩
  · intro i r m ir im
    obtain_dep ⟨k,hk,ik⟩ := width.1.1.2.2 i (pos.1.input_mem_of_pairMember im)
    let ρ := ((((Definable.nilEnv w).push F).push i).push k).push m
    let φ : BinarySchema 4 := {
      code := closedₛ select_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have rel j t : φ.denote ρ j t ↔ Select_d pairs F i k m j t :=
      readₛ select_sat_l pairs Z.1 ((ρ.push j).push t)
        (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    apply pack Z (pos.2 i m im) (room i k r ik ir) φ ρ
    · intro j hj
      obtain_dep ⟨s,hs,js⟩ := seq.2.2 j ((hw.isOrdinal kp).transitive k hk j hj)
      obtain_dep ⟨t,ht⟩ := (good s hs).2 i k m ik im
      exact ⟨t,ht.1,(rel j t).mpr (fun v jv => seq.1.2 j s v js jv ▸ ht)⟩
    intro x ix
    obtain_dep ⟨l,j,s,il,jl,js,hit⟩ := ((edge i x).mp ix).2.2
    exact ⟨j,width.1.1.1.2 i l k il ik ▸ jl,fun t ht =>
      ((rel j t).mp ht s js).2 x hit⟩
  intro j s js i k x ik jk ix
  obtain ⟨hi,hx⟩ := (good s (seq.output_mem_of_pairMember js)).1.2 i x ix
  exact (edge i x).mpr ⟨hi,hx,k,j,s,ik,jk,js,ix⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
