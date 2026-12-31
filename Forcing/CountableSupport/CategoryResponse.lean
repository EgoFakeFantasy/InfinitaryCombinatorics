import CategoryCosts
import CategoryOrder

/-! One pattern working for every member of a family below the covering number. -/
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

section
variable (M : Structure.{u})

set_predicate Response_d / response_m (w N J p X h) in M :=
  ⟪∀ g ∈ N, Values.eventually_sat_l(w,h,g) →
      ∀ Y, exceptions_sat_l(w,N,J,p,g,Y) → X ⊆ Y⟫

set_predicate Obstruction_d / obstruction_m (w N J X B) in M :=
  ⟪∀ p ∈ N, ¬ p ∈ B → ∃ h ∈ N, Response_d(w,N,J,p,X,h)⟫
end

/-- The order of choice matters. First avoid a meager set of patterns
depending on X. Only then choose the bound h associated to the pattern.
The resulting containment holds for every g eventually dominating h. -/
theoremₛ respond (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (hx : Member_d M w S N X) :
    ∃ B, Member_d M w S N B ∧ Obstruction_d M w N J X B := by
  obtain_dep ⟨sub,R,dense,miss⟩ := hx
  obtain_dep ⟨B,bad,ready⟩ := ready_except Z hw space dense
  refine ⟨B,bad,fun p hp out => ?_⟩
  obtain_dep ⟨h,hh,pay⟩ := budgets Z hw space plan (ready p hp out)
  refine ⟨h,hh,fun g hg le Y test x hx => (test x).mpr ⟨sub x hx,fun often => ?_⟩⟩
  exact miss x hx (successful Z hw ((space.2 h).mp hh) ((space.2 g).mp hg) pay le often)

theoremₛ common_pattern (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (ord : M.IsOrdinal k)
    (no : (membership M w S N).Below pairs k)
    (size : M.CardinalLessOrEqual pairs A k) (all : ∀ X, M.mem X A → Member_d M w S N X) :
    ∃ p, M.mem p N ∧ ∀ X, M.mem X A → ∃ h, M.mem h N ∧ Response_d M w N J p X h := by
  obtain_dep ⟨D,mem⟩ := ideal Z w S N
  let ρ := (((Definable.nilEnv w).push w).push N).push J
  let φ : BinarySchema 3 := {
    code := closedₛ obstruction_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X B : φ.denote ρ X B ↔ Obstruction_d M w N J X B :=
    readₛ obstruction_sat_l M Z.1 ((ρ.push X).push B)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := D) (by
    intro X hx
    obtain_dep ⟨B,hb,ok⟩ := respond Z hw space plan (all X hx)
    exact ⟨B,(mem B).mpr hb,(rel X B).mpr ok⟩)
  obtainₛ C,ran := ⟪ranₛ(F)⟫
  obtain_dep ⟨p,hp,out⟩ := no C (small_range Z ord size fn.1 fn.2.1 ran) (by
    intro B hb
    obtain_dep ⟨X,xb⟩ := (ran B).mp hb
    exact (mem B).mp (fn.output_mem_of_pairMember xb))
  refine ⟨p,hp,fun X hx => ?_⟩
  obtain_dep ⟨B,xb⟩ := (fn.2.1 X).mp hx
  exact (rel X B).mp (law X B xb) p hp (out B ((ran B).mpr ⟨X,xb⟩))

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
