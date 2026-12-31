import PromiseRanks
import PromiseFilter

/-! Ultrafilter limits of individual obstructions to a new digit. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem.Limit
open FilterZF
variable {w X N b B A T s t m p q f g i j a k n y v u r Y F G H J L U E P S : M.Domain}
variable {C R : BinarySchema 1}

section
variable (M : Structure.{u}) (R : BinarySchema 1)

/-- The promise at rank a in row k forbids the digit x. Unused ranks
impose no restriction. -/
set_predicate Block_d / block_m (w L a x k) in M using R :=
  ⟪∃ r f, entry_sat_l(k,r,L) ∧ entry_sat_l(f,a,r) ∧ ¬ binary_pred_anchor_l(rowₛ[w],x,f,w)⟫

set_predicate Often_d / often_m (w L U a x) in M using R :=
  ⟪∃ E ∈ U, ∀ k ∈ E, Block_d(w,L,a,x,k)⟫

private set_predicate Persistent_d / persistent_m (w L a i y E) in M using R :=
  ⟪∃ x, kpair_sat_l(x,i,y) ∧ ∀ k ∈ E, Block_d(w,L,a,x,k)⟫

set_predicate LimitValue_d / limitValue_m (w L U a i y) in M using R :=
  ⟪∃ x, kpair_sat_l(x,i,y) ∧ Often_d(w,L,U,a,x)⟫

set_predicate Guards_d / guards_m (w L U a g) in M using R :=
  ⟪∀ i ∈ w, ∀ y ∈ w, ∀ x, kpair_sat_l(x,i,y) →
    binary_pred_anchor_l(rowₛ[w],x,g,w) → ¬ Often_d(w,L,U,a,x)⟫

end

/-- Every nonempty finite subset of a limit slot is witnessed by one
actual promise. The empty case is kept
separate because a rank may be unused at every index. -/
theoremₛ reflect (hw : M.IsOmega w) (filter : Free pairs w U)
    (ranked : Ranked pairs C w A m s J L)
    (hi : M.mem i w) (fin : Finite_d pairs w X) (nonempty : ∃ y, M.mem y X)
    (sub : ∀ y, M.mem y X → LimitValue_d M R w L U a i y) :
    ∃ F, Admits (M := M) C w s F ∧ ∃ f, M.mem f F ∧ ∀ y, M.mem y X →
      ∃ x, KPair_d M x i y ∧ ¬ Admits (M := M) R w x f := by
  let ρ := ((((Definable.nilEnv w).push w).push L).push a).push i
  let φ : BinarySchema 4 := {
    code := closedₛ persistent_m R (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel y E : φ.denote ρ y E ↔ Persistent_d M R w L a i y E :=
    readₛ persistent_sat_l M R Z.1 ((ρ.push y).push E)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨k,hk,_,hits⟩ := common Z hw filter fin φ ρ (by
    intro y hy
    obtain_dep ⟨x,pair,E,he,test⟩ := sub y hy
    exact ⟨E,he,(rel y E).mpr ⟨x,pair,test⟩⟩) hi
  obtain_dep ⟨p,_,_,F,r,_,ok,kr,inj⟩ := ranked.row k hk
  have see y (hy : M.mem y X) : ∃ f, Entry_d M f a r ∧ ∃ x, KPair_d M x i y ∧
      ¬ Admits (M := M) R w x f := by
    obtain_dep ⟨E,property,ke⟩ := hits y hy
    obtain_dep ⟨x,pair,test⟩ := (rel y E).mp property
    obtain_dep ⟨u,f,ku,fa,bad⟩ := test k ke
    exact ⟨f,ranked.unique k u r ku kr ▸ fa,x,pair,bad⟩
  obtain_dep ⟨z,hz⟩ := nonempty
  obtain_dep ⟨f,fa,_⟩ := see z hz
  refine ⟨F,ok,f,inj.1.input_mem_of_pairMember fa,fun y hy => ?_⟩
  obtain_dep ⟨g,ga,test⟩ := see y hy
  exact inj.2 g f a ga fa ▸ test

include Z in
theoremₛ complement (filter : Free pairs w U) (no : ¬ Often_d M R w L U a v) :
    ∃ E, M.mem E U ∧ ∀ k, M.mem k E → ¬ Block_d M R w L a v k := by
  obtainₛ P,pow := ⟪𝒫(w)⟫
  obtainₛ D,dec := ⟪k ∈ w | block_sat_l[R] (w,L,a,v,k)⟫
  obtainₛ E,sub := ⟪k ∈ w | k ∉ D⟫
  have large := maximal_decides_d kp pow filter.ultra (fun k hk => ((dec k).mp hk).1) sub
  exact ⟨E,large.resolve_left (fun h => no ⟨D,h,fun k hk => ((dec k).mp hk).2⟩),
    fun k hk yes => ((sub k).mp hk).2 ((dec k).mpr ⟨((sub k).mp hk).1,yes⟩)⟩

end Stem.Limit


end InfinitaryCombinatorics.CountableSupport
