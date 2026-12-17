import StemDifference
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! The meager ideal on Baire space. Both the sequence of dense open sets and all finite words are internal. -/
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

/-- R lists cylinders. Each row generates a dense open set. -/
set_predicate DenseRows_d / denseRows_m (w S R) in M :=
  ⟪∀ i ∈ w, ∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ entry_sat_l(i,t,R)⟫

set_predicate Meets_d / meets_m (w S R x) in M :=
  ⟪∀ i ∈ w, ∃ t ∈ S, entry_sat_l(i,t,R) ∧ t ⊆ x⟫

set_predicate Covers_d / covers_m (w S X R) in M :=
  ⟪DenseRows_d(w,S,R) ∧ ∀ x ∈ X, ¬ Meets_d(w,S,R,x)⟫

set_predicate Meager_d / meager_m (w S X) in M :=
  ⟪∃ R, Covers_d(w,S,X,R)⟫

/-- Every basic open set contains a basic open set disjoint from X. -/
set_predicate Nowhere_d / nowhere_m (S X) in M :=
  ⟪∀ s ∈ S, ∃ t ∈ S, s ⊆ t ∧ ∀ x ∈ X, ¬ (t ⊆ x)⟫

set_predicate Misses_d / misses_m (S R X i Y) in M :=
  ⟪∀ x, x ∈ Y ↔ x ∈ X ∧ ¬ (∃ t ∈ S, entry_sat_l(i,t,R) ∧ t ⊆ x)⟫
end

theoremₛ restrict_code (prod : M.IsCartesianProduct pairs W w S)
    (h : Meager_d M w S X) : ∃ R, M.MemberSubset R W ∧ Covers_d M w S X R := by
  obtain_dep ⟨A,dense,fail⟩ := h
  obtainₛ R,mem := ⟪v ∈ W | v ∈ A⟫
  refine ⟨R,fun v hv => ((mem v).mp hv).1,?_,?_⟩
  · intro i hi s hs
    obtain_dep ⟨t,ht,sub,v,vt,hv⟩ := dense i hi s hs
    exact ⟨t,ht,sub,v,vt,(mem v).mpr ⟨(prod v).mpr ⟨i,hi,t,ht,vt⟩,hv⟩⟩
  intro x hx all
  apply fail x hx
  intro i hi
  obtain_dep ⟨t,ht,⟨v,vt,hv⟩,sub⟩ := all i hi
  exact ⟨t,ht,⟨v,vt,((mem v).mp hv).2⟩,sub⟩

/-- A dense-row code and a sequence of nowhere dense sets covering
the given family of reals are interchangeable inside the model. -/
theoremₛ meager_iff :
    Meager_d M w S X ↔ ∃ P F, M.IsSetFunctionFromTo pairs F w P ∧
      (∀ i Y, Entry_d M i Y F → Nowhere_d M S Y) ∧
      ∀ x, M.mem x X → ∃ i Y, Entry_d M i Y F ∧ M.mem x Y := by
  constructor
  · rintro ⟨R,dense,miss⟩
    obtainₛ P,power := ⟪𝒫(X)⟫
    let ρ := (((Definable.nilEnv w).push S).push R).push X
    let φ : BinarySchema 3 := {
      code := closedₛ misses_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have rel i Y : φ.denote ρ i Y ↔ Misses_d M S R X i Y :=
      readₛ misses_sat_l M Z.1 ((ρ.push i).push Y)
        (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := P) (by
      intro i _
      obtainₛ Y,mem := ⟪x ∈ X | ¬ (∃ t ∈ S, entry_sat_l(i,t,R) ∧ t ⊆ x)⟫
      exact ⟨Y,(power Y).mpr (fun x hx => ((mem x).mp hx).1),(rel i Y).mpr mem⟩)
    refine ⟨P,F,fn,?_,?_⟩
    · intro i Y iy s hs
      obtain_dep ⟨t,ht,sub,it⟩ := dense i (fn.input_mem_of_pairMember iy) s hs
      exact ⟨t,ht,sub,fun x hx tx => ((((rel i Y).mp (law i Y iy)) x).mp hx).2 ⟨t,ht,it,tx⟩⟩
    intro x hx
    apply Classical.byContradiction
    intro no
    apply miss x hx
    intro i hi
    obtain_dep ⟨Y,iy⟩ := (fn.2.1 i).mp hi
    exact Classical.byContradiction fun bad =>
      no ⟨i,Y,iy,(((rel i Y).mp (law i Y iy)) x).mpr ⟨hx,bad⟩⟩
  rintro ⟨P,F,fn,thin,cover⟩
  obtainₛ W,prod := ⟪w × S⟫ using pairs
  obtainₛ R,mem := ⟪v ∈ W | ∃ i t Y, kpair_sat_l(v,i,t) ∧ entry_sat_l(i,Y,F) ∧ ∀ x ∈ Y, ¬ (t ⊆ x)⟫
  refine ⟨R,?_,?_⟩
  · intro i hi s hs
    obtain_dep ⟨Y,iy⟩ := (fn.2.1 i).mp hi
    obtain_dep ⟨t,ht,sub,dis⟩ := thin i Y iy s hs
    obtain_dep ⟨v,vt⟩ := (pairs).total i t
    exact ⟨t,ht,sub,v,vt,(mem v).mpr ⟨(prod v).mpr ⟨i,hi,t,ht,vt⟩,i,t,Y,vt,iy,dis⟩⟩
  intro x hx all
  obtain_dep ⟨i,Y,iy,xy⟩ := cover x hx
  obtain_dep ⟨t,_,⟨v,vt,hv⟩,tx⟩ := all i (fn.input_mem_of_pairMember iy)
  obtain_dep ⟨_,j,s,B,vs,jb,miss⟩ := (mem v).mp hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vt vs
  have eq := fn.1.2 i Y B iy jb
  exact miss x (eq ▸ xy) tx

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
