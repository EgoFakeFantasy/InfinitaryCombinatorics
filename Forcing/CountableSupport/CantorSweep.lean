import CantorCompact

/-! Bound indices on compact sets and approximate opens by finite levels. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (M : Structure.{u}) in
set_predicate All_d / all_m (H U n) in M :=
  ⟪∀ x ∈ U, entry_sat_l(n,x,H)⟫

include Z in
/-- Bound a locally available index on a compact piece. The sections
are given by one relation, and need not be increasing. -/
theoremₛ sweep (hw : M.IsOmega w) (power : pow P w) (cl : Clopen_d M w P A)
    (local' : ∀ x, M.mem x A → ∃ n, M.mem n w ∧ ∃ m, M.mem m w ∧
      ∀ y, M.mem y P → Agree_d M m x y → Entry_d M n y H) :
    ∃ b, M.mem b w ∧ ∀ x, M.mem x A → ∃ n, M.mem n b ∧ Entry_d M n x H := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ I,good := ⟪U ∈ Q | clopen_sat_l(w,P,U) ∧ ∃ n ∈ w, all_sat_l(H,U,n)⟫
  obtain_dep ⟨J,fj,sub,cov⟩ := compact_piece Z hw power cl (I := I)
    (fun U h => open_of_clopen ((good U).mp h).2.1) (by
      intro x hx
      obtain_dep ⟨n,hn,m,hm,near⟩ := local' x hx
      obtain_dep ⟨U,cyl⟩ := tube Z P m x
      have cu := clopen_tube hm cyl
      refine ⟨U,(good U).mpr ⟨(pq U).mpr cu.1,cu,n,hn,?_⟩,
        (cyl x).mpr ⟨cl.1 x hx,agree_self m x⟩⟩
      intro y hy
      obtain ⟨yp,h⟩ := (cyl y).mp hy
      exact near y yp h)
  let ρ := (Definable.nilEnv w).push H
  let φ : BinarySchema 1 := {
    code := closedₛ all_m (.bound 2) (.bound 1) .newest }
  have rel U n : φ.denote ρ U n ↔ All_d M H U n :=
    readₛ all_sat_l M Z.1 ((ρ.push U).push n)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨b,hb,chosen⟩ := finite_threshold Z hw fj φ ρ (by
    intro U hu
    obtain_dep ⟨n,hn,h⟩ := ((good U).mp (sub U hu)).2.2
    exact ⟨n,hn,(rel U n).mpr h⟩)
  refine ⟨b,hb,?_⟩
  intro x hx
  obtain_dep ⟨U,hu,xu⟩ := cov x hx
  obtain_dep ⟨n,_,nb,h⟩ := chosen U hu
  exact ⟨n,nb,(rel U n).mp h x xu⟩

include Z in
theoremₛ sweep_formula (hw : M.IsOmega w) (power : pow P w) (cl : Clopen_d M w P A)
    {l : Nat} (φ : BinarySchema l) (ρ : Env M l)
    (local' : ∀ x, M.mem x A → ∃ n, M.mem n w ∧ ∃ m, M.mem m w ∧
      ∀ y, M.mem y P → Agree_d M m x y → φ.denote ρ n y) :
    ∃ b, M.mem b w ∧ ∀ x, M.mem x A → ∃ n, M.mem n b ∧ φ.denote ρ n x := by
  obtain_dep ⟨H,_,edge⟩ := name_rows_l M kp (ZF.separates_l zf) φ ρ P w
  obtain_dep ⟨b,hb,bound⟩ := sweep Z hw power cl (H := H) (by
    intro x hx
    obtain_dep ⟨n,hn,m,hm,near⟩ := local' x hx
    exact ⟨n,hn,m,hm,fun y hy h => (edge n y).mpr ⟨hn,hy,near y hy h⟩⟩)
  refine ⟨b,hb,?_⟩
  intro x hx
  obtain_dep ⟨n,hn,h⟩ := bound x hx
  exact ⟨n,hn,((edge n x).mp h).2.2⟩

variable (M : Structure.{u}) in
set_predicate Layer_d / layer_m (P X n B) in M :=
  ⟪∀ y, y ∈ B ↔ y ∈ P ∧ inside_sat_l(P,X,n,y)⟫

include Z in
theoremₛ layer (P X n : M.Domain) : ∃ B, Layer_d M P X n B := by
  obtainₛ B,cut := ⟪y ∈ P | inside_sat_l(P,X,n,y)⟫
  exact ⟨B,cut⟩

theorem layer_sub (h : Layer_d M P X n B) : M.MemberSubset B X :=
  fun x hx => ((h x).mp hx).2 x ((h x).mp hx).1 (agree_self n x)

theorem clopen_layer (hn : M.mem n w) (h : Layer_d M P X n B) : Clopen_d M w P B := by
  refine ⟨fun x hx => ((h x).mp hx).1,n,hn,?_⟩
  intro x hx y hy xy
  exact (h y).mpr ⟨hy,fun z hz yz => ((h x).mp hx).2 z hz (link xy yz)⟩

theorem layer_mono (a : Layer_d M P X n A) (b : Layer_d M P X m B) (nm : M.MemberSubset n m) :
    M.MemberSubset A B := by
  intro x hx
  obtain ⟨xp,h⟩ := (a x).mp hx
  exact (b x).mpr ⟨xp,fun y hy eq => h y hy (trim nm eq)⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
