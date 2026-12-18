import BinaryProper
import TraceGuide
import HullChoice

/-! Reflect a prescribed graft to a lifted elementary submodel. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Internal
open RowQuotient
variable {w A T B S p q r x y t s v u n a i k m f g H D E J X Y L j z P F Q C W K V R G N χ I : M.Domain}
variable {b : Bool}
local_alias "ord" => BinaryTree.Order pairs w B S A T b

variable (J : kpair_convention_l.Interpretation M) in
set_predicate LocalGraft_d / localGraft_m (A B n p s r q) in M using J :=
  ⟪q ∈ A ∧ q ⊆ p ∧ (∀ t ∈ p, Formula.satisfies_isFunctionFromTo_iff(t,n,B) → t ∈ q) ∧
    (∀ t ∈ q, s ⊆ t → t ∈ r)⟫

/-- The entire requirement on the new tree is absolute to H(χ).
In particular the condition on the finite front is expressed using
actual functions from n to 2. -/
theoremₛ reflect_graft (hull : Hsub_d pairs w χ I N)
    (an : M.mem A N) (bn : M.mem B N) (nn : M.mem n N)
    (pn : M.mem p N) (sn : M.mem s N) (rn : M.mem r N)
    (good : LocalGraft_d pairs A B n p s r q) :
    ∃ v, M.mem v N ∧ LocalGraft_d pairs A B n p s r v := by
  obtain_dep ⟨hw,reg,lt,hh,_,_,J,_,K,model,sub,elem⟩ := hull
  have tr := ZF.h_transitive_l pairs zf hh
  let L := smdl_structure_l pairs (R := J) sub.source.2.1
  let Y := smdl_structure_l pairs (R := K) sub.target.2.1
  have ext := smem_ext_l pairs sub.source model.2 tr Z.1
  have hp : ∀ x y : L.Domain, ∃ z, Pair_d L z x y := by
    intro x y
    obtainₛ z,hz := ⟪{x.val,y.val}⟫
    exact ⟨⟨z,ZFC.h_pair_l Z hw reg lt hh hz x.property y.property⟩,
      (smem_pair_l pairs sub.source model.2 tr _ x y).mpr hz⟩
  let J' := kpair_interpretation_l L ext hp
  let a : Fin 6 → M.Domain :=
    Fin.cases r (Fin.cases s (Fin.cases p (Fin.cases n (Fin.cases B (fun _ => A)))))
  have ha : ∀ i, M.mem (a i) N :=
    Fin.cases rn (Fin.cases sn (Fin.cases pn (Fin.cases nn (Fin.cases bn (fun _ => an)))))
  let ρ : Env L 6 := ⟨fun i => ⟨a i,sub.subset _ (ha i)⟩,fun _ => ⟨A,sub.subset _ an⟩⟩
  let η : Env Y 6 := ⟨fun i => ⟨a i,ha i⟩,fun _ => ⟨A,an⟩⟩
  let φ : UnarySchema 6 := {
    code := closedₛ localGraft_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law (Q : L.Domain) : φ.denote ρ Q ↔ LocalGraft_d pairs A B n p s r Q.val := by
    have read : φ.denote ρ Q ↔ LocalGraft_d J' (ρ.bound 5) (ρ.bound 4) (ρ.bound 3)
        (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) Q :=
      readₛ localGraft_sat_l J' ext (ρ.push Q)
        (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    have mem := smem_member_l pairs sub.source model.2
    have inc := smem_subset_l pairs sub.source model.2 tr
    have fn := smem_function_l pairs sub.source model.2 tr Z.1 (KP.exists_pair kp) hp
    refine read.trans (and_congr (mem Q (ρ.bound 5)) (and_congr (inc Q (ρ.bound 2))
      (and_congr ⟨?_,?_⟩ ⟨?_,?_⟩)))
    · intro keep t ht ft
      let x : L.Domain := ⟨t,tr p (sub.subset _ pn) t ht⟩
      exact (mem x Q).mp (keep x ((mem x (ρ.bound 2)).mpr ht)
        ((fn x (ρ.bound 3) (ρ.bound 4)).mpr ft))
    · intro keep x hx fx
      exact (mem x Q).mpr (keep _ ((mem x (ρ.bound 2)).mp hx)
        ((fn x (ρ.bound 3) (ρ.bound 4)).mp fx))
    · intro above t ht st
      let x : L.Domain := ⟨t,tr _ Q.property t ht⟩
      exact (mem x (ρ.bound 0)).mp (above x ((mem x Q).mpr ht) ((inc (ρ.bound 1) x).mpr st))
    intro above x hx sx
    exact (mem x (ρ.bound 0)).mpr (above _ ((mem x Q).mp hx) ((inc (ρ.bound 1) x).mp sx))
  obtain_dep ⟨v,hv⟩ := selem_witness_l pairs zf hw sub elem φ ρ η (fun _ => rfl)
    ⟨⟨q,tr A (sub.subset A an) q good.1⟩,(law _).mpr good⟩
  exact ⟨v.val,v.property,(law _).mp hv⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
