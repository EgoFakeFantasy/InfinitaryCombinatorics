import InfinitaryCombinatorics.Forcing.Boolean.Cells
import FiniteCharacter

/-! Maximal independent extensions by internal finite character.
All finite positive and negative parts live in the given model. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P F : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z)))
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z

/-- The only new generator is s. Delete it from the two finite parts,
then take the appropriate side of the old cell. -/
theoremₛ free_insert {s H} (free : Free_d pairs w F) (sub : M.MemberSubset s w)
    (cut : SplitCells_d pairs w F s) (add : ∀ x, M.mem x H ↔ M.mem x F ∨ x = s) :
    Free_d pairs w H := by
  refine ⟨fun x hx => ((add x).mp hx).elim (free.1 x) (fun eq => eq.symm ▸ sub),?_⟩
  intro p q hp hq dis
  obtainₛ a, ha := ⟪x ∈ p | x ≠ s⟫
  obtainₛ b, hb := ⟪x ∈ q | x ≠ s⟫
  have old {t u} (ht : FinitePart_d pairs w H t)
      (hu : ∀ x, M.mem x u ↔ M.mem x t ∧ x ≠ s) : FinitePart_d pairs w F u := by
    refine ⟨fun x hx => ?_,ZF.finite_subset_l pairs zf ht.2 (fun x h => ((hu x).mp h).1)⟩
    obtain ⟨xt,ne⟩ := (hu x).mp hx
    exact ((add x).mp (ht.1 x xt)).resolve_right ne
  have apart : Separate_d M a b :=
    fun x xa xb => dis x ((ha x).mp xa).1 ((hb x).mp xb).1
  obtain_dep ⟨C,cell,_⟩ := free.2 a b (old hp ha) (old hq hb) apart
  have both := cut a b (old hp ha) (old hq hb) apart C cell
  obtainₛ D, law := ⟪i ∈ w | (∀ x ∈ p, i ∈ x) ∧ (∀ x ∈ q, i ∉ x)⟫
  refine ⟨D,⟨fun i hi => ((law i).mp hi).1,fun i hi =>
    (law i).trans (and_iff_right hi)⟩,fun n hn => ?_⟩
  have pick : ∃ i, M.mem i w ∧ ¬ M.mem i n ∧ M.mem i C ∧
      (M.mem s p → M.mem i s) ∧ (M.mem s q → ¬ M.mem i s) := by
    by_cases sp : M.mem s p
    · obtain_dep ⟨i,hi,ge,ic,is'⟩ := both.1 n hn
      exact ⟨i,hi,ge,ic,fun _ => is',fun sq => (dis s sp sq).elim⟩
    obtain_dep ⟨i,hi,ge,ic,is'⟩ := both.2 n hn
    exact ⟨i,hi,ge,ic,fun h => (sp h).elim,fun _ => is'⟩
  obtain_dep ⟨i,hi,ge,ic,yes,no⟩ := pick
  obtain ⟨pos,neg⟩ := (cell.2 i hi).mp ic
  refine ⟨i,hi,ge,(law i).mpr ⟨hi,fun x hx => ?_,fun x hx => ?_⟩⟩
  · by_cases eq : x = s
    · subst x
      exact yes hx
    exact pos x ((ha x).mpr ⟨hx,eq⟩)
  by_cases eq : x = s
  · subst x
    exact no hx
  exact neg x ((hb x).mpr ⟨hx,eq⟩)

include hw

/-- Extend a free family to a maximal one inside the given ZFC model. -/
theoremₛ extend_free (power : M.IsPowerSetOf P w) (free : Free_d pairs w F) :
    ∃ A, M.MemberSubset F A ∧ M.MemberSubset A P ∧ MaxFree_d pairs w A := by
  obtainₛ Q, pq := ⟪𝒫(P)⟫
  obtainₛ E, el := ⟪H ∈ Q | F ⊆ H ∧ free_sat_l(w,H)⟫ using pairs
  have sub H (h : M.mem H E) := (pq H).mp ((el H).mp h).1
  have seed : M.mem F E := (el F).mpr
    ⟨(pq F).mpr (fun x hx => (power x).mpr (free.1 x hx)),fun _ hx => hx,free⟩
  have closed : FiniteCharacter.Closed pairs w P E := by
    intro G g finite
    obtainₛ A, un := ⟪F ∪ G⟫
    have ap : M.MemberSubset A P := fun x hx => ((un x).mp hx).elim (sub _ seed x) (g x)
    refine ⟨A,(el A).mpr ⟨(pq A).mpr ap,fun x h => (un x).mpr (.inl h),
      fun x hx => (power x).mp (ap x hx),?_⟩,fun x h => (un x).mpr (.inr h)⟩
    intro p q hp hq
    obtainₛ U, hu := ⟪p ∪ q⟫
    obtainₛ D, hd := ⟪x ∈ U | x ∈ G⟫
    have fin := ZF.finite_union_l pairs zf hw hp.2 hq.2 hu
    obtain_dep ⟨B,b,db⟩ := finite D (fun x hx => ((hd x).mp hx).2)
      (ZF.finite_subset_l pairs zf fin (fun x hx => ((hd x).mp hx).1))
    obtain ⟨_,fb,ok⟩ := (el B).mp b
    have ub x (xu : M.mem x U) : M.mem x B := by
      have xa := ((hu x).mp xu).elim (hp.1 x) (hq.1 x)
      exact ((un x).mp xa).elim (fb x) (fun xg => db x ((hd x).mpr ⟨xu,xg⟩))
    exact ok.2 p q ⟨fun x hx => ub x ((hu x).mpr (.inl hx)),hp.2⟩
      ⟨fun x hx => ub x ((hu x).mpr (.inr hx)),hq.2⟩
  obtain_dep ⟨A,b,maximal⟩ := FiniteCharacter.maximal Z hw sub ⟨F,seed⟩ closed
  obtain ⟨_,fa,good⟩ := (el A).mp b
  refine ⟨A,fa,sub A b,good,?_⟩
  intro s hs cut
  obtainₛ H, law := ⟪x ∈ P | x ∈ A ∨ x = s⟫
  have add x : M.mem x H ↔ M.mem x A ∨ x = s :=
    ⟨fun h => ((law x).mp h).2,fun h =>
      (law x).mpr ⟨h.elim (sub A b x) (fun e => e.symm ▸ (power s).mpr hs),h⟩⟩
  have ah : M.MemberSubset A H := fun x hx => (add x).mpr (.inl hx)
  have h : M.mem H E := (el H).mpr ⟨(pq H).mpr (fun x hx => ((law x).mp hx).1),
    fun x hx => ah x (fa x hx),free_insert Z good hs cut add⟩
  have sa := maximal H h ah s ((add s).mpr (.inr rfl))
  obtainₛ L, single := ⟪{s}⟫
  obtainₛ O, empty := ⟪∅[M]⟫
  have pos : FinitePart_d pairs w A L :=
    ⟨fun x hx => ((single x).mp hx).symm ▸ sa,ZF.finite_insert_l pairs zf hw
      (ZF.finite_empty_l pairs zf hw empty) (a := s) (fun x =>
        (single x).trans (or_iff_right (empty x)).symm)⟩
  have neg : FinitePart_d pairs w A O :=
    ⟨fun x hx => (empty x hx).elim,ZF.finite_empty_l pairs zf hw empty⟩
  have dis : Separate_d M L O := fun x _ => empty x
  obtain_dep ⟨C,cell,_⟩ := good.2 L O pos neg dis
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨n,hn,_,nc,ns⟩ := (cut L O pos neg dis C cell).2 o ho
  exact ns (((cell.2 n hn).mp nc).1 s ((single s).mpr rfl))

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
