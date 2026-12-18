import FrechetPreservation
import SplittingNumbers
import YesMetaZFC.SetTheory.Filter.AlmostChain
import YesMetaZFC.SetTheory.Filter.FiniteBase

/-! Finite intersections of internal requirements on a free ultrafilter. -/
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

structure Free (I : kpair_convention_l.Interpretation M) (w U : M.Domain) : Prop where
  ultra : Maximal_d (ℳ := M) w U
  infinite : ∀ E, M.mem E U → ¬ Finite_d I w E

theoremₛ free (hw : M.IsOmega w) : ∃ U, Free pairs w U := by
  obtainₛ O,empty := ⟪∅[M]⟫
  obtain_dep ⟨U,ultra,inf,_⟩ := fi_almost_chain_ultrafilter_l pairs Z hw (S := O)
    (fun x hx => (empty x hx).elim) (fun x hx => (empty x hx).elim)
  exact ⟨U,ultra,inf⟩

/-- Keep the whole large set for the next coordinate of an
iteration. This also handles the empty family. -/
theoremₛ common_set (hw : M.IsOmega w) (filter : Free pairs w U)
    (fin : Finite_d pairs w X) {l} (φ : BinarySchema l) (ρ : Env M l)
    (each : ∀ x, M.mem x X → ∃ E, M.mem E U ∧ φ.denote ρ x E) :
    ∃ T, M.mem T U ∧ ∀ k, M.mem k T → ∀ x, M.mem x X →
      ∃ E, φ.denote ρ x E ∧ M.mem k E := by
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ each
  obtainₛ H,ran := ⟪ranₛ(J)⟫
  obtain_dep ⟨m,hm,size⟩ := fin
  have tiny : Finite_d pairs w H :=
    ⟨m,hm,small_range Z ((hw.isOrdinal kp).mem hm) size fn.1 fn.2.1 ran⟩
  have sub : M.MemberSubset H U := fun E he =>
    ((ran E).mp he).elim fun _ e => fn.output_mem_of_pairMember e
  obtain_dep ⟨T,meet⟩ := fi_meet_l zf w H
  have large := fi_filter_finite_meet_l pairs zf hw filter.ultra.1 tiny sub meet
  refine ⟨T,large,fun k hk x hx => ?_⟩
  obtain_dep ⟨E,_,e⟩ := fn.2.2 x hx
  exact ⟨E,law x E e,((meet k).mp hk).2 E ((ran E).mpr ⟨x,e⟩)⟩

theoremₛ late (hw : M.IsOmega w) (filter : Free pairs w U) (large : M.mem T U)
    (hn : M.mem n w) : ∃ k, M.mem k w ∧ M.mem n k ∧ M.mem k T := by
  have tw := filter.ultra.1.1 T large
  obtain_dep ⟨k,hk,nk⟩ := (Characteristics.infinite_iff Z hw tw).mp (filter.infinite T large) n hn
  exact ⟨k,tw k hk,nk,hk⟩

/-- Select one large set for each of the internally finitely many
requirements. Their intersection still contains arbitrarily late indices,
including when the family of requirements is empty. -/
theoremₛ common (hw : M.IsOmega w) (filter : Free pairs w U)
    (fin : Finite_d pairs w X) {l} (φ : BinarySchema l) (ρ : Env M l)
    (each : ∀ x, M.mem x X → ∃ E, M.mem E U ∧ φ.denote ρ x E) (hn : M.mem n w) :
    ∃ k, M.mem k w ∧ M.mem n k ∧ ∀ x, M.mem x X →
      ∃ E, φ.denote ρ x E ∧ M.mem k E := by
  obtain_dep ⟨A,large,all⟩ := common_set Z hw filter fin φ ρ each
  obtain_dep ⟨k,hk,nk,ka⟩ := late Z hw filter large hn
  exact ⟨k,hk,nk,all k ka⟩

end Stem.Limit


end InfinitaryCombinatorics.CountableSupport
