import InfinitaryCombinatorics.InnerModel.Lists.Statement
import SquareStatement

/-! # The Jensen width predicate supplies all local club lists

There is no dependence on the cofinality tested in the conclusion.
In particular the same internal function of families works for every
test. We use the existing object formula for weak square.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}

open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Width
open InfinitaryCombinatorics.Jensen.Square

def WeakAt (Z : M.Models ZF) (χ μ : M.Domain) : Prop :=
  ∃ S, Limits μ S ∧ ∃ D, Families Z χ μ S D

theoremₛ weak_sat (Z : M.Models ZF) {n} (ρ : Env M n) (χ μ : Term n) :
    Formula.satisfies ρ (weak_m χ μ) ↔ WeakAt Z (χ.eval ρ) (μ.eval ρ) := by
  simp only [weak_m,WeakAt,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    limits_sat,families_sat Z,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
  rfl

section
variable (Z : M.Models ZF)
local_alias "I" => pairs Z
variable {χ μ S D A C γ : M.Domain}

theoremₛ shortClub_of_admissible (ord : M.IsOrdinal χ) (mo : M.IsOrdinal μ)
    (lim : Limits μ S) (gs : M.mem γ S) (adm : Admissible χ S D γ C) :
    ShortClub I χ γ C := by
  obtain_dep ⟨τ,r,le,rank⟩ :=
    (short_iff_rank Z ord (mo.mem ((lim γ).mp gs).1) adm.1.1).mp adm.2.1
  exact ⟨club_iff.mp adm.1,τ,r,rank,le⟩

theoremₛ row_of_families (ord : M.IsOrdinal χ) (mo : M.IsOrdinal μ)
    (lim : Limits μ S) (fam : Families Z χ μ S D) (edge : M.PairMember I γ A D) :
    ListRow I χ γ A := by
  obtain_dep ⟨_,_,_,_,fn,data⟩ := fam
  obtain_dep ⟨_,width,rows⟩ := data γ A edge
  exact ⟨width,fun B ba =>
    shortClub_of_admissible Z ord mo lim (fn.bound_l edge).1 (rows B ba)⟩

theoremₛ lists_of_weak (ord : M.IsOrdinal χ) (mo : M.IsOrdinal μ)
    (weak : WeakAt Z χ μ) (ν : M.Domain) : ListLaw I χ μ ν := by
  obtain_dep ⟨S,lim,D,fam⟩ := weak
  have row := fun γ A h => row_of_families Z ord mo lim fam (γ := γ) (A := A) h
  obtain_dep ⟨_,_,_,_,fn,data⟩ := fam
  refine ⟨D,fun β bm l => ?_,fun γ gm cf => ?_⟩
  · obtain_dep ⟨P,_,bp⟩ := fn.2.1 β ((lim β).mpr ((limit_iff mo bm).mpr l))
    exact ⟨P,bp,row β P bp⟩
  obtain_dep ⟨_,seq⟩ := cf.hasCofinalSequence
  have gs := (lim γ).mpr ((limit_iff mo gm).mpr seq.isLimitOrdinal)
  obtain_dep ⟨P,_,gp⟩ := fn.2.1 γ gs
  obtain_dep ⟨⟨C,cp⟩,_,all⟩ := data γ P gp
  have short := (row γ P gp).2 C cp
  refine ⟨C,short.1,short.2,fun β bg acc A ba => ?_⟩
  obtain_dep ⟨_,B,T,bb,tb,cut⟩ := (all C cp).2.2 β ((acc_iff bg).mpr acc)
  obtain rfl := Transitions.value_unique fn bb ba
  exact ⟨T,tb,cut⟩

theoremₛ WeakAt.of_square (ne : ∃ x, M.mem x χ) (sq : Holds χ μ) : WeakAt Z χ μ := by
  obtain_dep ⟨S,lim,_,sys⟩ := sq
  exact ⟨S,lim,weak_of_square Z ne sys⟩

set_predicate WeakListsLaw / weakListsLaw_m () in M using Z, I, Z.1 :=
  ⟪∀ χ μ, Formula.satisfies_isOrdinal_iff(χ) → Formula.satisfies_isOrdinal_iff(μ) →
    weak_sat(χ,μ) → ∀ ν, ListLaw(χ,μ,ν)⟫

end

def weakLists : Sentence := ⟨weakListsLaw_m,weakListsLaw_m_freeClosed⟩

theoremₛ weakLists_iff (Z : M.Models ZF) :
    M.SatisfiesSentence weakLists ↔ WeakListsLaw Z := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed weakLists f).symm.trans
    (weakListsLaw_sat_l Z (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ weakLists_derives : Derives ZF weakLists := by
  apply Jensen.of_models .extensionality
  intro N h
  exact (weakLists_iff h).mpr (fun _ _ a b weak ν => lists_of_weak h a b weak ν)

end InfinitaryCombinatorics.DoddJensen.Guessing
