import Formalizations.CHBracket.CountableWitnesses
import Formalizations.CHBracket.MembershipIso
import InfinitaryCombinatorics.Constructible.SmallUniverse

/-!
# The full set universe and the canonical graph model

The isomorphism covers every set on both sides, without a rank cutoff.
It transports arbitrary sentences of the original Project language.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

open YesMetaZFC.Model.SmallGraph InfinitaryCombinatorics.Constructible.Universe

abbrev sets : Structure.{1} := ⟨𝕍,⟨∅⟩,fun x y => x ∈ y⟩

theorem sets_ext : Extensional sets := ⟨fun _ _ h => ZFSet.ext h⟩

namespace Graph

def build (x : 𝕍) (f : ∀ y, y ∈ x → SG_set.{0}) : SG_set.{0} :=
  collect (fun i : Shrink.{0} ↥x =>
    f ((equivShrink ↥x).symm i).val ((equivShrink ↥x).symm i).property)

def code : 𝕍 → SG_set.{0} := ZFSet.mem_wf.fix (C := fun _ => SG_set.{0}) build

theorem members (x : 𝕍) (a : SG_set.{0}) : a ∈ code x ↔ ∃ y ∈ x, a = code y := by
  have eq : code x = build x (fun y _ => code y) := ZFSet.mem_wf.fix_eq _ x
  rw [eq,build]
  refine (mem_collect (fun i : Shrink.{0} ↥x => code ((equivShrink ↥x).symm i).val) a).trans ⟨fun ⟨i,h⟩ => ⟨_,((equivShrink ↥x).symm i).property,h⟩,?_⟩
  rintro ⟨y,t,rfl⟩
  exact ⟨equivShrink.{0} ↥x ⟨y,t⟩,by simp⟩

theorem inj : Function.Injective code := by
  intro x
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    intro y e
    apply ZFSet.ext
    intro z
    constructor
    · intro m
      have a := (members x _).mpr ⟨_,m,rfl⟩
      obtain ⟨w,k,t⟩ := (members y _).mp (e ▸ a)
      exact (ih _ m t).symm ▸ k
    intro m
    have a := (members y _).mpr ⟨_,m,rfl⟩
    obtain ⟨w,k,t⟩ := (members x _).mp (e.symm ▸ a)
    exact ih _ k t.symm ▸ k

theorem onto : Function.Surjective code := by
  intro a
  induction a using SG_set.mem_wf.induction with
  | h a ih =>
    obtain ⟨I,g,s⟩ := SG_set.small_presentation a
    have pre (i : I) := ih (g i) ((s _).mpr ⟨i,rfl⟩)
    choose f h using pre
    refine ⟨ZFSet.range f,SG_set.ext fun b => ?_⟩
    rw [members,s]
    constructor
    · rintro ⟨y,m,rfl⟩
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp m
      exact ⟨_,h i⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,ZFSet.mem_range.mpr ⟨i,rfl⟩,(h i).symm⟩

def iso : MembershipIso sets V.{0} where
  f := Equiv.ofBijective code ⟨inj,onto⟩
  exactMem x y := by
    change (x : 𝕍) ∈ (y : 𝕍) ↔ code x ∈ code y
    rw [members]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,t,e⟩ => (inj e).symm ▸ t⟩

theorem sentence (φ : Sentence) : sets.SatisfiesSentence φ ↔ V.{0}.SatisfiesSentence φ := by
  let a := sets.nonempty.some
  rw [Object.at_env φ a,Object.at_env φ (iso.f a)]
  have t := iso.holds φ.formula (⟨Fin.elim0,fun _ => a⟩ : Env sets 0)
  convert t using 2
  exact congrArg₂ Env.mk (Subsingleton.elim _ _) rfl

end Graph

theorem sets_zfc : sets.Models ZFC :=
  ⟨sets_ext,fun t h => (Graph.sentence t).mpr (sg_project_zfc.2 _ h)⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
