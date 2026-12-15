import InfinitaryCombinatorics.PCF.SpectralAtomRestart

/-!
# The terminal first cohort

Take a maximum only among bad cuts in progressive products of
actual ranks. The product used at the maximum need not be the
original one; its spectrum still lies in the original spectrum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- Singular aleph fixed points accumulated by true ranks of the product. -/
def FixedFrontier (a : I → Cardinal.{u}) : Set Cardinal.{u} :=
  {μ | μ.IsSingular ∧ ℵ_ μ.ord = μ ∧ ∀ χ < μ, ∃ ν, Possible a ν ∧ χ < ν ∧ ν < μ}

/-- Embed every exceptional cut of a progressive product of true
ranks into the original frontier. -/
theorem WideTrace.frontier (w : WideTrace b μ)
    (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x) : μ ∈ FixedFrontier a := by
  have reg (x) := (hb x).1
  refine ⟨w.1.singular reg hx,w.fixed reg hx,fun χ h => ?_⟩
  obtain ⟨x,lo,hi⟩ := w.1.2 χ h
  exact ⟨_,hb x,lo,hi⟩

/-- A terminal obstruction needs more than μ singleton traces, not
merely more than μ ranks in its first cohort. -/
def AtomExcess (a : I → Cardinal.{u}) (μ : Cardinal.{u}) : Prop :=
  UnpaidCut a μ ∧ lift.{u+1} μ < #{ν // FirstAtom a μ ν}

/-- No count of *all* ranks on either product is required. -/
theorem spectral_atom_obstruction
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (finite : (FixedFrontier a).Finite) (bad : ¬SpectralComplete a) :
    ∃ (μ : Cardinal.{u}) (X : Type u) (b : X → Cardinal.{u}),
      μ ∈ FixedFrontier a ∧ (∀ x, Possible a (b x)) ∧ (∀ x, #X < b x) ∧
      (∀ ν, Possible b ν → Possible a ν) ∧ AtomExcess b μ := by
  let D := {μ | ∃ (X : Type u) (b : X → Cardinal.{u}),
    (∀ x, Possible a (b x)) ∧ (∀ x, #X < b x) ∧ UnpaidCut b μ}
  have sub : D ⊆ FixedFrontier a := by
    rintro μ ⟨X,b,hb,hx,cut⟩
    exact cut.1.frontier hb hx
  have fin : {μ | WideTrace a μ}.Finite :=
    finite.subset fun _ h => h.frontier (possible_coordinate a hr) hp
  obtain ⟨χ,c⟩ := unpaid_cut_of_incomplete hr hp fin bad
  have ne : D.Nonempty := ⟨χ,I,a,possible_coordinate a hr,hp,c⟩
  obtain ⟨μ,h,hi⟩ := Set.exists_max_image D id (finite.subset sub) ne
  have inside := sub h
  obtain ⟨X,b,hb,hx,cut⟩ := h
  have reg (x) := (hb x).1
  have all (ν) := possible_of_progressive (τ := ν) hr hp hb hx
  refine ⟨μ,X,b,inside,hb,hx,all,cut,?_⟩
  by_contra! width
  obtain ⟨Y,d,_,atom,_,small,_,bad'⟩ := cut.restart reg hx width
  have hd (y) := all _ ((atom y).trace.possible reg)
  have fin' : {θ | WideTrace d θ}.Finite :=
    finite.subset fun _ w => w.frontier hd small
  obtain ⟨θ,later⟩ := unpaid_cut_of_incomplete (fun y => (hd y).1) small fin' bad'
  obtain ⟨y,_,lt⟩ := later.1.1.2 _ later.1.1.1
  exact ((atom y).trace.1.trans lt).not_ge (hi θ ⟨Y,d,hd,small,later⟩)

end InfinitaryCombinatorics.PCF
