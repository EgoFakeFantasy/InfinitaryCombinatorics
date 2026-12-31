import Formalizations.UniversalNull.HighMember
import Formalizations.UniversalNull.EncodedUnions

/-! Press once to keep the selected indices fixed. The existing
capture proof then applies with its original label set, even for
covers indexed by a strictly larger ground set. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}
variable [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω]
variable {κ : Cardinal.{u}} (c : WideOrder Ω κ)

variable {X : I → RealFamily (Completion (Joint s Ω))}

include c in
theorem WideOrder.fixed_part [Nonempty I] (small : #I ≤ κ) (w : ∀ β : Ω, HighMember X p v β) :
    ∃ f : Label.{u} → I, ∀ γ : Ω, Nonempty (EscapeAt (X ∘ f) p v γ) := by
  let g (β : Ω) : SmallParts I :=
    ⟨(w β).part,(mk_le_aleph0_iff.mpr (w β).count.to_subtype).trans aleph0_le_continuum⟩
  obtain ⟨T,t⟩ := c.choose c.stationary (parts_size c.big c.power small) (fun i => g i.val)
  let e : T.val ↪ Label.{u} := Classical.choice (T.property.trans_eq label_size.symm)
  let f := Function.extend e (fun i => i.val) (fun _ => Classical.arbitrary I)
  refine ⟨f,fun γ => ?_⟩
  obtain ⟨β,⟨_,b⟩,l⟩ := t _ (PcfProject.isClub_Ici γ)
  apply (w β).relabel l
  intro i m
  have mi : i ∈ T.val := (congrArg Subtype.val b) ▸ (show i ∈ (g β).val from m)
  exact ⟨e ⟨i,mi⟩,e.injective.extend_apply _ _ _⟩

def ExcludesCover (M : Type*) [CompleteBooleanAlgebra M] (J : Type*) :=
  ∀ (Y : J → RealFamily M) (b : M), (∀ i, (Y i).CutNull b) →
    (∀ x, b ≤ (RealFamily.union Y).val x) → b = ⊥

include c in
theorem WideOrder.no_high_null [Nonempty I] (n : EnoughTables s κ) (small : #I ≤ κ)
    (d : p.Read B v) (k : v ≠ ⊥) (u : ∀ i, (X i).CutNull B)
    (w : ∀ β, HighMember X p v β) : False := by
  have room := room_of_cof c.large
  obtain ⟨f,t⟩ := c.fixed_part small w
  obtain ⟨L,A,C,M,j,y,δ,a⟩ := c.cohort n (fun γ => Classical.choice (t γ))
  obtain ⟨q,r,J,x,ν,na,cap⟩ := a.captures room
  exact cap.excludes_cuts room (d.up r) ((Prep.up r).pos_map k) x na
    (fun i => u (f i.val))

include c in
theorem WideOrder.covered_null [Nonempty I] (n : EnoughTables s κ) (small : #I ≤ κ)
    {Y : Label.{u} → RealFamily (Completion (Joint s Ω))}
    {b₀ : WindowBound (Completion (Joint s Ω))} (diff : b₀.Diffuse)
    (u : ∀ i, (X i).CutNull B) (a : ∀ j, (Y j).NullAt b₀ B)
    (h : ∀ y, B ⊓ (RealFamily.union Y).val y ≤ (RealFamily.union X).val y) :
    (RealFamily.union Y).NullAt b₀ B := by
  apply RealFamily.null_of_no_escape b₀ diff
  intro z l g
  by_contra m
  obtain ⟨p,v,k,d⟩ := Prep.read_positive (room_of_cof c.large) m
  apply c.no_high_null (X := X) n small d k (fun i t b => (u i t b).mono l)
  exact fun β => Classical.choice (high_member c.large d (fun i => (a i).mono l)
    (fun y => (inf_le_inf_right _ l).trans (h y)) g β)

include c in
theorem WideOrder.excludes_cover [Nonempty I] (n : EnoughTables s κ) (small : #I ≤ κ) :
    ExcludesCover (Completion (Joint s Ω)) I := by
  intro X B u h
  letI := s.diffuse
  exact ordinary_union_full (room_of_cof c.large)
    (c.covered_null n small (b₀ := ordinaryBound s Ω) (WindowBound.constant_diffuse _ _) u (fun i => (oldNullFamily_null s Ω i).mono le_top)
      (fun y => inf_le_left.trans (h y)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
