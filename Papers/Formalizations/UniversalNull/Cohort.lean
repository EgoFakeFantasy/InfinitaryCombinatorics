import Formalizations.UniversalNull.WitnessShape

/-! Choose simultaneously the old prefix, the abstract tail, the
entire relabelled diagram, the member and the countable subfamily.
The cofinal selection leaves both sites and tag indices below δ. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {Ω : Type u} [LinearOrder Ω]

variable [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω]

variable {κ : Cardinal.{u}} (c : WideOrder Ω κ)

variable {p q : Prep s Ω} {β γ : Ω}

variable {Y : Label.{u} → RealFamily (Completion (Joint s Ω))} {v : p.Q}
    {L M : Layout.{u}} {A : Address Ω L.active} {C : Set Ω} {α : Ω}

variable {f : Label.{u} → Ω} {t : WitnessTable s L M} {δ : Ω}

structure Cohort (Y : Label.{u} → RealFamily (Completion (Joint s Ω)))
    {p : Prep s Ω} (v : p.Q) {L : Layout.{u}} (A : Address Ω L.active)
    (C : Set Ω) (M : Layout.{u}) (f : Label.{u} → Ω)
    (t : WitnessTable s L M) (δ : Ω) : Prop where
  unlisted : M.listed = false
  orig : p.support.sites ⊆ A.support.sites
  tags : p.tags.dom ⊆ C
  covers : C ⊆ range f
  large : 𝔠 < Order.cof (Iio δ)
  cofinal : ∀ γ < δ, ∃ β, γ < β ∧ β < δ ∧ ∃ z : Exhibit Y v A C M β,
    z.code f = t ∧ ∀ i ∈ z.w.next.used, i < δ

theorem Prep.tag_index (q : Prep s Ω) : ∃ f : Label.{u} → Ω, q.tags.dom ⊆ range f := by
  classical
  let e : q.tags.dom ↪ Label.{u} :=
    Classical.choice (show #q.tags.dom ≤ #Label.{u} from q.tags.small.trans_eq label_size.symm)
  let f := Function.extend e (fun i => i.val) (fun _ => Classical.arbitrary Ω)
  exact ⟨f,fun i h => ⟨e ⟨i,h⟩,e.injective.extend_apply _ _ _⟩⟩

include c in
theorem WideOrder.cohort (n : EnoughTables s κ) (x : ∀ β : Ω, EscapeAt Y p v β) :
    ∃ (L : Layout.{u}) (A : Address Ω L.active), ∃ C M f t δ, Cohort Y v A C M f t δ := by
  classical
  obtain ⟨S,C,k⟩ := c.root n.layouts (fun β => (x β).next)
  obtain ⟨L,_,⟨i⟩⟩ := S.layout
  let A : Address Ω L.active := ⟨S,i⟩
  obtain ⟨α,a⟩ := bound_small c.large p.used_small
  obtain ⟨b,r,u⟩ := k _ (PcfProject.isClub_Ici α)
  change Root (x b).next b S C at r
  have o : p.support.sites ⊆ S.sites := by
    rw [← r.support]
    exact fun j h => ⟨Prep.sites (x b).le h,(a _ (p.used_site h)).trans_le u⟩
  have y : p.tags.dom ⊆ C := by
    rw [← r.tags]
    exact fun j h => ⟨(Prep.tags_up (x b).le _ h).1,(a _ (Or.inl h)).trans_le u⟩
  obtain ⟨f,d⟩ := (x b).next.tag_index
  have w : C ⊆ range f := by
    rw [← r.tags]
    exact fun j h => d h.1
  choose l m g using fun β => ((x β).next.support.after β).layout
  obtain ⟨M,k'⟩ := c.choose k n.layouts (fun β => l β.val)
  let Z := {β : Ω | ∃ _ : Root (x β).next β S C, l β = M}
  have kz : Stationary Z := k'
  have ml : M.listed = false := by
    obtain ⟨j,⟨_,e⟩,_⟩ := kz _ (PcfProject.isClub_Ici α)
    exact (congrArg Layout.listed e).symm.trans (m j)
  let z (β : Z) : Exhibit Y v A C M β.val :=
    ⟨x β.val,β.property.choose,Classical.choice (β.property.choose_spec ▸ g β.val)⟩
  obtain ⟨t,h⟩ := c.uniform kz n (fun β => (z β).code f)
  choose bound upper using fun β => bound_small c.large (x β).next.used_small
  obtain ⟨δ,hδ,lim⟩ := c.limit h bound
  refine ⟨L,A,C,M,f,t,δ,ml,o,y,w,hδ,?_⟩
  intro γ lt
  obtain ⟨β,⟨hz,e⟩,j,kβ,bδ⟩ := lim γ lt
  exact ⟨β,j,kβ,z ⟨β,hz⟩,e,fun i h => (upper β i h).trans bδ⟩

variable (a : Cohort Y v A C M f t δ)

include a in
theorem Cohort.choose (q : Prep s Ω) :
    ∃ β, β < δ ∧ (∀ i ∈ q.used, i < δ → i < β) ∧ ∃ z : Exhibit Y v A C M β,
      z.code f = t ∧ ∀ i ∈ z.w.next.used, i < δ := by
  let w := {i : Iio δ | i.val ∈ q.used}
  have l : #w ≤ 𝔠 := (mk_le_of_injective
    (f := fun i : w => (⟨i.val.val,i.property⟩ : q.used))
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun t : q.used => t.val) e)))).trans
      q.used_small
  obtain ⟨γ,k⟩ := bound_small a.large l
  obtain ⟨β,u,v,z,m,h⟩ := a.cofinal γ γ.property
  exact ⟨β,v,fun i h l => lt_trans (show i < γ.val from k ⟨i,l⟩ h) u,z,m,h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
