import Formalizations.UniversalNull.WideCardinal
import Formalizations.UniversalNull.PreparationOrder
import Formalizations.UniversalNull.SupportSplit

/-! Press down the low positions of the whole support, keeping
the layout of each mark as well as the tag domain. -/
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

def Prep.used (p : Prep s Ω) : Set Ω := p.tags.dom ∪ range p.support.loc

theorem Prep.used_small (p : Prep s Ω) : #p.used ≤ 𝔠 :=
  small_union p.tags.small (mk_range_le.trans p.support.node_size)

theorem Prep.used_site (p : Prep s Ω) {v} (h : v ∈ p.support.sites) : v.1 ∈ p.used :=
  Or.inr ⟨p.support.head ⟨v,h⟩,rfl⟩

theorem Prep.used_mono (h : q ≤ p) : p.used ⊆ q.used := by
  rintro t (m|⟨i,rfl⟩)
  · exact Or.inl ((Prep.tags_up h t m).1)
  exact Or.inr ⟨MarkSupport.embed (Prep.sites h) i,rfl⟩

def Prep.lowTags (p : Prep s Ω) (β : Ω) := {t ∈ p.tags.dom | t < β}

structure Root (p : Prep s Ω) (β : Ω) (S : MarkSupport Ω) (C : Set Ω) : Prop where
  support : (p.support.before β).sites = S.sites
  tags : p.lowTags β = C

def Prep.initial (p : Prep s Ω) (γ : Ω) :
    SmallParts (Iic γ) × SmallParts (Iic γ × Layout.{u}) := by
  let t := {x : Iic γ | x.val ∈ p.tags.dom}
  let M := {x : Iic γ × Layout.{u} | (x.1.val,x.2) ∈ p.support.sites}
  have a : #t ≤ 𝔠 := (mk_le_of_injective (f := fun i : t =>
    (⟨i.val.val,i.property⟩ : p.tags.dom)) (fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun t : p.tags.dom => t.val) e)))).trans p.tags.small
  have b : #M ≤ 𝔠 := by
    let f (i : M) : p.support.sites := ⟨(i.val.1.val,i.val.2),i.property⟩
    have k : Function.Injective f := fun _ _ e =>
      Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z => z.val.1) e))
        (congrArg (fun z => z.val.2) e))
    exact (mk_le_of_injective k).trans p.support.small
  exact (⟨t,a⟩,⟨M,b⟩)

def Prep.Pressed (p : Prep s Ω) (γ β : Ω) :=
  γ < β ∧ ∀ t ∈ p.used, t < β → t ≤ γ

theorem Prep.Pressed.tag (u : p.Pressed γ β) (t : Ω) :
    t ∈ p.lowTags β ↔ ∃ h : t ≤ γ, (⟨t,h⟩ : Iic γ) ∈ (p.initial γ).1.val :=
  ⟨fun k => ⟨u.2 t (Or.inl k.1) k.2,k.1⟩,by rintro ⟨h,e⟩; exact ⟨e,h.trans_lt u.1⟩⟩

theorem Prep.Pressed.site (u : p.Pressed γ β) (t : Position Ω) :
    t ∈ (p.support.before β).sites ↔
      ∃ h : t.1 ≤ γ, ((⟨t.1,h⟩ : Iic γ),t.2) ∈ (p.initial γ).2.val :=
  ⟨fun k => ⟨u.2 t.1 (p.used_site k.1) k.2,k.1⟩,
    by rintro ⟨h,e⟩; exact ⟨e,h.trans_lt u.1⟩⟩

theorem Prep.Pressed.root {α : Ω} (u : p.Pressed γ β) (w : q.Pressed γ α)
    (e : p.initial γ = q.initial γ) :
    Root p β (q.support.before α) (q.lowTags α) := by
  constructor
  · ext t
    rw [u.site,w.site,e]
  ext t
  rw [u.tag,w.tag,e]

include c in
theorem WideOrder.root (l : #Layout.{u} ≤ κ) (x : Ω → Prep s Ω) :
    ∃ S C, Stationary {β : Ω | Root (x β) β S C} := by
  obtain ⟨γ,h⟩ := c.press (fun β => (x β).used) (fun β => (x β).used_small)
  let A := {β | (x β).Pressed γ β}
  have k : Stationary A := h
  have n := bounded_prod c.big (parts_size c.big c.power (c.bound γ))
    (parts_size c.big c.power (bounded_prod c.big (c.bound γ) l))
  obtain ⟨z,t⟩ := c.choose k n (fun β => (x β.val).initial γ)
  obtain ⟨α,⟨a,d⟩,_⟩ := t _ (PcfProject.isClub_Ici (Classical.arbitrary Ω))
  refine ⟨(x α).support.before α,(x α).lowTags α,t.mono ?_⟩
  rintro β ⟨b,e⟩
  exact Prep.Pressed.root b a (e.trans d.symm)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
