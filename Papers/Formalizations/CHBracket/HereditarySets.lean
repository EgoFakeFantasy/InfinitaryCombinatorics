import Formalizations.CHBracket.Hereditary

/-!
# Sets of hereditary size at most κ

Separation and collection hold for arbitrary external predicates.
All witnesses remain in the same transitive class.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}}

abbrev Node (κ : Cardinal.{0}) := {a : Z // Light κ a}
abbrev E (a b : Node κ) : Prop := a.val ∈ b.val

def node (x : Node κ) (y : ↥x.val) : Node κ := ⟨y.val,x.property.down y.property⟩

theorem ext (x y : Node κ) (e : ∀ z, E z x ↔ E z y) : x = y := by
  apply Subtype.ext
  apply ZFSet.ext
  exact fun z => ⟨fun h => (e (node x ⟨z,h⟩)).mp h,fun h => (e (node y ⟨z,h⟩)).mpr h⟩

variable (l : ℵ₀ ≤ κ)

def ambient : Structure.{1} := ⟨Node κ,⟨⟨∅,light_empty l⟩⟩,E⟩

theorem extensional : Extensional (ambient l) := ⟨ext⟩

include l

theorem collect (x : Node κ) (f : ↥x.val → Node κ) :
    ∃ y : Node κ, ∀ z, E z y ↔ ∃ a, f a = z := by
  let u := ZFSet.range (fun i => (f i).val)
  have small : Light κ u := light_range l x.property.size (fun i => (f i).property)
  refine ⟨⟨u,small⟩,fun z => ZFSet.mem_range.trans ?_⟩
  exact exists_congr fun _ => Subtype.val_inj

theorem collect_relation (x : Node κ) (p : Node κ → Node κ → Prop)
    (t : ∀ a, E a x → ∃ b, p a b) :
    ∃ y : Node κ, ∀ a, E a x → ∃ b, E b y ∧ p a b := by
  choose f h using fun i : ↥x.val => t (node x i) i.property
  obtain ⟨y,hy⟩ := collect l x f
  exact ⟨y,fun a e => ⟨_,(hy _).mpr ⟨⟨_,e⟩,rfl⟩,h ⟨_,e⟩⟩⟩

theorem cut (x : Node κ) (p : Node κ → Prop) :
    ∃ y : Node κ, ∀ z, E z y ↔ E z x ∧ p z := by
  let u := ZFSet.sep (fun z => ∃ h : Light κ z, p ⟨z,h⟩) x.val
  have a : u ⊆ x.val := fun _ m => (ZFSet.mem_sep.mp m).1
  refine ⟨⟨u,x.property.sub l a⟩,fun z => ?_⟩
  change z.val ∈ u ↔ _
  simp only [u,ZFSet.mem_sep]
  exact and_congr_right fun _ => ⟨fun ⟨_,t⟩ => t,fun t => ⟨z.property,t⟩⟩

theorem two (x y : Node κ) :
    ∃ p : Node κ, ∀ z, E z p ↔ z = x ∨ z = y := by
  refine ⟨⟨{x.val,y.val},x.property.insert l (y.property.insert l (light_empty l))⟩,
    fun z => ZFSet.mem_pair.trans ?_⟩
  exact or_congr Subtype.val_inj Subtype.val_inj

theorem union (x : Node κ) :
    ∃ y : Node κ, ∀ z, E z y ↔ ∃ a, E a x ∧ E z a := by
  have h : Light κ x.val.sUnion := by
    obtain ⟨s,b,h,t⟩ := x.property
    refine members l (Fits.sub (s := x.val.sUnion.toSet) b ?_) ?_
    · intro z hz
      obtain ⟨a,ha,m⟩ := ZFSet.mem_sUnion.mp hz
      exact t _ (t _ h _ ha) _ m
    intro z hz
    obtain ⟨a,ha,m⟩ := ZFSet.mem_sUnion.mp hz
    exact (x.property.down ha).down m
  refine ⟨⟨_,h⟩,fun z => ZFSet.mem_sUnion.trans ?_⟩
  exact ⟨fun ⟨a,ha,m⟩ => ⟨node x ⟨a,ha⟩,ha,m⟩,fun ⟨a,ha,m⟩ => ⟨a.val,ha,m⟩⟩

theorem select (x : Node κ) (pos : ∀ a, E a x → ∃ b, E b a)
    (dis : ∀ a, E a x → ∀ b, E b x → a ≠ b → ¬ ∃ z, E z a ∧ E z b) :
    ∃ c : Node κ, ∀ a, E a x → ∃ b, (E b c ∧ E b a) ∧ ∀ d, (E d c ∧ E d a) → d = b := by
  choose f h using fun i : ↥x.val => pos (node x i) i.property
  obtain ⟨c,hc⟩ := collect l x f
  refine ⟨c,fun a ha => ⟨f ⟨_,ha⟩,⟨(hc _).mpr ⟨_,rfl⟩,h _⟩,?_⟩⟩
  rintro d ⟨hd,da⟩
  obtain ⟨i,rfl⟩ := (hc _).mp hd
  have eq : node x i = a := by
    by_contra ne
    exact dis _ i.property a ha ne ⟨_,h i,da⟩
  exact congrArg f (Subtype.ext (congrArg (fun z : Node κ => z.val) eq))

omit l
theorem regularity (x : Node κ) (pos : ∃ a, E a x) :
    ∃ a, E a x ∧ ∀ b, E b x → ¬ E b a := by
  have nonempty : x.val.toSet.Nonempty := ⟨_,pos.choose_spec⟩
  obtain ⟨a,ha,minimal⟩ := ZFSet.mem_wf.has_min x.val.toSet nonempty
  exact ⟨node x ⟨_,ha⟩,ha,fun b hb => minimal b.val hb⟩

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
