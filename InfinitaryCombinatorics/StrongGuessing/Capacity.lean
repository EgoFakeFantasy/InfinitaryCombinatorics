import InfinitaryCombinatorics.StrongGuessing.Exclusions
import InfinitaryCombinatorics.PCF.Bounds

/-! # Bounded lists of codes

Enumerate possible codes below each endpoint using κ slots.
An initial segment of the slots gives fewer than κ triples on a
short row. For a prescribed code in each gap, a single initial
segment suffices on a long cofinal subrow. At a singular κ this
uses the cofinality of the endpoint, not regularity of κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


omit [WellFoundedLT X] in
theorem Step.unique (r : Step s x y) (t : Step s x z) : y = z :=
  le_antisymm (r.2.2.2 _ t.2.1 t.2.2.1) (t.2.2.2 _ r.2.1 r.2.2.1)

abbrev Slots (κ : Cardinal.{u}) := ∀ y : Height κ, Iio y ↪ Index κ

def slots (κ : Cardinal.{u}) : Slots κ :=
  fun y => Classical.choice ((initial_le y).trans_eq (index_card κ).symm)

namespace Slots
variable (e : Slots κ) (j : Index κ)

def pool (y : Height κ) := {w | ∃ h : w < y, e y ⟨w,h⟩ < j}

def keys (s : Set (Height κ)) :=
  {a : Height κ × Height κ × Height κ | Step s a.1 a.2.1 ∧ a.2.2 ∈ pool e j a.2.1}

theorem small (hk : ℵ₀ ≤ κ) {s : Set (Height κ)} (h : #s < κ) :
    #(keys e j s) < κ := by
  let f : keys e j s → s × Iio j := fun a =>
    (⟨a.val.1,a.property.1.1⟩,⟨_,a.property.2.choose_spec⟩)
  have hi : Function.Injective f := by
    rintro ⟨⟨x,y,w⟩,p⟩ ⟨⟨x',v,t⟩,q⟩ eq
    have hx : x = x' := congrArg (fun a => a.1.val) eq
    subst x'
    have hy : y = v := p.1.unique q.1
    subst v
    have hw : w = t := congrArg Subtype.val ((e y).injective
      (congrArg (fun a => a.2.val) eq))
    subst t
    rfl
  refine (mk_le_of_injective hi).trans_lt ?_
  rw [mk_prod]
  simpa only [Cardinal.lift_id] using mul_lt_of_lt hk h (PCF.initial_small j)

end Slots

variable {δ : Ordinal.{u}}

theorem Rich.select (hk : ℵ₀ ≤ κ) (r : ClubBelow s z) (rich : Rich κ δ z s)
    (f : s → Index κ) :
    ∃ j : Index κ, ∃ u ⊆ s, z ∈ StrictLimitPoints u ∧ δ ≤ typeLT u ∧
      ∀ x (m : x ∈ s), x ∈ u → f ⟨x,m⟩ < j := by
  rcases rich.2 with ⟨reg,len⟩|⟨cf,lt⟩
  · obtain ⟨j,b⟩ := PCF.strict_bound reg rich.1 f
    exact ⟨j,s,Subset.rfl,r.2.1,len,fun x m _ => b ⟨x,m⟩⟩
  let _inst := Cardinal.noMaxOrder hk
  let u (j : Index κ) := {x | ∃ m : x ∈ s, f ⟨x,m⟩ < j}
  have sub (j) : u j ⊆ s := fun _ h => h.choose
  suffices ∃ j, z ∈ StrictLimitPoints (u j) by
    obtain ⟨j,a⟩ := this
    exact ⟨j,_,sub j,a,(lt_ord.mpr lt).le.trans (PCF.row_type_lower ((sub j).trans r.1) a),
      fun _ _ m => m.choose_spec⟩
  by_contra! no
  obtain ⟨B,co,mk⟩ := Order.exists_cof_eq (Index κ)
  have small : #B < Order.cof (Iio z) := by
    rw [mk]
    exact (cof_toType κ.ord).trans_lt cf
  have l : Limit z := strictLimitPoints_mono (subset_univ _) r.2.1
  choose b lb bound using fun j : B => above_marks ((sub j.val).trans r.1) l (no j.val)
  let g : B → Iio z := fun j => ⟨b j,lb j⟩
  have h : IsCofinal (range g) := by
    intro y
    obtain ⟨x,m,i,_⟩ := r.2.1.2 _ y.property
    obtain ⟨a,la⟩ := exists_gt (f ⟨x,m⟩)
    obtain ⟨j,hj,le⟩ := co a
    exact ⟨_,mem_range_self (⟨j,hj⟩ : B),
      i.le.trans (bound ⟨j,hj⟩ _ ⟨m,la.trans_le le⟩)⟩
  exact small.not_ge ((Order.cof_le h).trans mk_range_le)

theorem Slots.capture (e : Slots κ) (hk : ℵ₀ ≤ κ) {s : Set (Height κ)} {z : Height κ}
    (r : ClubBelow s z) (rich : Rich κ δ z s)
    (g : Height κ → Height κ) (closed : ∀ y ∈ s, ∀ x < y, g x < y) :
    ∃ j : Index κ, ∃ u ⊆ s, z ∈ StrictLimitPoints u ∧ δ ≤ typeLT u ∧
      ∀ x ∈ u, ∀ y, Step s x y → g x ∈ pool e j y := by
  choose v hv using fun x : s => next_step r x.property
  have low (x : s) := closed _ (hv x).2.1 _ (hv x).2.2.1
  let f (x : s) := e (v x) ⟨g x,low x⟩
  obtain ⟨j,u,sub,acc,len,h⟩ := rich.select hk r f
  refine ⟨j,u,sub,acc,len,?_⟩
  intro x m y st
  rw [st.unique (hv ⟨x,sub m⟩)]
  exact ⟨low ⟨x,sub m⟩,h _ (sub m) m⟩


end InfinitaryCombinatorics.StrongGuessing
