import Formalizations.CHBracket.BooleanExtension
import InfinitaryCombinatorics.Forcing.OrderProjection

/-!
# A coherent tower of finite Boolean homomorphisms (Lemma 3.1)

The two inverse systems consist of preorders with forcing projections.
The marks commute with the restrictions and are monotone. They are not
assumed to be projections or to preserve maximal antichains.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Forcing Set
noncomputable section

universe u v
variable {I : Type v} [LinearOrder I]

structure System (I : Type v) [LinearOrder I] where
  P : I → Type u
  [ord : ∀ i, Preorder (P i)]
  cut : ∀ {i j}, i ≤ j → P j → P i
  proj : ∀ {i j} (l : i ≤ j), IsProjection (cut l)
  refl : ∀ {i} (p : P i), cut le_rfl p = p
  comp : ∀ {i j k} (l : i ≤ j) (m : j ≤ k) (p : P k), cut l (cut m p) = cut (l.trans m) p

attribute [instance] System.ord

namespace System
variable (A : System.{u} I) {i j k : I}

abbrev BA (i : I) := Completion (A.P i)
def incl (l : i ≤ j) : CompleteLatticeHom (A.BA i) (A.BA j) := (A.proj l).embed

theorem below_iff (l : i ≤ j) {p : A.P j} {b : A.BA i} :
    cone p ≤ A.incl l b ↔ cone (A.cut l p) ≤ b := (A.proj l).cone_embed

theorem incl_refl (a : A.BA i) : A.incl le_rfl a = a := by
  apply completion_ext
  intro p
  rw [A.below_iff,A.refl]

theorem incl_comp (l : i ≤ j) (m : j ≤ k) (a : A.BA i) :
    A.incl m (A.incl l a) = A.incl (l.trans m) a := by
  apply completion_ext
  intro p
  rw [A.below_iff,A.below_iff,A.below_iff,A.comp]

theorem pr_cone (l : i ≤ j) (p : A.P j) :
    project (A.incl l) (cone p) = cone (A.cut l p) := (A.proj l).project_cone p

end System

structure Marks (A B : System.{u} I) where
  mark : ∀ {i}, A.P i → B.P i
  mono : ∀ {i}, Monotone (mark (i := i))
  commute : ∀ {i j} (l : i ≤ j) (p : A.P j),
    B.cut l (mark p) = mark (A.cut l p)

theorem order_on_cones {P : Type u} [Preorder P] {a b : Completion P}
    (h : ∀ p, cone p ≤ a → cone p ≤ b) : a ≤ b := by
  apply Heyting.Regular.coe_le_coe.mp
  exact fun p hp => cone_le.mp (h p (cone_le.mpr hp))

namespace Marks
variable {A B : System.{u} I} (M : Marks A B) {i j k : I}

structure MapAt (i : I) where
  hom : BoundedLatticeHom (B.BA i) (A.BA i)
  tag : ∀ p : A.P i, cone p ≤ hom (cone (M.mark p))

def Agrees (l : i ≤ j) (f : M.MapAt i) (g : M.MapAt j) : Prop :=
  ∀ b : B.BA i, g.hom (B.incl l b) = A.incl l (f.hom b)

theorem agrees_refl (f : M.MapAt i) : M.Agrees le_rfl f f :=
  fun b => by rw [A.incl_refl,B.incl_refl]

/-- An inequality on every element suffices by taking complements. -/
theorem agrees_of_le (l : i ≤ j) (f : M.MapAt i) (g : M.MapAt j)
    (h : ∀ b, A.incl l (f.hom b) ≤ g.hom (B.incl l b)) : M.Agrees l f g := by
  intro b
  refine le_antisymm ?_ (h b)
  have q := h bᶜ
  rw [map_compl',map_compl',map_compl',map_compl',compl_le_compl_iff_le] at q
  exact q

abbrev Entry := Σ i, M.MapAt i

def Coherent (S : Set M.Entry) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ l : x.1 ≤ y.1, M.Agrees l x.2 y.2

/-- An event already accepted at an earlier cut. -/
def Early (S : Set M.Entry) (p : A.P i) (b : B.BA i) : Prop :=
  b = ⊤ ∨ ∃ x ∈ S, ∃ l : x.1 ≤ i, ∃ v : B.BA x.1,
    b = B.incl l v ∧ cone (A.cut l p) ≤ x.2.hom v

variable {M} {S : Set M.Entry}

theorem Early.down {p q : A.P i} {b : B.BA i} (h : M.Early S p b) (l : q ≤ p) :
    M.Early S q b := by
  rcases h with h|⟨x,hx,m,v,rfl,e⟩
  · exact Or.inl h
  exact Or.inr ⟨x,hx,m,v,rfl,(cone_mono ((A.proj m).mono l)).trans e⟩

theorem combine (coh : M.Coherent S) {p : A.P i} {x y : M.Entry}
    (hx : x ∈ S) (hy : y ∈ S) (l : x.1 ≤ i) (m : y.1 ≤ i)
    {v : B.BA x.1} {w : B.BA y.1}
    (a : cone (A.cut l p) ≤ x.2.hom v) (b : cone (A.cut m p) ≤ y.2.hom w)
    (le : x.1 ≤ y.1) :
    M.Early S p (B.incl l v ⊓ B.incl m w) := by
  refine Or.inr ⟨y,hy,m,B.incl le v ⊓ w,?_,?_⟩
  · rw [map_inf,B.incl_comp]
  rw [map_inf,coh x hx y hy le]
  refine le_inf ?_ b
  rw [A.below_iff,A.comp]
  exact a

theorem Early.inf (coh : M.Coherent S) {p : A.P i} {b c : B.BA i}
    (hb : M.Early S p b) (hc : M.Early S p c) : M.Early S p (b ⊓ c) := by
  rcases hb with rfl|⟨x,hx,l,v,rfl,a⟩
  · rwa [top_inf_eq]
  rcases hc with rfl|⟨y,hy,m,w,rfl,b⟩
  · rw [inf_top_eq]
    exact Or.inr ⟨x,hx,l,v,rfl,a⟩
  rcases le_total x.1 y.1 with le|le
  · exact combine coh hx hy l m a b le
  rw [inf_comm]
  exact combine coh hy hx m l b a le

/-- This is the finite intersection argument at successor and limit cuts. -/
theorem Early.compatible {p : A.P i} {b : B.BA i} (h : M.Early S p b) :
    b ⊓ cone (M.mark p) ≠ ⊥ := by
  rcases h with rfl|⟨x,_,l,v,rfl,a⟩
  · rw [top_inf_eq]
    exact cone_pos _
  intro zero
  have e := (project_inf_eq_bot (B.incl l)).mpr zero
  rw [B.pr_cone,M.commute] at e
  have hh := le_inf a (x.2.tag (A.cut l p))
  rw [← map_inf,e,map_bot] at hh
  exact cone_pos _ (bot_unique hh)

variable (M)

def requests (S : Set M.Entry) (i : I) : Set (A.P i × B.BA i) :=
  {u | ∃ b, M.Early S u.1 b ∧ b ⊓ cone (M.mark u.1) ≤ u.2}

theorem consistent (coh : M.Coherent S) (i : I) : FilterTable (M.requests S i) := by
  refine ⟨fun _ => ⟨⊤,Or.inl rfl,le_top⟩,?_,?_,?_,?_⟩
  · rintro p ⟨b,h,le⟩
    exact h.compatible (bot_unique le)
  · rintro p q b l ⟨c,h,e⟩
    exact ⟨c,h.down l,(inf_le_inf_left _ (cone_mono (M.mono l))).trans e⟩
  · rintro p a b l ⟨c,h,e⟩
    exact ⟨c,h,e.trans l⟩
  · rintro p a b ⟨v,hv,ev⟩ ⟨w,hw,ew⟩
    exact ⟨v ⊓ w,Early.inf coh hv hw,le_inf
      ((inf_le_inf_right _ inf_le_left).trans ev) ((inf_le_inf_right _ inf_le_right).trans ew)⟩

theorem add_stage (coh : M.Coherent S) (i : I) :
    ∃ g : M.MapAt i, ∀ x ∈ S, ∀ l : x.1 ≤ i, M.Agrees l x.2 g := by
  obtain ⟨g,hg⟩ := (M.consistent coh i).extension
  let h : M.MapAt i := ⟨g,fun p => hg _ _ ⟨⊤,Or.inl rfl,inf_le_right⟩⟩
  refine ⟨h,fun x hx l => M.agrees_of_le l x.2 h (fun b => order_on_cones ?_)⟩
  intro p hp
  exact hg p _ ⟨B.incl l b,Or.inr ⟨x,hx,l,b,rfl,(A.below_iff l).mp hp⟩,inf_le_left⟩

end Marks
end
end InfinitaryCombinatorics.Formalizations.CHBracket
