import InfinitaryCombinatorics.Invariants.Classical

/-! A relational system is used directly as a binary predicate.
For R ≤ S the map on challenges goes forward and the map on responses
goes backward. A minimum is used only with an existence proof. -/
namespace InfinitaryCombinatorics.Invariants
open Set Cardinal
universe u
namespace Relational
variable {X Y A B U V : Type u} {R : X → Y → Prop} {S : A → B → Prop} {T : U → V → Prop}

def Dominates (R : X → Y → Prop) (D : Set Y) := ∀ x, ∃ y ∈ D, R x y
def Unbounded (R : X → Y → Prop) (F : Set X) := ¬ ∃ y, ∀ x ∈ F, R x y
def Dual (R : X → Y → Prop) (y : Y) (x : X) := ¬ R x y
noncomputable def bounding (R : X → Y → Prop) := minimumSize (Unbounded R)
noncomputable def dominating (R : X → Y → Prop) := minimumSize (Dominates R)

theorem dominates_dual (R : X → Y → Prop) : Dominates (Dual R) = Unbounded R := by
  funext s
  simp [Dominates, Dual, Unbounded]

theorem dual_dual (R : X → Y → Prop) : Dual (Dual R) = R := by
  funext x y
  exact propext not_not

theorem dominating_dual (R : X → Y → Prop) : dominating (Dual R) = bounding R := by
  rw [dominating,dominates_dual]; rfl

theorem bounding_dual (R : X → Y → Prop) : bounding (Dual R) = dominating R := by
  rw [← dominating_dual,dual_dual]

def GT (R : X → Y → Prop) (S : A → B → Prop) :=
  ∃ (f : X → A) (g : B → Y), ∀ x b, S (f x) b → R x (g b)

def Equivalent (R : X → Y → Prop) (S : A → B → Prop) := GT R S ∧ GT S R

theorem GT.refl (R : X → Y → Prop) : GT R R := ⟨id,id,fun _ _ => id⟩

theorem GT.trans (h : GT R S) (k : GT S T) : GT R T := by
  obtain ⟨f,g,p⟩ := h
  obtain ⟨a,b,q⟩ := k
  exact ⟨a ∘ f,g ∘ b,fun x y e => p _ _ (q _ _ e)⟩

theorem GT.dual (h : GT R S) : GT (Dual S) (Dual R) := by
  obtain ⟨f,g,p⟩ := h
  exact ⟨g,f,fun _ _ e h' => e (p _ _ h')⟩

theorem GT.dominating_le (h : GT R S) (hs : ∃ d, Dominates S d) :
    dominating R ≤ dominating S := by
  obtain ⟨f,g,p⟩ := h
  obtain ⟨d,hd,he⟩ := minimumSize_attained hs
  have hm : Dominates R (g '' d) := by
    intro x
    obtain ⟨y,hy,hh⟩ := hd (f x)
    exact ⟨_,mem_image_of_mem _ hy,p _ _ hh⟩
  exact (minimumSize_le hm).trans (mk_image_le.trans_eq he)

theorem GT.bounding_le (h : GT R S) (hr : ∃ a, Unbounded R a) :
    bounding S ≤ bounding R := by
  rw [← dominating_dual,← dominating_dual]
  exact h.dual.dominating_le (by rwa [dominates_dual])

theorem GT.reverse_dual (h : GT (Dual S) (Dual R)) : GT R S := by
  simpa only [dual_dual] using h.dual

theorem Equivalent.trans (h : Equivalent R S) (k : Equivalent S T) : Equivalent R T :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

theorem Equivalent.equal (h : Equivalent R S) (hr : ∃ a, Unbounded R a)
    (hs : ∃ d, Dominates S d) : bounding R = bounding S ∧ dominating R = dominating S := by
  obtain ⟨f,g,p⟩ := h.1
  have h1 : GT R S := ⟨f,g,p⟩
  have hf : ∃ a, Unbounded S a := by
    obtain ⟨a,ha⟩ := hr
    refine ⟨f '' a,?_⟩
    rintro ⟨b,hb⟩
    exact ha ⟨g b,fun x hx => p x b (hb _ (mem_image_of_mem _ hx))⟩
  have hg : ∃ d, Dominates R d := by
    obtain ⟨d,hd⟩ := hs
    refine ⟨g '' d,fun x => ?_⟩
    obtain ⟨y,hy,hxy⟩ := hd (f x)
    exact ⟨_,mem_image_of_mem _ hy,p _ _ hxy⟩
  exact ⟨le_antisymm (h.2.bounding_le hf) (h1.bounding_le hr),
    le_antisymm (h1.dominating_le hs) (h.2.dominating_le hg)⟩

theorem bounding_eventuallyLE : bounding EventuallyLE = boundingNumber := rfl
theorem dominating_eventuallyLE : dominating EventuallyLE = dominatingNumber := rfl

/-- Independent challenges must be answered simultaneously. -/
def Product (R : X → Y → Prop) (S : A → B → Prop) (x : X × A) (y : Y × B) :=
  R x.1 y.1 ∧ S x.2 y.2

/-- The challenge chooses a summand. A response supplies both answers. -/
def SumSystem (R : X → Y → Prop) (S : A → B → Prop) (x : X ⊕ A) (y : Y × B) :=
  Sum.elim (fun a => R a y.1) (fun a => S a y.2) x

theorem sum_le_product [Nonempty X] [Nonempty A] (R : X → Y → Prop) (S : A → B → Prop)
    : GT (SumSystem R S) (Product R S) := by
  exact ⟨Sum.elim (fun x => (x,Classical.arbitrary A)) (fun a => (Classical.arbitrary X,a)),
    id,fun x y h => by cases x with
      | inl x => exact h.1
      | inr a => exact h.2⟩

theorem dominating_product [Nonempty X] [Nonempty A] (hr : ∃ d, Dominates R d)
    (hs : ∃ d, Dominates S d) (hi : ℵ₀ ≤ max (dominating R) (dominating S)) :
    dominating (Product R S) = max (dominating R) (dominating S) := by
  obtain ⟨d,hd,he⟩ := minimumSize_attained hr
  obtain ⟨e,he',hk⟩ := minimumSize_attained hs
  have h : Dominates (Product R S) (d ×ˢ e) := by
    rintro ⟨x,a⟩
    obtain ⟨y,hy,hxy⟩ := hd x
    obtain ⟨b,hb,hab⟩ := he' a
    exact ⟨(y,b),⟨hy,hb⟩,hxy,hab⟩
  have h₁ : GT R (Product R S) :=
    ⟨fun x => (x,Classical.arbitrary A),Prod.fst,fun _ _ h => h.1⟩
  have h₂ : GT S (Product R S) :=
    ⟨fun x => (Classical.arbitrary X,x),Prod.snd,fun _ _ h => h.2⟩
  refine le_antisymm ((minimumSize_le h).trans ?_)
    (max_le (h₁.dominating_le ⟨_,h⟩) (h₂.dominating_le ⟨_,h⟩))
  rw [mk_setProd,he,hk]
  exact (mul_le_mul' (le_max_left _ _) (le_max_right _ _)).trans_eq (mul_eq_self hi)

theorem bounding_product [Nonempty X] [Nonempty A] (hr : ∃ d, Unbounded R d)
    (hs : ∃ d, Unbounded S d) :
    bounding (Product R S) = min (bounding R) (bounding S) := by
  have h₁ : GT R (Product R S) :=
    ⟨fun x => (x,Classical.arbitrary A),Prod.fst,fun _ _ h => h.1⟩
  have h₂ : GT S (Product R S) :=
    ⟨fun x => (Classical.arbitrary X,x),Prod.snd,fun _ _ h => h.2⟩
  refine le_antisymm (le_min (h₁.bounding_le hr) (h₂.bounding_le hs)) ?_
  obtain ⟨F,hF⟩ := hr
  have hw : Unbounded (Product R S) (F ×ˢ Set.univ) := by
    rintro ⟨y,hy⟩
    exact hF ⟨y.1,fun x hx => (hy (x,Classical.arbitrary A) ⟨hx,trivial⟩).1⟩
  obtain ⟨D,hD,e⟩ := minimumSize_attained ⟨_,hw⟩
  by_cases h : Unbounded R (Prod.fst '' D)
  · exact (min_le_left _ _).trans ((minimumSize_le h).trans (mk_image_le.trans_eq e))
  have h' : Unbounded S (Prod.snd '' D) := by
    obtain ⟨y,hy⟩ := not_not.mp h
    rintro ⟨b,hb⟩
    exact hD ⟨(y,b),fun p hp => ⟨hy _ (mem_image_of_mem _ hp),hb _ (mem_image_of_mem _ hp)⟩⟩
  exact (min_le_right _ _).trans ((minimumSize_le h').trans (mk_image_le.trans_eq e))

theorem dominating_sum [Nonempty X] [Nonempty A] (hr : ∃ d, Dominates R d)
    (hs : ∃ d, Dominates S d) (hi : ℵ₀ ≤ max (dominating R) (dominating S)) :
    dominating (SumSystem R S) = max (dominating R) (dominating S) := by
  have h₁ : GT R (SumSystem R S) := ⟨Sum.inl,Prod.fst,fun _ _ h => h⟩
  have h₂ : GT S (SumSystem R S) := ⟨Sum.inr,Prod.snd,fun _ _ h => h⟩
  have hw : ∃ d, Dominates (Product R S) d := by
    obtain ⟨d,hd⟩ := hr
    obtain ⟨e,he⟩ := hs
    refine ⟨d ×ˢ e,fun x => ?_⟩
    obtain ⟨y,hy,p⟩ := hd x.1
    obtain ⟨b,hb,q⟩ := he x.2
    exact ⟨(y,b),⟨hy,hb⟩,p,q⟩
  have h : ∃ d, Dominates (SumSystem R S) d := by
    obtain ⟨d,hd⟩ := hw
    obtain ⟨f,g,p⟩ := sum_le_product R S
    refine ⟨g '' d,fun x => ?_⟩
    obtain ⟨y,hy,q⟩ := hd (f x)
    exact ⟨_,mem_image_of_mem _ hy,p _ _ q⟩
  exact le_antisymm (((sum_le_product R S).dominating_le hw).trans_eq
    (dominating_product hr hs hi)) (max_le (h₁.dominating_le h) (h₂.dominating_le h))

end Relational

open Relational
variable {P Q : Type u} [Preorder P] [Preorder Q]

def Tukey (P Q : Type u) [Preorder P] [Preorder Q] :=
  GT (fun x y : P => x ≤ y) (fun x y : Q => x ≤ y)

theorem tukey_iff_unbounded : Tukey P Q ↔
    ∃ f : P → Q, ∀ s : Set P, ¬ BddAbove s → ¬ BddAbove (f '' s) := by
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨f,fun s hs => ?_⟩
    rintro ⟨y,hy⟩
    exact hs ⟨g y,fun x hx => h x y (hy (mem_image_of_mem _ hx))⟩
  · rintro ⟨f,h⟩
    have ex (q : Q) : ∃ p, ∀ x, f x ≤ q → x ≤ p := by
      have hb : BddAbove {x | f x ≤ q} := by
        by_contra hn
        apply h _ hn
        refine ⟨q,?_⟩
        rintro _ ⟨x,hx,rfl⟩
        exact hx
      obtain ⟨p,hp⟩ := hb
      exact ⟨p,fun _ hx => hp hx⟩
    choose g hg using ex
    exact ⟨f,g,fun x q => hg q x⟩

theorem tukey_iff_cofinal : Tukey P Q ↔
    ∃ g : Q → P, ∀ s : Set Q, IsCofinal s → IsCofinal (g '' s) := by
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨g,fun s hs x => ?_⟩
    obtain ⟨y,hy,k⟩ := hs (f x)
    exact ⟨_,mem_image_of_mem _ hy,h x y k⟩
  · rintro ⟨g,h⟩
    have ex (x : P) : ∃ q, ∀ y, q ≤ y → x ≤ g y := by
      by_contra! hn
      have hc : IsCofinal {y | ¬ x ≤ g y} := by
        intro q
        obtain ⟨y,hy,he⟩ := hn q
        exact ⟨y,he,hy⟩
      obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := h _ hc x
      exact hy he
    choose f hf using ex
    exact ⟨f,g,hf⟩

theorem Tukey.cof_le (h : Tukey P Q) : Order.cof P ≤ Order.cof Q := by
  obtain ⟨g,hg⟩ := tukey_iff_cofinal.mp h
  obtain ⟨s,hs,he⟩ := Order.exists_cof_eq Q
  exact (Order.cof_le (hg s hs)).trans (mk_image_le.trans_eq he)

end InfinitaryCombinatorics.Invariants
