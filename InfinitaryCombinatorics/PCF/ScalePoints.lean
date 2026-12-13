import InfinitaryCombinatorics.PCF.Bounds
import InfinitaryCombinatorics.Principles.Stationary
import Mathlib.Order.Zorn

/-! Uniform tails on arbitrary ordered products. The coordinate order,
the order of the scale and the cofinal subset witnessing goodness are
independent parameters in a single universe. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {I X : Type u} [LinearOrder I] [LinearOrder X] {a : I → Cardinal.{u}}

def TailLT (f g : Section a) := ∃ i, ∀ j ≥ i, f j < g j

def Increasing (f : X → Section a) := ∀ ⦃x y⦄, x < y → TailLT (f x) (f y)

structure TailScale (a : I → Cardinal.{u}) (X : Type u) [LinearOrder X] where
  seq : X → Section a
  increasing : Increasing seq
  cofinal : ∀ g : Section a, ∃ x, TailLT g (seq x)

def Good (f : X → Section a) : Prop :=
  ∃ S : Set X, IsCofinal S ∧ ∃ i, ∀ x ∈ S, ∀ y ∈ S, x < y → ∀ j ≥ i, f x j < f y j

def GoodAt (f : X → Section a) (δ : X) := Good (fun x : Iio δ => f x.val)

def BadAt (f : X → Section a) (δ : X) :=
  #I < Order.cof (Iio δ) ∧ ¬ GoodAt f δ

def GoodScale (f : X → Section a) :=
  ∃ D : Set X, IsClub D ∧ ∀ δ ∈ D, #I < Order.cof (Iio δ) → GoodAt f δ

def BadScale (f : X → Section a) := ¬ GoodScale f

theorem bad_iff_stationary (f : X → Section a) :
    BadScale f ↔ Stationary {δ | BadAt f δ} := by
  constructor
  · intro hn D hd
    by_contra he
    exact hn ⟨D,hd,fun δ hδ hcf => Classical.byContradiction fun h =>
      he ⟨δ,⟨hcf,h⟩,hδ⟩⟩
  · rintro hs ⟨D,hd,hg⟩
    obtain ⟨δ,⟨hc,hn⟩,hδ⟩ := hs D hd
    exact hn (hg δ hδ hc)

omit [LinearOrder I] in
/-- Thin intervals cofinally while fixing a common threshold. The endpoints
of a maximal separated family must be cofinal, even on a nonregular order. -/
theorem separated_tail (hcf : #I < Order.cof X) {S : Set X} (hs : IsCofinal S)
    (P : X → X → I → Prop) (h : ∀ x ∈ S, ∃ y ≥ x, ∃ i, P x y i) :
    ∃ B : Set X, IsCofinal B ∧ ∃ i, ∀ z ∈ B, ∃ x ∈ S, P x z i ∧ ∀ y ∈ B, y < z → y < x := by
  let A (i : I) := {x | x ∈ S ∧ ∃ y ≥ x, P x y i}
  have hu : IsCofinal (⋃ i, A i) := by
    intro t
    obtain ⟨x,hx,ht⟩ := hs t
    obtain ⟨y,hy,i,hi⟩ := h x hx
    exact ⟨x,mem_iUnion.mpr ⟨i,hx,y,hy,hi⟩,ht⟩
  obtain ⟨i,hi⟩ := isCofinal_of_isCofinal_iUnion hu hcf
  choose b hb hp using fun x : A i => x.property.2
  let r (x y : A i) := b x < y.val
  obtain ⟨M,hM,_⟩ := (show IsChain r ∅ from by simp).exists_maxChain
  refine ⟨b '' M,?_,i,?_⟩
  · intro t
    by_contra! hn
    obtain ⟨x,hx,ht⟩ := hi t
    let u : A i := ⟨x,hx⟩
    have hi' : IsChain r (insert u M) := hM.1.insert fun v hv _ =>
      Or.inr ((show b v < t from hn _ (mem_image_of_mem b hv)).trans_le ht)
    have hm : u ∈ M := (hM.2 hi' (subset_insert _ _)).symm ▸ mem_insert _ _
    exact (hn (b u) (mem_image_of_mem b hm)).not_ge (ht.trans (hb u))
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨y.val,y.property.1,hp y,?_⟩
    rintro _ ⟨x,hx,rfl⟩ hxy
    have hne : x ≠ y := fun he => hxy.ne (congrArg b he)
    rcases hM.1 hx hy hne with h | h
    · exact h
    · exact (hxy.not_ge (le_trans (le_of_lt h) (hb x))).elim

/-- Sandwich lemma. A cofinal family of intervals containing uniform
comparisons to g yields a good subsequence of g. -/
theorem sandwich [NoMaxOrder X] {g : X → Section a} (hcf : #I < Order.cof X)
    {S : Set X} (hs : IsCofinal S) (P : X → X → I → Prop)
    (step : ∀ x ∈ S, ∃ y ≥ x, ∃ i, P x y i)
    (hmid : ∀ i, ∃ k, ∃ m : X → X → X, (∀ x ∈ S, ∀ y, P x y i → x ≤ m x y ∧ m x y ≤ y) ∧
      ∀ x ∈ S, ∀ y, P x y i → ∀ x' ∈ S, ∀ y', P x' y' i → y < x' →
        ∀ j ≥ k, g (m x y) j < g (m x' y') j) : Good g := by
  obtain ⟨B,hB,i,hi⟩ := separated_tail hcf hs P step
  obtain ⟨k,m,hm,hlt⟩ := hmid i
  choose x hx hp hsep using fun z : B => hi z.val z.property
  let d (z : B) := m (x z) z.val
  have hd (z) : x z ≤ d z ∧ d z ≤ z.val := hm _ (hx z) _ (hp z)
  have hmono {y z : B} (h : y < z) : d y < d z :=
    (hd y).2.trans_lt ((hsep z y.val y.property h).trans_le (hd z).1)
  refine ⟨range d,?_,k,?_⟩
  · intro t
    obtain ⟨y,hy,ht⟩ := hB t
    obtain ⟨b,hb⟩ := exists_gt y
    obtain ⟨z,hz,hbz⟩ := hB b
    exact ⟨_,mem_range_self (f := d) ⟨z,hz⟩,
      ht.trans ((hsep ⟨z,hz⟩ y hy (hb.trans_le hbz)).le.trans (hd _).1)⟩
  · rintro _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ hyz
    have h : y < z := (show StrictMono d from fun _ _ h => hmono h).lt_iff_lt.mp hyz
    exact hlt _ (hx y) _ (hp y) _ (hx z) _ (hp z) (hsep z y.val y.property h)

/-- Transfer goodness between interleaved increasing sequences. -/
theorem Good.transfer [NoMaxOrder X] {f g : X → Section a} (hf : Good f)
    (hcf : #I < Order.cof X) (hfg : ∀ x, ∃ y ≥ x, TailLT (f x) (g y))
    (hgf : ∀ y, ∃ x, TailLT (g y) (f x)) (hinc : Increasing f) : Good g := by
  obtain ⟨S,hs,k,hk⟩ := hf
  choose m hm hl using hfg
  let P (x y : X) (i : I) := y ∈ S ∧ m x ≤ y ∧
    ∀ j ≥ i, f x j < g (m x) j ∧ g (m x) j < f y j
  apply sandwich hcf hs P
  · intro x _
    obtain ⟨i,hi⟩ := hl x
    obtain ⟨t,l,ht⟩ := hgf (m x)
    obtain ⟨b,hb⟩ := exists_gt t
    obtain ⟨y,hy,hby⟩ := hs (max b (m x))
    obtain ⟨h1,h2⟩ := max_le_iff.mp hby
    obtain ⟨n,hn⟩ := hinc (hb.trans_le h1)
    refine ⟨y,(hm x).trans h2,max i (max l n),hy,h2,fun j hj => ?_⟩
    change max i (max l n) ≤ j at hj
    rw [max_le_iff,max_le_iff] at hj
    exact ⟨hi j hj.1,(ht j hj.2.1).trans (hn j hj.2.2)⟩
  · intro i
    refine ⟨max i k,fun x _ => m x,fun x _ _ h => ⟨hm x,h.2.1⟩,?_⟩
    intro x _ y h x' hx' y' h' hlt j hj
    obtain ⟨h1,h2⟩ := max_le_iff.mp hj
    exact (h.2.2 j h1).2.trans ((hk y h.1 x' hx' hlt j h2).trans (h'.2.2 j h1).1)

end InfinitaryCombinatorics.PCF
