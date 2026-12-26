import Formalizations.CHBracket.BooleanExtension
import Formalizations.CHBracket.FiniteConfig

/-!
# Simultaneous colour selection

The two successive finite-intersection arguments can be combined. A
cylinder U initially accepts every event containing all ordered pairs
of distinct points of U. A maximal extension decides finitely valued
tests on smaller cylinders. The cells used in pruning are countable
in number even for completely arbitrary colour functions.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set
noncomputable section

namespace FilterTable
variable {P Y : Type*} [Preorder P] {D : Set (P × Set Y)}

theorem finite_decision (mx : Maximal FilterTable D) {C : Type*} [Finite C]
    (test : Y → C) (p : P) :
    ∃ q ≤ p, ∃ c, (q,{y | test y = c}) ∈ D := by
  classical
  by_contra! bad
  have avoid (s : Set C) (hs : s.Finite) : ∃ q ≤ p, (q,{y | test y ∉ s}) ∈ D := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨p,le_rfl,by simpa using mx.prop.one p⟩
    | @insert c s _ _ ih =>
      obtain ⟨q,l,hq⟩ := ih
      obtain ⟨r,k,hr⟩ := gap mx (bad q l c)
      refine ⟨r,k.trans l,mx.prop.up ?_ (mx.prop.meet hr (mx.prop.down k hq))⟩
      intro y hy
      exact fun mem => (mem_insert_iff.mp mem).elim hy.1 hy.2
  obtain ⟨q,_,hq⟩ := avoid univ finite_univ
  exact mx.prop.proper q (by simpa using hq)

theorem finite_meet (h : FilterTable D) {A : Type*} [Finite A]
    {q : P} {v : A → Set Y} (hv : ∀ a, (q,v a) ∈ D) : (q,{y | ∀ a, y ∈ v a}) ∈ D := by
  have finite (s : Set A) (hs : s.Finite) : (q,{y | ∀ a ∈ s, y ∈ v a}) ∈ D := by
    induction s, hs using Set.Finite.induction_on with
    | empty => simpa using h.one q
    | @insert a s _ _ ih =>
      refine h.up ?_ (h.meet (hv a) ih)
      intro y hy b hb
      rcases mem_insert_iff.mp hb with rfl|hb
      · exact hy.1
      exact hy.2 _ hb
  simpa using finite univ finite_univ

end FilterTable

namespace Selection

abbrev Region := {U : Set X // ∃ n x, U = PiNat.cylinder x n}

def region (x : X) (n : ℕ) : Region := ⟨PiNat.cylinder x n,n,x,rfl⟩

theorem countable_regions : Countable Region := by
  let f (s : WordCode) := region (pad s.2) s.1
  apply Function.Surjective.countable (f := f)
  rintro ⟨U,n,x,rfl⟩
  refine ⟨⟨n,clip n x⟩,Subtype.ext ?_⟩
  change PiNat.cylinder (pad (clip n x)) n = PiNat.cylinder x n
  have hx := Agree.pad_clip n x
  exact Set.ext fun _ => ⟨fun h => (hx.trans (Agree.of_cylinder h)).cylinder,
    fun h => (hx.symm.trans (Agree.of_cylinder h)).cylinder⟩

def pairs (U : Region) : Set (X × X) :=
  {p | p.1 ∈ U.val ∧ p.2 ∈ U.val ∧ p.1 ≠ p.2}

def seed : Set (Region × Set (X × X)) := {z | pairs z.1 ⊆ z.2}

theorem seed_ok : FilterTable seed := by
  refine ⟨fun _ => subset_univ _,?_,?_,fun l h => Subset.trans h l,fun ha hb => ?_⟩
  · rintro ⟨U,n,x,rfl⟩ h
    obtain ⟨y,hy,ne⟩ := Agree.two x n
    exact h (show (x,y) ∈ pairs (region x n) from ⟨PiNat.self_mem_cylinder _ _,hy.cylinder,ne⟩)
  · intro p q b l hp e he
    exact hp (show e ∈ pairs p from ⟨l he.1,l he.2.1,he.2.2⟩)
  · exact fun _ he => ⟨ha he,hb he⟩

variable {I C : Type} [LinearOrder I] {π : ℕ → I}

def colors (f : Z → Z → C) (y : X) (p : X × X) : C × C :=
  (f (p.1,y) (p.2,y),f (p.2,y) (p.1,y))

def Uniform (f : Z → Z → C) (H : Set X) (U : Region) (d : C × C) : Prop :=
  ∀ (A : Type) [Finite A] (v : A → X), (∀ a, v a ∈ H) →
    ∀ W : Region, W ≤ U → ∃ s t, (s,t) ∈ pairs W ∧ ∀ a, colors f (v a) (s,t) = d

theorem uniform [WellFoundedLT I] [Countable I] (fair : Fair π) [Finite C]
    (f : Z → Z → C) :
    ∃ (U : Region) (d : C × C) (H : Set X),
      H.Nonempty ∧ CanSplit π H ∧ Uniform f H U d := by
  have : Countable Region := countable_regions
  obtain ⟨D,inc,mx⟩ := seed_ok.extend
  let cell (c : Region × (C × C)) := {y | (c.1,{p | colors f y p = c.2}) ∈ D}
  have cover (y : X) : ∃ c, y ∈ cell c := by
    obtain ⟨U,_,d,hd⟩ := FilterTable.finite_decision mx (colors f y) (region y 0)
    exact ⟨(U,d),hd⟩
  obtain ⟨⟨U,d⟩,H,sub,ne,split⟩ := finite_config fair cell cover
  refine ⟨U,d,H,ne,split,?_⟩
  intro A _ v hv W l
  have acc : (W,{p | ∀ a, colors f (v a) p = d}) ∈ D :=
    mx.prop.finite_meet (v := fun a => {p | colors f (v a) p = d})
      (fun a => mx.prop.down l (sub (hv a)))
  have wh : (W,pairs W) ∈ D := inc (show pairs W ⊆ pairs W from Subset.rfl)
  have good := mx.prop.meet wh acc
  have exists_pair : (pairs W ∩ {p | ∀ a, colors f (v a) p = d}).Nonempty :=
    nonempty_iff_ne_empty.mpr fun he => mx.prop.proper W (mx.prop.up he.le good)
  obtain ⟨⟨s,t⟩,hp,colors_eq⟩ := exists_pair
  exact ⟨s,t,hp,colors_eq⟩

end Selection
end
end InfinitaryCombinatorics.Formalizations.CHBracket
